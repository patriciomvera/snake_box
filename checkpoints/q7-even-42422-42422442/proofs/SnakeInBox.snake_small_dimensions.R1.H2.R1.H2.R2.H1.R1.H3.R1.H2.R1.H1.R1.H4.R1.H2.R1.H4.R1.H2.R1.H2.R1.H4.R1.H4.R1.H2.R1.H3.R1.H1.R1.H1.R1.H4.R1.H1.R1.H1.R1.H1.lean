import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s34323 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980599027) (lf 57349) (lf 57349)) (node (lf 87421577519247) (lf 6862945483724127797272) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515577) (lf 1004403881100640264) (lf 1515577) (lf 1515577)) (node (lf 102762089264516544363790356) (lf 97866467393556) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 84122371432581) (lf 3391763) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104984289447) (lf 9371756724247253647390) (lf 128104984289447) (lf 128104984289447)) (node (lf 4094074925) (lf 1004393987374891044) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 134152230699056) (lf 1827019) (lf 1827019))) (node (node (lf 113810124955787) (lf 3227973) (lf 113810124955787) (lf 113810124955787)) (node (lf 1062946280693858444) (lf 139649252048936) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 125908377247941) (lf 76974940848136) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 1044925280483246116) (lf 6778560549) (lf 6778560549))) (node (node (lf 954862087250813074) (lf 3539327) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339638579237) (lf 9371846811632964010042) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724033677) (lf 97865930522636) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598604) (lf 1071957873766400056) (lf 1135037413930598604) (lf 1135037413930598604)))) (node (node (node (lf 1409392645) (lf 16980599029) (lf 1409392645) (lf 1409392645)) (node (lf 99517145063557) (lf 9297969744653746339864) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115288719529) (lf 1004399483322499084) (lf 106115288719529) (lf 106115288719529)) (node (lf 729111) (lf 9002812830075578630164) (lf 729111) (lf 729111))) (node (node (lf 1006739467) (lf 3473695) (lf 1006739467) (lf 1006739467)) (node (lf 8560118009301034107016) (lf 9371846796239801221150) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 34638576148511) (lf 1004400584578973734) (lf 34638576148511) (lf 34638576148511)) (node (lf 761941) (lf 15570108476) (lf 761941) (lf 761941))) (node (node (lf 10035244958226898321416) (lf 3490133) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7449436175) (lf 112161729380396) (lf 7449436175) (lf 7449436175)) (node (lf 15503777927) (lf 104462731952136) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 7010591501604692099110) (lf 16040927463) (lf 16040927463))) (node (node (lf 12282159251) (lf 9371657637358869921808) (lf 12282159251) (lf 12282159251)) (node (lf 64325524299813) (lf 123158187999296) (lf 64325524299813) (lf 64325524299813)) (node (lf 100948774286038799349235726) (lf 8560027917512914272268) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139654017630414) (lf 8707800055974254477374) (lf 139654017630414) (lf 139654017630414)))) (node (node (node (lf 7231862348606289805445) (lf 17114783935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100066833784966) (lf 116558433779736) (lf 100066833784966) (lf 100066833784966)) (node (lf 67624193466427) (lf 1004403881503293454) (lf 67624193466427) (lf 67624193466427)) (node (lf 2023647) (lf 127554355527716) (lf 2023647) (lf 2023647))) (node (node (lf 1155085) (lf 3244337) (lf 1155085) (lf 1155085)) (node (lf 59926672416811) (lf 98967321215016) (lf 59926672416811) (lf 59926672416811)) (node (lf 140200551866551) (lf 950357389721616432) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 129757942218856) (lf 1827023) (lf 1827023))) (node (node (lf 7674638247921714299016) (lf 3342691) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11215908654132547092496) (lf 112162266251316) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 128107668971721) (lf 747672308961034248) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108474212521) (lf 828755793951522858) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 119307280490633) (lf 9297978747454954586128) (lf 119307280490633) (lf 119307280490633)) (node (lf 1098979476296319140) (lf 123158993305676) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53331750412365) (lf 8707655913298387664908) (lf 53331750412365) (lf 53331750412365)) (lf 13724936101522781798452))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 13745036271621) (lf 13745036271621)) (node (lf 31339370061861) (lf 8264898036627138740254) (lf 31339370061861) (lf 31339370061861)) (node (lf 1126004372998078618) (lf 14966718512) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272265) (lf 104465013653546) (lf 15101272265) (lf 15101272265))) (node (node (lf 918813498284261508) (lf 3391803) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59927477723149) (lf 105564391079976) (lf 59927477723149) (lf 59927477723149)) (node (lf 1441187618913452080) (lf 1044957721445335096) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925349) (lf 8707628904894762926116) (lf 1925349) (lf 1925349))) (node (node (lf 5704425491) (lf 3252619) (lf 5704425491) (lf 5704425491)) (node (lf 102816619602099) (lf 9298023804341949300790) (lf 102816619602099) (lf 102816619602099)) (node (lf 1053955576194228362) (lf 1044909887320457224) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16040943819) (lf 1044931877553012784) (lf 16040943819) (lf 16040943819))) (node (node (lf 12550627475) (lf 138548129792016) (lf 12550627475) (lf 12550627475)) (node (lf 101717107957911) (lf 1835104) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 101164599672846) (lf 123709085556937) (lf 123709085556937)) (lf 2023543)))) (node (node (node (node (lf 1106053) (lf 17114816747) (lf 1106053) (lf 1106053)) (node (lf 999903581552459926) (lf 9297915701458217795608) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35737953558569) (lf 1044957718224109576) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704738771093) (lf 114359142055956) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 110511187370117) (lf 3408153) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104984289445) (lf 100066161770526) (lf 128104984289445) (lf 128104984289445)) (node (lf 1564735) (lf 1004400584444756004) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 129754318340146) (lf 1728667) (lf 1728667))) (node (node (lf 927828394321764490) (lf 3260743) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7449485355) (lf 8264952087519248678956) (lf 7449485355) (lf 7449485355)) (node (lf 954875284611965060) (lf 6789032397843495747592) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15638241445) (lf 8560226089090658467876) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080579607) (lf 8264825971336519286800) (lf 2080579607) (lf 2080579607)) (node (lf 33538661834773) (lf 123157785346106) (lf 33538661834773) (lf 33538661834773)) (node (lf 130306960629957) (lf 107761535320076) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 882809985133166652) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 4630683653) (lf 16980484317) (lf 4630683653) (lf 4630683653)) (node (lf 810742502202318980) (lf 9297978751853001097240) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 106115288703129) (lf 950363984375562252) (lf 106115288703129) (lf 106115288703129)) (node (lf 581655) (lf 1062930883168141332) (lf 581655) (lf 581655))) (node (node (lf 5033517067) (lf 3195173) (lf 5033517067) (lf 5033517067)) (node (lf 102815948431499) (lf 123155906297886) (lf 102815948431499) (lf 102815948431499)) (node (lf 69823216705567) (lf 1004407181648838694) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305045) (lf 107764890763326) (lf 15101305045) (lf 15101305045))) (node (node (lf 79724190736521) (lf 3359067) (lf 79724190736521) (lf 79724190736521)) (node (lf 7449600015) (lf 139649520484396) (lf 7449600015) (lf 7449600015)) (node (lf 44535120437257) (lf 130851011411976) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 1071947978161750054) (lf 16577847527) (lf 16577847527))) (node (node (lf 6715326495144419672198) (lf 92368640737296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93091568025198314593337364) (lf 139650862661696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131405666967751) (lf 8560036924712169029644) (lf 131405666967751) (lf 131405666967751)) (lf 7852679219))) (node (node (node (lf 9597689991) (lf 17114833121) (lf 9597689991) (lf 9597689991)) (node (lf 126456052375686) (lf 1245208) (lf 126456052375686) (lf 126456052375686)) (node (lf 94905178124558541550600218) (lf 1044957718626762766) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023575) (lf 96768163708966) (lf 2023575) (lf 2023575))) (node (node (lf 5167521805) (lf 3309875) (lf 5167521805) (lf 5167521805)) (node (lf 33538124898317) (lf 6863008542915004121128) (lf 33538124898317) (lf 33538124898317)) (node (lf 1144019871287689374) (lf 122607358148656) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 12986944728738600517712) (lf 6272640672762163413028) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1204243) (lf 3342697) (lf 1204243) (lf 1204243)) (node (lf 106114751733905) (lf 123157382692916) (lf 106114751733905) (lf 106114751733905)) (node (lf 7969930299079227113608) (lf 9002758780282980319240) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108541313192) (lf 936842186350624810) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 972861642219094152) (lf 105562780467216) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1098979476296204436) (lf 139651667968076) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53331750412305) (lf 8707691942095406694412) (lf 53331750412305) (lf 53331750412305)) (lf 139104664576181))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999397) (lf 6641602572536254922782) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738222026805) (lf 14161526846) (lf 35738222026805) (lf 35738222026805)) (node (lf 1007709) (lf 129753781469226) (lf 1007709) (lf 1007709))) (node (node (lf 918828891648401540) (lf 3244349) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 95119232770189) (lf 112161460944936) (lf 95119232770189) (lf 95119232770189)) (node (lf 12953526449) (lf 122608297689148) (lf 12953526449) (lf 12953526449)) (node (lf 1990891) (lf 8560081973902582349860) (lf 1990891) (lf 1990891))) (node (node (lf 5704425477) (lf 3375485) (lf 5704425477) (lf 5704425477)) (node (lf 133603213615283) (lf 9371864823832450269238) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535388872717) (lf 8560145008904202862600) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 8707746005082144538672) (lf 1941613) (lf 1941613))) (node (node (lf 1279055281267048460) (lf 6198817661073102192664) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 135802102669479) (lf 2064508) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229322191048) (lf 129751902421006) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16577880247)))) (node (node (node (node (lf 1204359) (lf 9372081034555501134010) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 6862963498122637312024) (lf 1351717) (lf 1351717)) (node (lf 35737953542169) (lf 1004384090159480844) (lf 35737953542169) (lf 35737953542169)) (node (lf 8117540287063797563540) (lf 6789140490831622602772) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 110512261177481) (lf 3391773) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716705222793) (lf 102265185058846) (lf 101716705222793) (lf 101716705222793)) (node (lf 69823350956091) (lf 1004407181514620964) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956932425629850) (lf 107764488110136) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9346855575561) (lf 3457357) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228259855) (lf 100067101294636) (lf 4228259855) (lf 4228259855)) (node (lf 1630279) (lf 81372987424776) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 765703200144965670) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080563207) (lf 9371630615761105649680) (lf 2080563207) (lf 2080563207)) (node (lf 64324987412501) (lf 1523770) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898132676) (lf 130851279847436) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735143) (lf 1098982770468175932) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 11074084997) (lf 14093884496544902398014) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682631049348) (lf 102264782405656) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 864792845495992488) (lf 1062972117002059788) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827033) (lf 93469494558756) (lf 1827033) (lf 1827033))) (node (node (lf 11476770955) (lf 3326245) (lf 11476770955) (lf 11476770955)) (node (lf 128655344107691) (lf 138549069316126) (lf 128655344107691) (lf 128655344107691)) (node (lf 8523341855) (lf 1004403883382341674) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 130854635290686) (lf 16980353237) (lf 16980353237))) (node (node (lf 114908697059465) (lf 3375457) (lf 114908697059465) (lf 114908697059465)) (node (lf 3288702993) (lf 100067638165556) (lf 3288702993) (lf 3288702993)) (node (lf 128106595147973) (lf 6789140484234552836104) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 8560226090190170095654) (lf 15503777959) (lf 15503777959))) (node (node (lf 10330573011789929414664) (lf 7600833256674315042832) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 99517816152213) (lf 113263120072776) (lf 99517816152213) (lf 99517816152213)) (node (lf 131405532684431) (lf 7231889365801174908940) (lf 131405532684431) (lf 131405532684431)) (lf 16577880243))) (node (node (node (lf 10134610055) (lf 17047716064) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 139648178307096) (lf 22542605918217) (lf 22542605918217)) (node (lf 105015911276699) (lf 1004396185324437524) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385289) (lf 114360350015526) (lf 5973385289) (lf 5973385289))) (node (node (lf 95117487743115) (lf 3408183) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055082509) (lf 9297978760649094119464) (lf 26941055082509) (lf 26941055082509)) (node (lf 35738356260921) (lf 1071979318672736304) (lf 35738356260921) (lf 35738356260921)) (node (lf 1585320401457315920) (lf 7674593222366639472676) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 82814444134824463330082835) (lf 3342701) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105564995911824) (lf 138550545711156) (lf 105564995911824) (lf 105564995911824)) (node (lf 8560262142083443753096) (lf 792708305234821128) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742795) (lf 8707718980185845383210) (lf 7315742795) (lf 7315742795))) (node (node (lf 972878684850651272) (lf 112159850332176) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 34638441930791) (lf 1687630) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750363153) (lf 1044912086343712780) (lf 53331750363153) (lf 53331750363153)) (lf 139104664330421))) (node (node (node (lf 79791760605869320014209030) (lf 3326217) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128457) (lf 8264916051025648255006) (lf 57727649128457) (lf 57727649128457)) (node (lf 4094124085) (lf 14966980688) (lf 4094124085) (lf 4094124085)) (node (lf 614427) (lf 101166881374256) (lf 614427) (lf 614427))) (node (node (lf 43432789811215) (lf 3408193) (lf 43432789811215) (lf 43432789811215)) (node (lf 130304007577765) (lf 116559507521576) (lf 130304007577765) (lf 130304007577765)) (node (lf 11953940561512800755716) (lf 1044957721847988286) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7852597349) (lf 9002812838871671652388) (lf 7852597349) (lf 7852597349))) (node (node (lf 117108257235091) (lf 3506557) (lf 117108257235091) (lf 117108257235091)) (node (lf 133602945163411) (lf 1490998) (lf 133602945163411) (lf 133602945163411)) (node (lf 100344827939107644646129676) (lf 81373255860236) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13429720636300764741676) (lf 828760191998033970) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10478164998019837231116) (lf 6862900447727854010392) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 105015642742935) (lf 1004379691844468744) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008921229187940496) (lf 765690006005432334) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1144050111280365750)))) (node (node (node (node (lf 872488965) (lf 14020088513050675347516) (lf 872488965) (lf 872488965)) (node (lf 10773348923201055662084) (lf 6862999526919656341528) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 11511025036863824265240) (lf 1004392886252634124) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 729171) (lf 765693304540315668) (lf 729171) (lf 729171))) (node (node (lf 7379454313395251101828) (lf 3522845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 105563719991326) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4362592287) (lf 1099000915631702052) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 134152767569976) (lf 8389402717) (lf 8389402717))) (node (node (lf 44533509398543) (lf 3211601) (lf 44533509398543) (lf 44533509398543)) (node (lf 2886000655) (lf 9371783753541599313964) (lf 2886000655) (lf 2886000655)) (node (lf 15503794375) (lf 96766150443016) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 7010555472807673069606) (lf 1892455) (lf 1892455))) (node (node (lf 10671562903) (lf 6715326490739862650896) (lf 10671562903) (lf 10671562903)) (node (lf 31339638464533) (lf 139650460008506) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 6493992581253686394892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712696983758) (lf 1099005860212703292) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 13221601413) (lf 17114816759) (lf 13221601413) (lf 13221601413)) (node (lf 100616656707719) (lf 109961363914776) (lf 100616656707719) (lf 100616656707719)) (node (lf 864792845361676440) (lf 1004392886386851854) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728711) (lf 11006345252) (lf 1728711) (lf 1728711))) (node (node (lf 13624270987) (lf 3326247) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 9372080983420424912926) (lf 1417261) (lf 1417261)) (node (lf 106115691372703) (lf 1044957720505810986) (lf 106115691372703) (lf 106115691372703)) (node (lf 778319) (lf 127557308317776) (lf 778319) (lf 778319))) (node (node (lf 114910844559501) (lf 3490145) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737416605737) (lf 9371783757939645825076) (lf 35737416605737) (lf 35737416605737)) (node (lf 128107132035269) (lf 8707601867903835865096) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282128667113555558440) (lf 7674638261661448142890) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84122774184073) (lf 98965710602256) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702591025317) (lf 139651399532616) (lf 134702591025317) (lf 134702591025317)) (node (lf 8781650092566125265038) (lf 6789194529629104635916) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 68727329415253))) (node (node (node (lf 13356032135) (lf 16913268928) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128487) (lf 6862945487022662680606) (lf 57727649128487) (lf 57727649128487)) (node (lf 102816351084699) (lf 14966636582) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973286937) (lf 96768432144426) (lf 5973286937) (lf 5973286937))) (node (node (lf 112709673787525) (lf 3178809) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416781) (lf 102265856147496) (lf 59926672416781) (lf 59926672416781)) (node (lf 11806208975238779568176) (lf 1099000916571226162) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843877) (lf 6789167521225479897124) (lf 843877) (lf 843877))) (node (node (lf 12013723795) (lf 3195253) (lf 12013723795) (lf 12013723795)) (node (lf 11289668611578937106450) (lf 102266795671606) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 13893214411) (lf 7010591485112017682440) (lf 13893214411) (lf 13893214411)) (node (lf 16846266603) (lf 8707691961886615994416) (lf 16846266603) (lf 16846266603))) (node (node (lf 3959676955) (lf 116557896908816) (lf 3959676955) (lf 3959676955)) (node (lf 93696104730989123407855638) (lf 139651802185806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858316945) (lf 8707908114877520871436) (lf 114912858316945) (lf 114912858316945)) (lf 1135041812513849524))) (node (node (node (lf 110510650499207) (lf 3408145) (lf 110510650499207) (lf 110510650499207)) (node (lf 92919941079177) (lf 8264952079822667284510) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362575925) (lf 15839518828) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 114361021104176) (lf 1810643) (lf 1810643))) (node (node (lf 113809185431691) (lf 3522881) (lf 113809185431691) (lf 113809185431691)) (node (lf 1062946280693907620) (lf 1376296) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 112713432342661) (lf 1044957723055947856) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 9002839860469435924516) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136316053) (lf 3408255) (lf 117110136316053) (lf 117110136316053)) (node (lf 1089973376486105234) (lf 105565599039546) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 130305886871749) (lf 90169349013516) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 855785088431390776) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10551960982613777399830) (lf 9297870665461944008728) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9076653869361651925142) (lf 1004392885984198664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990867) (lf 90169885884436) (lf 1990867) (lf 1990867)) (lf 8523833459))))) (node (node (node (node (node (lf 155653) (lf 16980599019) (lf 155653) (lf 155653)) (node (lf 105014032031887) (lf 8264898033328603856920) (lf 105014032031887) (lf 105014032031887)) (node (lf 35737953558581) (lf 122604673794056) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632852) (lf 101165002326036) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 92918464454789) (lf 3178773) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160359) (lf 6863008537417445982238) (lf 128105521160359) (lf 128105521160359)) (node (lf 8389107765) (lf 1004396186398179364) (lf 8389107765) (lf 8389107765)) (node (lf 2056415) (lf 101167015591986) (lf 2056415) (lf 2056415))) (node (node (lf 113810124955783) (lf 3260741) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288686631) (lf 9372080988917983051816) (lf 3288686631) (lf 3288686631)) (node (lf 117111747289221) (lf 6051162634893771505672) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 1062939679261163556) (lf 15906709733) (lf 15906709733))) (node (node (lf 954862087049461892) (lf 5829855753602429288464) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339638579221) (lf 112162668904506) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306960662733) (lf 101164465455116) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135037413930598572) (lf 1098979471933276216) (lf 1135037413930598572) (lf 1135037413930598572)))) (node (node (node (lf 2483134469) (lf 16980599021) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 9371756720948718764056) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115288719513) (lf 1004403881369075724) (lf 106115288719513) (lf 106115288719513)) (node (lf 679959) (lf 828743699323617300) (lf 679959) (lf 679959))) (node (node (lf 2885787659) (lf 3490079) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 112160789856286) (lf 1400875) (lf 1400875)) (node (lf 69823216705591) (lf 1004403883113906214) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369933) (lf 15838576700) (lf 8389369933) (lf 8389369933))) (node (node (lf 10035389073414974177288) (lf 3539285) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4228177935) (lf 116559775957036) (lf 4228177935) (lf 4228177935)) (node (lf 1035941177416278150) (lf 114358336749576) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577798375) (lf 8560118003799113007142) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671546503) (lf 6641584550441164013584) (lf 10671546503) (lf 10671546503)) (node (lf 64325524299797) (lf 9298167925027583557696) (lf 64325524299797) (lf 64325524299797)) (node (lf 100949364644900102929432590) (lf 8707601870102859120652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696983758) (lf 8781587032269226901566) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 1105927) (lf 17114718399) (lf 1105927) (lf 1105927)) (node (lf 126456052383911) (lf 123155503644696) (lf 126456052383911) (lf 126456052383911)) (node (lf 33539064487979) (lf 122605076447246) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826967) (lf 129753378816036) (lf 1826967) (lf 1826967))) (node (node (lf 1140957195) (lf 3162419) (lf 1140957195) (lf 1140957195)) (node (lf 33538124898341) (lf 98967321215016) (lf 33538124898341) (lf 33538124898341)) (node (lf 140200551866527) (lf 950360688256548912) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 134155988795496) (lf 2089183) (lf 2089183))) (node (node (lf 936845489248256140) (lf 3178857) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 106114751766697) (lf 113261777895476) (lf 106114751766697) (lf 106114751766697)) (node (lf 119311039013001) (lf 7010510420318724866056) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108541542600) (lf 8560118005998136262698) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 119309428007061) (lf 9371765723749927010320) (lf 119309428007061) (lf 119309428007061)) (node (lf 1098979476296319124) (lf 123158993305676) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 44535523155985) (lf 9002803818478277361676) (lf 44535523155985) (lf 44535523155985)) (lf 13724904574675183108148))) (node (node (node (lf 22541666230281) (lf 3293443) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786647049) (lf 92369580261406) (lf 26940786647049) (lf 26940786647049)) (node (lf 1126004372998013082) (lf 14966784056) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272217) (lf 107763548586026) (lf 15101272217) (lf 15101272217))) (node (node (lf 7527046280383705464964) (lf 3440955) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 105564391079976) (lf 97318390292645) (lf 97318390292645)) (node (lf 106115691389105) (lf 1062972119954849848) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990885) (lf 6789194542823244169252) (lf 1990885) (lf 1990885))) (node (node (lf 3556974613) (lf 3449251) (lf 3556974613) (lf 3556974613)) (node (lf 100617462112403) (lf 9371810780636921724982) (lf 100617462112403) (lf 100617462112403)) (node (lf 1679437) (lf 1071931485487333384) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 1062946276330930224) (lf 16040943787) (lf 16040943787))) (node (node (lf 12550627467) (lf 139647641436176) (lf 12550627467) (lf 12550627467)) (node (lf 135802102669491) (lf 139653010145376) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912724066449) (lf 9529950222) (lf 114912724066449) (lf 114912724066449)) (lf 8523800691)))) (node (node (node (node (lf 1138821) (lf 17114816699) (lf 1138821) (lf 1138821)) (node (lf 999903581552459918) (lf 9371702677753190219800) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35737953558553) (lf 1062972116733624328) (lf 35737953558553) (lf 35737953558553)) (node (lf 134705007206549) (lf 129752305074196) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 110512261111941) (lf 3424537) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168319113) (lf 9371765731446508404766) (lf 101716168319113) (lf 101716168319113)) (node (lf 35738356244535) (lf 1004403882979688484) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056395) (lf 134152364916786) (lf 2056395) (lf 2056395))) (node (node (lf 927828394321764486) (lf 3375433) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4228259879) (lf 98967589650476) (lf 4228259879) (lf 4228259879)) (node (lf 1026932878649892996) (lf 630578718649188360) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443613413) (lf 8707908128071660404772) (lf 16443613413) (lf 16443613413))) (node (node (lf 1677910023) (lf 83572547584016) (lf 1677910023) (lf 1677910023)) (node (lf 64325524299827) (lf 123157785346106) (lf 64325524299827) (lf 64325524299827)) (node (lf 121509793800333) (lf 114358605185036) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413527748780) (lf 1044939574134423612) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 4630814725) (lf 1139548161054703836) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682631073957) (lf 9371765728147973521432) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 101716973658265) (lf 1004407179904008204) (lf 101716973658265) (lf 101716973658265)) (node (lf 974871) (lf 1098959680723976212) (lf 974871) (lf 974871))) (node (node (lf 80396297311661228071944203) (lf 3227941) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 129205167038635) (lf 9298167906335885885470) (lf 129205167038635) (lf 129205167038635)) (node (lf 4228309023) (lf 1044957720237375526) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 114361960628286) (lf 15101305037) (lf 15101305037))) (node (node (lf 97316511015053) (lf 3391835) (lf 97316511015053) (lf 97316511015053)) (node (lf 1450033) (lf 138550008840236) (lf 1450033) (lf 1450033)) (node (lf 57729259970569) (lf 6125057697579801018376) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1098969576328626214) (lf 16040911047) (lf 16040911047))) (node (node (lf 1253401) (lf 92368640737296) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 9372081002112122585152) (lf 101716973740197) (lf 101716973740197)) (node (lf 131405666967695) (lf 6494019602851450667020) (lf 131405666967695) (lf 131405666967695)) (lf 16577896691))) (node (node (node (lf 10134560903) (lf 17114833089) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 138548666662936) (lf 1384489) (lf 1384489)) (node (lf 94905178115550791936065562) (lf 1062972117136277518) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798002143725928598) (lf 101166210285606) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 42334217707533) (lf 3326259) (lf 42334217707533) (lf 42334217707533)) (node (lf 59927477723179) (lf 7600878305864728363048) (lf 59927477723179) (lf 59927477723179)) (node (lf 1144019871287656606) (lf 1004407182319927344) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 12986944728738600517712) (lf 6494001601647080685604) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 3422724115) (lf 3178861) (lf 3422724115) (lf 3422724115)) (node (lf 105564995944616) (lf 123157382692916) (lf 105564995944616) (lf 105564995944616)) (node (lf 8560226109437932765320) (lf 6789167505832317108232) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108407095464) (lf 1044928579018129450) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 972878684850667668) (lf 109960827043856) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1499191) (lf 138552156323916) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 855760899175579660) (lf 53331750395977) (lf 53331750395977)) (lf 134706483601589))) (node (node (node (lf 79791760533807327459983364) (lf 3178761) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112224777) (lf 6715389548831227346974) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738222026797) (lf 14966833214) (lf 35738222026797) (lf 35738222026797)) (node (lf 761883) (lf 130853293113386) (lf 761883) (lf 761883))) (node (node (lf 1171471) (lf 3277117) (lf 1171471) (lf 1171471)) (node (lf 130303739125925) (lf 112161460944936) (lf 130303739125925) (lf 130303739125925)) (node (lf 106115624272048) (lf 127558314950716) (lf 106115624272048) (lf 106115624272048)) (node (lf 133056612319460) (lf 8707655926492527198244) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 5704687637) (lf 3391869) (lf 5704687637) (lf 5704687637)) (node (lf 133602810945683) (lf 113261912113206) (lf 133602810945683) (lf 133602810945683)) (node (lf 59928820162573) (lf 8707908112678497615880) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 8560226095687728234544) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1279072873453092876) (lf 6346391613663047041048) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 105015642841255) (lf 2080894) (lf 105015642841255) (lf 105015642841255)) (node (lf 941365585509941392) (lf 130851414065166) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114783975)))) (node (node (node (node (lf 1204363) (lf 2072701) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 94568200896536) (lf 29140078370853) (lf 29140078370853)) (node (lf 31339638497305) (lf 14161117196) (lf 31339638497305) (lf 31339638497305)) (node (lf 9003002018649834406036) (lf 738671706776043540) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 110512261243017) (lf 3440925) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 102265185058846) (lf 128105521225897) (lf 128105521225897)) (node (lf 4362592311) (lf 1044957720103157796) (lf 4362592311) (lf 4362592311)) (node (lf 1810525) (lf 114361557975096) (lf 1810525) (lf 1810525))) (node (node (lf 26939175854093) (lf 3539277) (lf 26939175854093) (lf 26939175854093)) (node (lf 7449600049) (lf 9371765739143089799212) (lf 7449600049) (lf 7449600049)) (node (lf 5302198343) (lf 90169080578056) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 8560054953404329705510) (lf 16443547813) (lf 16443547813))) (node (node (lf 3691241495) (lf 6198817656675055681552) (lf 3691241495) (lf 3691241495)) (node (lf 33538930286629) (lf 138550948364346) (lf 33538930286629) (lf 33538930286629)) (node (lf 8117504253868195217548) (lf 134149814779916) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735119) (lf 1044942872669356092) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 13221568645) (lf 14093884496544365527102) (lf 13221568645) (lf 13221568645)) (node (lf 3691323431) (lf 9371783742546483036184) (lf 3691323431) (lf 3691323431)) (node (lf 864792845495992472) (lf 1071979316256817164) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1777863) (lf 96768029491236) (lf 1777863) (lf 1777863))) (node (node (lf 13624254603) (lf 3162407) (lf 13624254603) (lf 13624254603)) (node (lf 128654404575370) (lf 139648580960286) (lf 128654404575370) (lf 128654404575370)) (node (lf 106115691405495) (lf 122606955495466) (lf 106115691405495) (lf 106115691405495)) (node (lf 16980353229) (lf 134153170223166) (lf 16980353229) (lf 16980353229))) (node (node (lf 114910844559503) (lf 3408225) (lf 114910844559503) (lf 114910844559503)) (node (lf 4362477609) (lf 8264979113515059462196) (lf 4362477609) (lf 4362477609)) (node (lf 110514274869385) (lf 738665109706276872) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 8707908129171172032550) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10330573028832560988180) (lf 94567664025616) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 134702322573477) (lf 123158724870216) (lf 134702322573477) (lf 134702322573477)) (node (lf 8781650092566125297862) (lf 7674611223571009454092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16846315699))) (node (node (node (lf 11208351879) (lf 17047716032) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 9372080980121890029592) (lf 57727112241189) (lf 57727112241189)) (node (lf 138001528610995) (lf 1062972117538930708) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385241) (lf 127554489745446) (lf 5973385241) (lf 5973385241))) (node (node (lf 112709673787531) (lf 3424567) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926672416805) (lf 9371765736944066543656) (lf 59926672416805) (lf 59926672416805)) (node (lf 35738356260913) (lf 1004403883919212594) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305041) (lf 8560036937906308562980) (lf 15101305041) (lf 15101305041))) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 138550545711156) (lf 1466419) (lf 1466419)) (node (lf 1663051) (lf 8560081958509419560968) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 801737494722134064) (lf 7315742763) (lf 7315742763))) (node (node (lf 1269787) (lf 9298077826646756917264) (lf 1269787) (lf 1269787)) (node (lf 34638307680295) (lf 138552290541646) (lf 34638307680295) (lf 34638307680295)) (node (lf 12396576851988690042896) (lf 1062926485121630220) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 134705544077493))) (node (node (node (lf 79791760605869320014209028) (lf 3391755) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999369) (lf 94568603549726) (lf 57728185999369) (lf 57728185999369)) (node (lf 68723570860085) (lf 15570985064) (lf 68723570860085) (lf 68723570860085)) (node (lf 1007643) (lf 11811651632) (lf 1007643) (lf 1007643))) (node (node (lf 5301739535) (lf 3440961) (lf 5301739535) (lf 5301739535)) (node (lf 130304007577741) (lf 123156577386536) (lf 130304007577741) (lf 130304007577741)) (node (lf 11953940565910847266820) (lf 1062972120357503038) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7047258181) (lf 828752495416639524) (lf 7047258181) (lf 7047258181))) (node (node (lf 117110136283283) (lf 3539325) (lf 117110136283283) (lf 117110136283283)) (node (lf 837769598330101906) (lf 138550679928886) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 114912724082885) (lf 6272559594774731063308) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824868412175078228012) (lf 9002839868166017318962) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1279072875734794252) (lf 7379409281792660979736) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 135802505322663) (lf 1004380791356112904) (lf 135802505322663) (lf 135802505322663)) (node (lf 696403) (lf 792711603769704462) (lf 696403) (lf 696403)) (lf 2056315)))) (node (node (node (node (lf 1409359877) (lf 14020088513050675216444) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927599370608644) (lf 8264952076524132401176) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 106115288719541) (lf 1004393985764278284) (lf 106115288719541) (lf 106115288719541)) (node (lf 778329) (lf 792714902304587796) (lf 778329) (lf 778329))) (node (node (lf 7379454317793297612932) (lf 3359007) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560081976655523119240) (lf 9298023791147809767454) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8523358271) (lf 1004396186532397094) (lf 8523358271) (lf 8523358271)) (node (lf 794717) (lf 12751192124) (lf 794717) (lf 794717))) (node (node (lf 26939175837705) (lf 3375445) (lf 26939175837705) (lf 26939175837705)) (node (lf 7449436199) (lf 105564659515436) (lf 7449436199) (lf 7449436199)) (node (lf 13490512007) (lf 97865662087176) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 7674638259462424887334) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268893319) (lf 86871082516496) (lf 10268893319) (lf 10268893319)) (node (lf 64325255864357) (lf 9298086860234290741312) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 6789140486433576091660) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654017663206) (lf 1099008059235991612) (lf 139654017663206) (lf 139654017663206)))) (node (node (node (lf 11074183301) (lf 17114816751) (lf 11074183301) (lf 11074183301)) (node (lf 127005875314855) (lf 112160387203096) (lf 127005875314855) (lf 127005875314855)) (node (lf 1531963) (lf 1004393985898496014) (lf 1531963) (lf 1531963)) (node (lf 2023635) (lf 104464611000356) (lf 2023635) (lf 2023635))) (node (node (lf 11476885643) (lf 3424553) (lf 11476885643) (lf 11476885643)) (node (lf 26941055131685) (lf 94569274638376) (lf 26941055131685) (lf 26941055131685)) (node (lf 140200686117047) (lf 1062972119015325738) (lf 140200686117047) (lf 140200686117047)) (node (lf 1040479) (lf 129756331606096) (lf 1040479) (lf 1040479))) (node (node (lf 114910844559497) (lf 3514795) (lf 114910844559497) (lf 114910844559497)) (node (lf 26941055115281) (lf 105565196386356) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912455598217) (lf 6494001586253917896712) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621353597059530792) (lf 8560081977201117233194) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 101715094462613) (lf 98965710602256) (lf 101715094462613) (lf 101715094462613)) (node (lf 134702591025301) (lf 138551887888456) (lf 134702591025301) (lf 134702591025301)) (node (lf 8781650092016033906830) (lf 792710504258076684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727329300565))) (node (node (node (lf 7305658333200028598407) (lf 3162371) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 7379454321087469649950) (lf 31338833174537) (lf 31338833174537)) (node (lf 138001260109995) (lf 14161362986) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272277) (lf 97867943788586) (lf 15101272277) (lf 15101272277))) (node (node (lf 112711552868493) (lf 3211577) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538124849165) (lf 102265856147496) (lf 33538124849165) (lf 33538124849165)) (node (lf 1441187619047702584) (lf 122607895019576) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 765702100633337892) (lf 942183) (lf 942183))) (node (node (lf 12013756563) (lf 3228021) (lf 12013756563) (lf 12013756563)) (node (lf 11289920815357227335731) (lf 9297996782744185028662) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 15772262603) (lf 8560117987306438590472) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 855780690384879664) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671579283) (lf 123154966773776) (lf 10671579283) (lf 10671579283)) (node (lf 93696104730989123407757334) (lf 123159530176596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085573321) (lf 81373390077966) (lf 123709085573321) (lf 123709085573321)) (lf 1103514964915290292))) (node (node (node (lf 92919001325703) (lf 3457297) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402149) (lf 98966650126366) (lf 128104447402149) (lf 128104447402149)) (node (lf 68723839311925) (lf 15973638254) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810635) (lf 127555160834096) (lf 1810635) (lf 1810635))) (node (node (lf 87420906365063) (lf 3547567) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707655931444491223180) (lf 138549740404776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 125908377215173) (lf 1062977070374420584) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 855774093315112996) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136283269) (lf 3441023) (lf 117110136283269) (lf 117110136283269)) (node (lf 1089973376620322962) (lf 9298023806540972556346) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 130305886871693) (lf 91268860657676) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 882806686598266936) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10551960982613777399822) (lf 9371657641756916432920) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9076626847213796245654) (lf 1004393985495842824) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728659) (lf 91269397528596) (lf 1728659) (lf 1728659)) (lf 8523833451))))) (node (node (node (node (node (lf 155655) (lf 16980598971) (lf 155655) (lf 155655)) (node (lf 105014031999119) (lf 92369177608216) (lf 105014031999119) (lf 105014031999119)) (node (lf 31339772813353) (lf 1004407179635572744) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726246480931749908) (lf 9932603412) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 110510650499205) (lf 3293461) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716705222821) (lf 7084369466302363254814) (lf 101716705222821) (lf 101716705222821)) (node (lf 8389107757) (lf 950356289404665892) (lf 8389107757) (lf 8389107757)) (node (lf 1826971) (lf 11945869362) (lf 1826971) (lf 1826971))) (node (node (lf 711647915559436422) (lf 3293509) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228259883) (lf 6715425585324827770924) (lf 4228259883) (lf 4228259883)) (node (lf 125907840311429) (lf 6124949611188743929864) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443580645) (lf 1098968476816998436) (lf 16443580645) (lf 16443580645))) (node (node (lf 954862087250813060) (lf 6641512492847125954576) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64325255864371) (lf 113262180548666) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510062301325) (lf 9395732492) (lf 121510062301325) (lf 121510062301325)) (node (lf 1067481769849749676) (lf 8560145035292481929272) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 4630618117) (lf 16980549869) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 8264961083723387158552) (lf 99517413499013) (lf 99517413499013)) (node (lf 101717107875993) (lf 116007872462860) (lf 101717107875993) (lf 101717107875993)) (node (lf 778263) (lf 9002839851673342902292) (lf 778263) (lf 778263))) (node (node (lf 5033271307) (lf 3522847) (lf 5033271307) (lf 5033271307)) (node (lf 3959791659) (lf 113260301500446) (lf 3959791659) (lf 3959791659)) (node (lf 4228341791) (lf 116009617293350) (lf 4228341791) (lf 4228341791)) (node (lf 761933) (lf 15972810812) (lf 761933) (lf 761933))) (node (node (lf 10035389090457605750796) (lf 3359063) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7449600039) (lf 123156845821996) (lf 7449600039) (lf 7449600039)) (node (lf 1646665) (lf 127552476479496) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 855775192826740774) (lf 15638257863) (lf 15638257863))) (node (node (lf 12282224791) (lf 6862945479326081286160) (lf 12282224791) (lf 12282224791)) (node (lf 64324987297813) (lf 1572928) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644899552838074382) (lf 6494001588452941152268) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1990771) (lf 8707800059272789360708) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1006706695) (lf 140204578824383) (lf 1006706695) (lf 1006706695)) (node (lf 126455112851590) (lf 123155503644696) (lf 126455112851590) (lf 126455112851590)) (node (lf 34638576115755) (lf 1004407180038225934) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 134151425392676) (lf 2023623) (lf 2023623))) (node (node (lf 1140957189) (lf 3195187) (lf 1140957189) (lf 1140957189)) (node (lf 24741897609229) (lf 9297969753449839362088) (lf 24741897609229) (lf 24741897609229)) (node (lf 140200551833759) (lf 1004403883784994864) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 130857722298476) (lf 1826975) (lf 1826975))) (node (node (lf 936845489248256136) (lf 3211625) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 97318390276241) (lf 113261777895476) (lf 97318390276241) (lf 97318390276241)) (node (lf 128107132035209) (lf 7674593206973476683784) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542568) (lf 855777391849996330) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 119309428007049) (lf 102264245534736) (lf 119309428007049) (lf 119309428007049)) (node (lf 9002839869819446395028) (lf 1671244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750412361) (lf 828739301277106188) (lf 53331750412361) (lf 53331750412361)) (lf 13724936101521842143284))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128485) (lf 9297915704756752678942) (lf 57727649128485) (lf 57727649128485)) (node (lf 1126002723126591642) (lf 1728572) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564270233) (lf 114360618450986) (lf 14564270233) (lf 14564270233))) (node (node (lf 918828891648401546) (lf 3506491) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318390292621) (lf 109962437656616) (lf 97318390292621) (lf 97318390292621)) (node (lf 12953575609) (lf 1071979319209607224) (lf 12953575609) (lf 12953575609)) (node (lf 1925351) (lf 792723698397610020) (lf 1925351) (lf 1925351))) (node (node (lf 5704458261) (lf 3187075) (lf 5704458261) (lf 5704458261)) (node (lf 133602945179827) (lf 109963377180726) (lf 133602945179827) (lf 133602945179827)) (node (lf 42336231399437) (lf 1098953083654209544) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250155) (lf 1071953475719888944) (lf 16846250155) (lf 16846250155))) (node (node (lf 837756402512576650) (lf 138548129792016) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015777091751) (lf 138553498501216) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556881) (lf 104463134605326) (lf 123709085556881) (lf 123709085556881)) (lf 8523800631)))) (node (node (node (node (lf 1204357) (lf 16846315707) (lf 1204357) (lf 1204357)) (node (lf 999903581552427150) (lf 6641602569237720039448) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 31339772715033) (lf 1071979315988381704) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704470204565) (lf 134150351650836) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 92919001391241) (lf 3522841) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160357) (lf 7084387480700872769566) (lf 128105521160357) (lf 128105521160357)) (node (lf 4362592315) (lf 116009483075620) (lf 4362592315) (lf 4362592315)) (node (lf 1663131) (lf 12348522552) (lf 1663131) (lf 1663131))) (node (node (lf 927828394254614662) (lf 3342667) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288653839) (lf 98967589650476) (lf 3288653839) (lf 3288653839)) (node (lf 1026937276696404100) (lf 8559919828922833928200) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906676933) (lf 8781695104366632828964) (lf 15906676933) (lf 15906676933))) (node (node (lf 3691192343) (lf 83572547584016) (lf 3691192343) (lf 3691192343)) (node (lf 29140480991253) (lf 9298167921729048674362) (lf 29140480991253) (lf 29140480991253)) (node (lf 130305886822541) (lf 127552744914956) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 1062953972912341052) (lf 1957999) (lf 1957999)))) (node (node (node (lf 9463472261) (lf 2089087) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284316102788) (lf 8264979098121896673304) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 106115288604825) (lf 1004410478438940684) (lf 106115288604825) (lf 106115288604825)) (node (lf 103367511432038938879508502) (lf 8707800032884510294036) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 9597722763) (lf 3260709) (lf 9597722763) (lf 9597722763)) (node (lf 129205167022219) (lf 9371954882630858309662) (lf 129205167022219) (lf 129205167022219)) (node (lf 8523341879) (lf 1071979318001647654) (lf 8523341879) (lf 8523341879)) (node (lf 16980386013) (lf 127556100358206) (lf 16980386013) (lf 16980386013))) (node (node (lf 114908697059469) (lf 3440987) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288703017) (lf 139649520484396) (lf 3288703017) (lf 3288703017)) (node (lf 57729796874249) (lf 6272631650169745866760) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 8781505954281794551846) (lf 16040911015) (lf 16040911015))) (node (node (lf 31337759285257) (lf 9297915697060171284496) (lf 31337759285257) (lf 31337759285257)) (node (lf 101716973740181) (lf 112163608428616) (lf 101716973740181) (lf 101716973740181)) (node (lf 113813078204559) (lf 765688906493804556) (lf 113813078204559) (lf 113813078204559)) (lf 16846332147))) (node (node (node (lf 11208302727) (lf 17114603713) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663461) (lf 139648178307096) (lf 26940786663461) (lf 26940786663461)) (node (lf 94905178124557991190806554) (lf 1071979316391034894) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777753) (lf 11140562982) (lf 1777753) (lf 1777753))) (node (node (lf 5167751181) (lf 3424565) (lf 5167751181) (lf 5167751181)) (node (lf 59926403964941) (lf 8264961092519480180776) (lf 59926403964941) (lf 59926403964941)) (node (lf 1144019321196298398) (lf 1044957720908464176) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1585320401457348696) (lf 6789149506826970382372) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 3422740499) (lf 3195245) (lf 3422740499) (lf 3422740499)) (node (lf 97318323159184) (lf 9298167918430513791028) (lf 97318323159184) (lf 97318323159184)) (node (lf 8560262138234951729288) (lf 8560054936911655288840) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 1062942977796046890) (lf 1925227) (lf 1925227))) (node (node (lf 7969822186296669536392) (lf 109960827043856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638441930803) (lf 139651667968076) (lf 34638441930803) (lf 34638441930803)) (node (lf 44535388905489) (lf 882782497342455820) (lf 44535388905489) (lf 44535388905489)) (lf 139104664461525))) (node (node (node (lf 79791760605864921497911300) (lf 3211529) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061833) (lf 6862963501421172195358) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362575931) (lf 14161576004) (lf 4362575931) (lf 4362575931)) (node (lf 1007699) (lf 134151828045866) (lf 1007699) (lf 1007699))) (node (node (lf 1140973579) (lf 3350935) (lf 1140973579) (lf 1140973579)) (node (lf 130303739125901) (lf 113260972589096) (lf 130303739125901) (lf 130303739125901)) (node (lf 1613893) (lf 129757338239036) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 6789203550022498926628) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840614172431630340) (lf 3416479) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816619585683) (lf 116560447045686) (lf 102816619585683) (lf 102816619585683)) (node (lf 59928551661581) (lf 78074720927756) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788191944845590604) (lf 8707908134668730171440) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1279072875734843412) (lf 6641539518842936737816) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 105015642841239) (lf 139654889193596) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229322190992) (lf 8560027918612425900046) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114783927)))) (node (node (node (node (lf 80273610948740) (lf 68727732084797) (lf 80273610948740) (lf 80273610948740)) (node (lf 10773132750418941878276) (lf 94568200896536) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 35737953443865) (lf 14966423564) (lf 35737953443865) (lf 35737953443865)) (node (lf 9002984002601856041108) (lf 9002749779680795328532) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 6198790635083801870468) (lf 3473693) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289417) (lf 9297996769550045495326) (lf 128104984289417) (lf 128104984289417)) (node (lf 35738356211743) (lf 1062972118612672548) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 127555697705016) (lf 6510321749) (lf 6510321749))) (node (node (lf 26939175854089) (lf 3359055) (lf 26939175854089) (lf 26939175854089)) (node (lf 7449485327) (lf 102266124582956) (lf 7449485327) (lf 7449485327)) (node (lf 12027736546106405347334) (lf 91268592222216) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15369543845) (lf 6789194543922755797030) (lf 15369543845) (lf 15369543845))) (node (node (lf 3691175943) (lf 6346391609265000529936) (lf 3691175943) (lf 3691175943)) (node (lf 33538930286613) (lf 139650460008506) (lf 33538930286613) (lf 33538930286613)) (node (lf 8707800064226900869260) (lf 6125057699778824273932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773485263) (lf 1062957271447273532) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 10000375941) (lf 14093884494345342271550) (lf 10000375941) (lf 10000375941)) (node (lf 3691307015) (lf 105563317338136) (lf 3691307015) (lf 3691307015)) (node (lf 833265998702641304) (lf 1099000914021089292) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2023641) (lf 97867541135396) (lf 2023641) (lf 2023641))) (node (node (lf 10403045515) (lf 3211559) (lf 10403045515) (lf 10403045515)) (node (lf 1053944578930204810) (lf 138549069316126) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 106115691405471) (lf 1004407181917274154) (lf 106115691405471) (lf 106115691405471)) (node (lf 1135030266232471756) (lf 114362363281476) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 97316510998665) (lf 3440993) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288670225) (lf 102266661453876) (lf 3288670225) (lf 3288670225)) (node (lf 128107132035271) (lf 7010501413119470108680) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621353597059760200) (lf 792726996932493354) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10330573028832560988168) (lf 94567664025616) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 134702322573461) (lf 1638472) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191291231262545068174) (lf 8707628891700623392780) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9224480056519836713138))) (node (node (node (lf 13355835527) (lf 139654889996480) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061863) (lf 6641584558137745408030) (lf 31339370061863) (lf 31339370061863)) (node (lf 105015911211163) (lf 14161313828) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288969) (lf 129753513033766) (lf 6510288969) (lf 6510288969))) (node (node (lf 112711552835723) (lf 3506487) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538393350157) (lf 7379535391378320605224) (lf 33538393350157) (lf 33538393350157)) (node (lf 35738356228145) (lf 1044957721042681906) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101272273) (lf 8707610890496253411364) (lf 15101272273) (lf 15101272273))) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 32439284441139) (lf 139650057355316) (lf 32439284441139) (lf 32439284441139)) (node (lf 5302231115) (lf 6789203534629336137736) (lf 5302231115) (lf 5302231115)) (node (lf 7449960523) (lf 828759092486406192) (lf 7449960523) (lf 7449960523))) (node (node (lf 253979) (lf 113259361976336) (lf 253979) (lf 253979)) (node (lf 93694038668630720082395158) (lf 139651802185806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912858317001) (lf 1098955282677465100) (lf 114912858317001) (lf 114912858317001)) (lf 1135041812513980628))) (node (node (node (lf 84122371432583) (lf 3244301) (lf 84122371432583) (lf 84122371432583)) (node (lf 89462576903014139050622984) (lf 9371720695450234617886) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 4094124077) (lf 15571083368) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608356753915930) (lf 104465416306736) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 5301854223) (lf 3473729) (lf 5301854223) (lf 5301854223)) (node (lf 130303739076749) (lf 9298167911833444024360) (lf 130303739076749) (lf 130303739076749)) (node (lf 11953940565911115702276) (lf 1071979319612260414) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7047258149) (lf 8560118002699601379364) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516071190661) (lf 3359103) (lf 99516071190661) (lf 99516071190661)) (node (lf 1089973376620331187) (lf 139650191573046) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 130306155323595) (lf 6493920523659648335884) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639757) (lf 855781789896507442) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1302559) (lf 86871619387416) (lf 1302559) (lf 1302559)) (node (lf 7010591510958326464662) (lf 14161084424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 679955) (lf 828740400788733966) (lf 679955) (lf 679955)) (lf 8523849851)))) (node (node (node (node (lf 2483101701) (lf 14020088513050138345532) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 98966247473176) (lf 99517413531813) (lf 99517413531813)) (node (lf 101717107974313) (lf 1004396184787566604) (lf 101717107974313) (lf 101717107974313)) (node (lf 729159) (lf 8707655917696434176020) (lf 729159) (lf 729159))) (node (node (lf 7379454317793767399558) (lf 3408159) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8560118005452542083208) (lf 9371810767442782191646) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 69823350956063) (lf 950356289538883622) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 13153894460) (lf 6241820749) (lf 6241820749))) (node (node (lf 44531361882121) (lf 3391829) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228210703) (lf 109962706092076) (lf 4228210703) (lf 4228210703)) (node (lf 15503843527) (lf 101164197019656) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 8560081975002093977638) (lf 7047274535) (lf 7047274535))) (node (node (lf 12282175639) (lf 86871082516496) (lf 12282175639) (lf 12282175639)) (node (lf 64325255864341) (lf 116561118134336) (lf 64325255864341) (lf 64325255864341)) (node (lf 1695823) (lf 738667308729532428) (lf 1695823) (lf 1695823)) (node (lf 131407344877774) (lf 7674728344649111994430) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 13221666949) (lf 17114816703) (lf 13221666949) (lf 13221666949)) (node (lf 127004935774343) (lf 112160387203096) (lf 127004935774343) (lf 127004935774343)) (node (lf 34638710399027) (lf 1004396184921784334) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728663) (lf 107763145932836) (lf 1728663) (lf 1728663))) (node (node (lf 13624500363) (lf 3162411) (lf 13624500363) (lf 13624500363)) (node (lf 33538393350187) (lf 6715425583125804515368) (lf 33538393350187) (lf 33538393350187)) (node (lf 140200686117023) (lf 1071979318270083114) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 130855843250256) (lf 778271) (lf 778271))) (node (node (lf 792713258540826760) (lf 3539297) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 35737416605713) (lf 109963242962996) (lf 35737416605713) (lf 35737416605713)) (node (lf 128107668906181) (lf 6567788562548890320904) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621353596925313064) (lf 8707655929791062081578) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 101715094462601) (lf 9297969740255699828752) (lf 101715094462601) (lf 101715094462601)) (node (lf 134702322458773) (lf 139651399532616) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712209) (lf 7231916387398939181068) (lf 1712209) (lf 1712209)) (lf 68727329300533))) (node (node (node (lf 1122313) (lf 3227907) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 7527028273677414498334) (lf 57728185999399) (lf 57728185999399)) (node (lf 855786745484361882) (lf 14966669354) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368585) (lf 101166478721066) (lf 14564368585) (lf 14564368585))) (node (node (lf 112711552835717) (lf 3277113) (lf 112711552835717) (lf 112711552835717)) (node (lf 59927477723173) (lf 9297996775047603634216) (lf 59927477723173) (lf 59927477723173)) (node (lf 1441187619047702576) (lf 1004407182856798264) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1594336947366314084) (lf 7674611236765148987428) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11289920813158069854226) (lf 9371783759039157452854) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 13758980235) (lf 8707691939896383438856) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 882802288551755824) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671579275) (lf 123154966773776) (lf 10671579275) (lf 10671579275)) (node (lf 93696104730988573316399126) (lf 1736788) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 114912858284177) (lf 91268994875406) (lf 114912858284177) (lf 114912858284177)) (lf 9298262528114529304756))) (node (node (node (lf 110511187370119) (lf 3522833) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716705222823) (lf 98966650126366) (lf 101716705222823) (lf 101716705222823)) (node (lf 4362575917) (lf 15973736558) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 129754184122416) (lf 2056413) (lf 2056413))) (node (node (lf 113809185431687) (lf 3178821) (lf 113809185431687) (lf 113809185431687)) (node (lf 1062946280693907596) (lf 139649252048936) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 117111478853765) (lf 1071984269629177960) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 882795691481989156) (lf 7852564549) (lf 7852564549))) (node (node (lf 810731505810817156) (lf 3473791) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482805) (lf 9371810782835944980538) (lf 1482805) (lf 1482805)) (node (lf 121510062301381) (lf 93467883945996) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307497500845) (lf 1044936275599523896) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10551960982613777367054) (lf 6641584554839210524696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9076653869361651826838) (lf 1004396184519131144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 93468420816916) (lf 1744981) (lf 1744981)) (lf 8523833403))))) (node (node (node (node (node (lf 1161938600137375748) (lf 17114816755) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 999886538786652302) (lf 92369177608216) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 31339772813337) (lf 1004417075240370184) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704738771141) (lf 104463537258516) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 92919001325701) (lf 3375385) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121808009) (lf 8264961087021922041886) (lf 97318121808009) (lf 97318121808009)) (node (lf 95509714830349899919687724) (lf 1004399484933111844) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 2056403) (lf 104465550524466) (lf 2056403) (lf 2056403))) (node (node (lf 927820697673220230) (lf 3342661) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288686607) (lf 6862999537914772619308) (lf 3288686607) (lf 3288686607)) (node (lf 125908377182341) (lf 6493884492663606050824) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241477) (lf 8560145024297365651492) (lf 15638241477) (lf 15638241477))) (node (node (lf 1237015) (lf 6715299469142098378768) (lf 1237015) (lf 1237015)) (node (lf 33538661834789) (lf 116560715481146) (lf 33538661834789) (lf 33538661834789)) (node (lf 130306155323533) (lf 104463000387596) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 8707908139066776682552) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 2483200005) (lf 16980549853) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 100065759117336) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115288703145) (lf 122604942229516) (lf 106115288703145) (lf 106115288703145)) (node (lf 974919) (lf 855765297222090772) (lf 974919) (lf 974919))) (node (node (lf 2885804043) (lf 3178789) (lf 2885804043) (lf 2885804043)) (node (lf 10994736881380184383498) (lf 116558836432926) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8523341883) (lf 122606687060006) (lf 8523341883) (lf 8523341883)) (node (lf 1024093) (lf 16375513148) (lf 1024093) (lf 1024093))) (node (node (lf 10035389090457605750792) (lf 3424599) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7449403407) (lf 1409068) (lf 7449403407) (lf 7449403407)) (node (lf 57729796874309) (lf 129751499767816) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 1044926379994873894) (lf 15638257831) (lf 15638257831))) (node (node (lf 12282159239) (lf 8264898028930557345808) (lf 12282159239) (lf 12282159239)) (node (lf 93089501971846011145191444) (lf 138551351017536) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912858300559) (lf 6789149493632830849036) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255348851) (lf 9003074071839315427408) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 2617319431) (lf 9408965512754617893054) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981128999046) (lf 9298167903037351002136) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 94905178124558541550665754) (lf 1004417075643023374) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1630359) (lf 93469628776486) (lf 1630359) (lf 1630359))) (node (node (lf 3020038157) (lf 3227955) (lf 3020038157) (lf 3020038157)) (node (lf 59926403964965) (lf 9371756729744811786280) (lf 59926403964965) (lf 59926403964965)) (node (lf 1144019871287689398) (lf 116010288382000) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1843297) (lf 134156257230956) (lf 1843297) (lf 1843297))) (node (node (lf 936845489248239752) (lf 3309929) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751766673) (lf 116560312827956) (lf 106114751766673) (lf 106114751766673)) (node (lf 8560262142083443769540) (lf 8560036922513145774088) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1049465172316979368) (lf 882798990016872490) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 828746454143238280) (lf 102264245534736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1098977826827436180) (lf 138552156323916) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 44535523123217) (lf 8560117989505461846028) (lf 44535523123217) (lf 44535523123217)) (lf 139104664576213))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833158153) (lf 9371702681051725103134) (lf 31338833158153) (lf 31338833158153)) (node (lf 9224227823600260169882) (lf 1826876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008925627771322520) (lf 127554758180906) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 918828891447050372) (lf 3178813) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577771) (lf 109962437656616) (lf 130304007577771) (lf 130304007577771)) (node (lf 12953575601) (lf 116011227922492) (lf 12953575601) (lf 12953575601)) (node (lf 1990887) (lf 7674638258362913259556) (lf 1990887) (lf 1990887))) (node (node (lf 46732801155093) (lf 3219847) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816485367955) (lf 112162400469046) (lf 102816485367955) (lf 102816485367955)) (node (lf 59928820162629) (lf 7674701293364533772296) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 1098975073886765104) (lf 15772246187) (lf 15772246187))) (node (node (lf 4093812749) (lf 139647641436176) (lf 4093812749) (lf 4093812749)) (node (lf 101717107859607) (lf 139653010145376) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085524113) (lf 114358739402766) (lf 123709085524113) (lf 123709085524113)) (lf 17114783987)))) (node (node (node (node (lf 1138823) (lf 16846250171) (lf 1138823) (lf 1138823)) (node (lf 8191210140077751713934) (lf 6715389545532692463640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35737953542185) (lf 1004380791624548364) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002018649834406084) (lf 6567779561946705330196) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 110511187435657) (lf 3375389) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447385737) (lf 8264979101420431556638) (lf 128104447385737) (lf 128104447385737)) (node (lf 35738356244511) (lf 122606552842276) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056347) (lf 104465953177656) (lf 2056347) (lf 2056347))) (node (node (lf 1187857) (lf 3391821) (lf 1187857) (lf 1187857)) (node (lf 7449485351) (lf 9371756731943835041836) (lf 7449485351) (lf 7449485351)) (node (lf 1026937276964839556) (lf 78074452492296) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906676901) (lf 6494019617145101828134) (lf 15906676901) (lf 15906676901))) (node (node (lf 3691175955) (lf 9297843639466133225488) (lf 3691175955) (lf 3691175955)) (node (lf 64324987412517) (lf 9371954898024021098554) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306960629901) (lf 129751768203276) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735147) (lf 1071961172301299772) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 10000343173) (lf 14093884496544902529118) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682362613892) (lf 102264782405656) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7084382990303170461848) (lf 1044957718492545036) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1777875) (lf 91270471270436) (lf 1777875) (lf 1777875))) (node (node (lf 10403029131) (lf 3309861) (lf 10403029131) (lf 10403029131)) (node (lf 102266125508746) (lf 1294366) (lf 102266125508746) (lf 102266125508746)) (node (lf 69823216672799) (lf 1004399485335765034) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832804045) (lf 129755123646526) (lf 14832804045) (lf 14832804045))) (node (node (lf 97316511015049) (lf 3318163) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362477613) (lf 6863008549512073887796) (lf 4362477613) (lf 4362477613)) (node (lf 99135164195684672269221896) (lf 6493992579054663139336) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 9002866883166711824422) (lf 16577781927) (lf 16577781927))) (node (node (lf 10330428896601853558792) (lf 6641602564839673528336) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 134702591025331) (lf 9298077857433082495048) (lf 134702591025331) (lf 134702591025331)) (node (lf 131405532717199) (lf 7010528436916257636364) (lf 131405532717199) (lf 131405532717199)) (lf 16443662515))) (node (node (node (lf 13355786375) (lf 16980385985) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174565) (lf 138548666662936) (lf 31338833174565) (lf 31338833174565)) (node (lf 105015911276715) (lf 14161182740) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 104464745218086) (lf 6510288981) (lf 6510288981))) (node (node (lf 81000834017446539126980612) (lf 3359031) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350181) (lf 100066832859176) (lf 33538393350181) (lf 33538393350181)) (node (lf 1581121) (lf 1062972119417978928) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 747687702123823140) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 3422773267) (lf 3244397) (lf 3422773267) (lf 3422773267)) (node (lf 105564995944592) (lf 1474612) (lf 105564995944592) (lf 105564995944592)) (node (lf 8560262142083443769480) (lf 6789194527430081380360) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 1098971775351881770) (lf 7449976939) (lf 7449976939))) (node (node (lf 972878684850667656) (lf 112159850332176) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 31339772796967) (lf 123159127523406) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750395921) (lf 936825693676208140) (lf 53331750395921) (lf 53331750395921)) (lf 139104664461493))) (node (node (node (lf 79791760605869319544422404) (lf 3293449) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728186064937) (lf 7600833264370896437278) (lf 57728186064937) (lf 57728186064937)) (node (lf 68723839311931) (lf 14161674320) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007691) (lf 97868346441776) (lf 1007691) (lf 1007691))) (node (node (lf 2080514063) (lf 3375425) (lf 2080514063) (lf 2080514063)) (node (lf 97318390243469) (lf 113260972589096) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734412161093) (lf 134154579509308) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 801730897652367396) (lf 7315726437) (lf 7315726437))) (node (node (lf 99516071190675) (lf 3441021) (lf 99516071190675) (lf 99516071190675)) (node (lf 133603213631667) (lf 123157516910646) (lf 133603213631667) (lf 133603213631667)) (node (lf 100344237589254090412032012) (lf 639588116927201292) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788191944845590572) (lf 9003074054247129382960) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1279072875734843404) (lf 6715326495137909162008) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 135802505322675) (lf 139654889193596) (lf 135802505322675) (lf 135802505322675)) (node (lf 1008921229322158224) (lf 747675607495917582) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16577781943)))) (node (node (node (node (lf 1089541) (lf 68727329366077) (lf 1089541) (lf 1089541)) (node (lf 10773348927599370633253) (lf 6715425574329711493144) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 94298575369917379513745432) (lf 950349690724188172) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 9003002017000365523092) (lf 6494019607249497178132) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 7379382255801213173892) (lf 3490077) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 9371783745845017919518) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 69823350956087) (lf 1071979317867429924) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 129754720993336) (lf 6510321741) (lf 6510321741))) (node (node (lf 44531361898505) (lf 3457359) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228210727) (lf 102266124582956) (lf 4228210727) (lf 4228210727)) (node (lf 13893181639) (lf 93467615510536) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041038983332) (lf 792724797909237798) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10268893331) (lf 6641539514444890226704) (lf 10268893331) (lf 10268893331)) (node (lf 64325524332597) (lf 138550948364346) (lf 64325524332597) (lf 64325524332597)) (node (lf 8707854109071898132620) (lf 6272631652368769122316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452495) (lf 1062977062656868412) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 11074117765) (lf 115457101795695841518534718) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192706764806) (lf 109961363914776) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 864792845495894168) (lf 14966439950) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777815) (lf 101166076067876) (lf 1777815) (lf 1777815))) (node (node (lf 11476787339) (lf 3309863) (lf 11476787339) (lf 11476787339)) (node (lf 128655344099466) (lf 139648580960286) (lf 128655344099466) (lf 128655344099466)) (node (lf 140200686117051) (lf 1004410480452206634) (lf 140200686117051) (lf 140200686117051)) (node (lf 794719) (lf 129755526299716) (lf 794719) (lf 794719))) (node (node (lf 114908697043081) (lf 3473761) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362477585) (lf 102266661453876) (lf 4362477585) (lf 4362477585)) (node (lf 128106595147913) (lf 8560027915313891016712) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 7231916403891613597738) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10330573028832560971784) (lf 6715425569931664982032) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101716973625493) (lf 138551887888456) (lf 101716973625493) (lf 101716973625493)) (node (lf 8781650092566125297806) (lf 9002776796880513089548) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2007157))) (node (node (node (lf 11208417415) (lf 17047486656) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663433) (lf 6715371534432717832222) (lf 26940786663433) (lf 26940786663433)) (node (lf 138001528610987) (lf 14966620196) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288921) (lf 130853024677926) (lf 6510288921) (lf 6510288921))) (node (node (lf 95117487743109) (lf 3522871) (lf 95117487743109) (lf 95117487743109)) (node (lf 59927477755949) (lf 8264979106917989695528) (lf 59927477755949) (lf 59927477755949)) (node (lf 35738222010417) (lf 1071979318806954034) (lf 35738222010417) (lf 35738222010417)) (node (lf 1013431976714764496) (lf 6494019616045590200356) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 12013707411) (lf 3178869) (lf 12013707411) (lf 12013707411)) (node (lf 63225610018867) (lf 8264979114614571089974) (lf 63225610018867) (lf 63225610018867)) (node (lf 12175328513094859710474) (lf 828737102253850632) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16040960235) (lf 8560118009296671146032) (lf 16040960235) (lf 16040960235))) (node (node (lf 483355) (lf 9298086833846011674640) (lf 483355) (lf 483355)) (node (lf 93696104730989123407855654) (lf 138552290541646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085573325) (lf 8707718963693170966540) (lf 123709085573325) (lf 123709085573325)) (lf 1135041812513980596))) (node (node (node (lf 92918464454791) (lf 3375377) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318121824421) (lf 6862999530218191224862) (lf 97318121824421) (lf 97318121824421)) (node (lf 8389107771) (lf 15839420524) (lf 8389107771) (lf 8389107771)) (node (lf 1827037) (lf 107763951239216) (lf 1827037) (lf 1827037))) (node (node (lf 87420906365067) (lf 3506497) (lf 87420906365067) (lf 87420906365067)) (node (lf 792728653582860428) (lf 9371954888128416448552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 117111747322053) (lf 1062972120760156228) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 8707691955289546227748) (lf 7852630117) (lf 7852630117))) (node (node (lf 117108257235077) (lf 3383707) (lf 117108257235077) (lf 117108257235077)) (node (lf 1089971177462849682) (lf 9372080996614564446262) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 114912724082829) (lf 666609714691473420) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639725) (lf 1098976173398392882) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10551960965571011592206) (lf 86871619387416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9076653869361651925158) (lf 14966390792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1745107) (lf 855761998687207438) (lf 1745107) (lf 1745107)) (lf 8389615675)))) (node (node (node (node (lf 4630585349) (lf 14020088509751603462204) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 98966247473176) (lf 95119098552453) (lf 95119098552453)) (node (lf 101717107974297) (lf 950356287794053132) (lf 101717107974297) (lf 101717107974297)) (node (lf 974937) (lf 801722101559345172) (lf 974937) (lf 974937))) (node (node (lf 7379454317793767399556) (lf 3440927) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8560118009301034123400) (lf 109961766567966) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 4228341815) (lf 1004399485067329574) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 13959299132) (lf 8389369941) (lf 8389369941))) (node (node (lf 44533509398537) (lf 3424597) (lf 44533509398537) (lf 44533509398537)) (node (lf 7449600043) (lf 109962706092076) (lf 7449600043) (lf 7449600043)) (node (lf 13893165191) (lf 9127297032) (lf 13893165191) (lf 13893165191)) (node (lf 6912794663) (lf 828753594928267302) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671546515) (lf 9297870661063897497616) (lf 10671546515) (lf 10671546515)) (node (lf 33538661720085) (lf 9298113881832055013440) (lf 33538661720085) (lf 33538661720085)) (node (lf 100949364644900102929465414) (lf 7674584201973245181964) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139654017663182) (lf 8560226103384309628990) (lf 139654017663182) (lf 139654017663182)))) (node (node (node (lf 13221798021) (lf 17114783983) (lf 13221798021) (lf 13221798021)) (node (lf 127005875298439) (lf 113259898847256) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638710399019) (lf 1004399483456716814) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827015) (lf 114360215797796) (lf 1827015) (lf 1827015))) (node (node (lf 7453250302387237781643) (lf 3211569) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 8264952085320225423400) (lf 26941055131661) (lf 26941055131661)) (node (lf 105015911309471) (lf 1099000916034355242) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 134154378182736) (lf 1843423) (lf 1843423))) (node (node (lf 936828446616682632) (lf 3162467) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737416572945) (lf 109963242962996) (lf 35737416572945) (lf 35737416572945)) (node (lf 128106595131529) (lf 6789149491433807593480) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 9002803834970951778346) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 101715094446217) (lf 100065222246416) (lf 101715094446217) (lf 101715094446217)) (node (lf 828761849185206420) (lf 113263388508236) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 44535523156041) (lf 8560081960708442816524) (lf 44535523156041) (lf 44535523156041)) (lf 68727329169461))) (node (node (node (lf 13745036271623) (lf 3252619) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727112241161) (lf 7600815249972386922526) (lf 57727112241161) (lf 57727112241161)) (node (lf 1126004372998078634) (lf 14161412144) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564368537) (lf 11408998442) (lf 14564368537) (lf 14564368537))) (node (node (lf 774698310208405636) (lf 3359035) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403915789) (lf 9371783751342576058408) (lf 59926403915789) (lf 59926403915789)) (node (lf 1441187619047669808) (lf 1004417078461595704) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892581) (lf 8560054952304818077732) (lf 1892581) (lf 1892581))) (node (node (lf 1220629) (lf 3309941) (lf 1220629) (lf 1220629)) (node (lf 11289920815357093109778) (lf 105565330604086) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 13893197963) (lf 855758700152324104) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 936845484885508144) (lf 16846282987) (lf 16846282987))) (node (node (lf 12550660251) (lf 1179664) (lf 12550660251) (lf 12550660251)) (node (lf 101717107957927) (lf 138552693194836) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573265) (lf 96766553096206) (lf 123709085573265) (lf 123709085573265)) (lf 1135041811574325428))) (node (node (node (lf 110512261111943) (lf 3358995) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318121824393) (lf 9297969747952281223198) (lf 97318121824393) (lf 97318121824393)) (node (lf 8389140541) (lf 16376291444) (lf 8389140541) (lf 8389140541)) (node (lf 1810587) (lf 130853695766576) (lf 1810587) (lf 1810587))) (node (node (lf 113810124972175) (lf 3195205) (lf 113810124972175) (lf 113810124972175)) (node (lf 1062944631225090188) (lf 138549740404776) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 125907571875973) (lf 1099008066416705644) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 936838887815741476) (lf 7852564517) (lf 7852564517))) (node (node (lf 954846693886673028) (lf 3506559) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33538930286643) (lf 109963645616186) (lf 33538930286643) (lf 33538930286643)) (node (lf 130306155323589) (lf 96766418878476) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 1062950674377441336) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86441664369572064459407374) (lf 6715371531134182948888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9076653868811560468630) (lf 1004399483054063624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 96766955749396) (lf 64327135043605) (lf 64327135043605)) (lf 17114833147))))))
set_option maxRecDepth 524288 in
private def p34323 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a3c26b8e74a25f17dc307512d927624e2895c15706e544a60eb846d03d9449e0f6912591222222891c1d5031242e40fc4fcd9f9a06ca04fc51b0c95027604e8009013d448619b84dca23f1af407781fca23b188436650d18be6434288bc3cb0942445a88dc36108b944663fb846f1035445e1be837508e644561aa8f74a2270d84230510b8d76442a888c9771261435635d90d4a21f1b1425c910d834a0822885c6cd126225dc86ac89b12ea435286bc6a721ad44260ee80f7040d436632985f321b1235e47d88d6a20f2d7c882c4db1272440e49d88f6a203065c0cd8014a1ff24c487ec97712e943ee1b083f8a1f304440f550f78d761f9424b8830a1eb1aec3f284af106143ce25f81a51f75435e24e90d6a1e3195c36650ef906243b64ba897711de136a875c1d90fee1af40c983550942111c470896d113a07e2874c5170a9d3f867f0881a92d725b44b550e78d7a123c0ec81f892df25bc48f8602a1cb24cc5af43a986aa0ea2490c921127625c440d491f92c6247a871c6a10be6193c30190e19fd62d7a86fc6bb0fea42f441890dd92d6436e4b68978a1b3180c0d9891d923a25b444450d78d761fd485e896b12da22744bc90d583f218ac41850d3923a25b444e50d18c06433e48f8963112607b27f0cfe112d543360ce81caa1971edc40d50c99276228a448c96d1121431e24a8fb7218b136c861c89b218325dc47750bf833a1fb41fc50bd8fea206a85dc1d51f6e42e60f690b7913642d64bb888ea16706647dd478b8d7e1e2a858c1dd041142be0158218a15b1abc27b8610a15702c480b50a98e621cbc32550a78ec61e6a82ec73120b90fa621883e92107192c3989082a14b1ba40ad8378a1471b94850c04d0489427e01a80e6a13b02c406f509b8e061d1284cc7050e89425e3ae80b105da0ad284ac72720ad424e396879a81d302ec34840e581ca002c07450918eba0ac2847c7030e4e0a043a2508d8e221f5a845c72705022542456c8ad11d7121c4a988eaa113055c1da9022a10f139c1a850858d52184a841c0590489420605b82b2a0ff15b427a507d875e41ee3d78376920b24bc482507981ce41de2bd858f0d2141d60ab9073806a05f2838c71d0e7141be39186eaa0db146c00a506b8bfe13ca834c6e50dd20924008837aa0cf003c00982490dce0dea832c1570305418e37f83a1042d1dbe3a7876ea0c31974325505f807a18340c1505d80b2091a3b0c03d0ec1416e3ab8782a0b3078c0f08014a0af014c124505582ae05f2829c6e90f35216e42d8006a0a30784230504f879e0d6a826c70f0f05412e3b28690929f25844a7504992b2259c4a250478b1a143a461c65d0c2515e62c485790d2122364b288c290d306d4434888c92971d3c38d876f0dba252c4b2893ea08b1c9c3a2495b80b2192a42fc94f10be256c3e0495d92a62572473c8e7090d21862b180e08f87240c430895d0f852546029824490cf219c4a848b392ca22ca821c03f0e2a08ba820c7210e89250636e8867128140fe02a85b10e56148a81ec78120771d643ad8690a0731bac00a823f0dd600543f79037834e0ff281ac01305520de2819c7130f5e08c40068376a0631ebc3eb502f84ee40b411690258dbe1b84812502d8012002c122902b8dca0aca814c75d0565239e45e88e6a04f00fc38a850a918b210c42b4885807e1c54286486582da219444248bd92ca22f245ac8b512ce2312002c25d079e1544002835ca04b091400782b28b3718dc1fe45958b3619ec2ca50238f5e0de2810c03f0e2a08b280fc94f11572584455501d8df6009c10d501b8ece02f415a5019816e405e3b182b28f171aa432d86d68f0f1e1c370878aa02b21dc809c977113540463908fc0a01f1c1c3a1410b8c5a227c4b1892682130424007810aa01b2abc4ef80f117a1402e3d783b30fb527664dd89d90f7e2792804c29f052e1c243a15007817a1a42802c7af0e0a1f52801c0b70eba0ada800c72d0eae1e8a3a5c6bf0cc2179c36b47498e961b7c3a44fff8d7e17dc32d864a9ffb09641268d368b731b042dc453d81620b9406f45318a7a14c43254ffb8ec61e72614cc291856192a7fcc76505653fde2328ff5901e20343754ff39f8a083c7f8c1dd0029154638e82368a971544319854a8ec31834388850e8ebf1d843af86909fdf19940e64fed8cca073a7f5c9330e7b25b448e473b8e7a1b6439d4fe98d4218040f58fe7923e258c4494fe58d3607ac3658fe391223f864b689329fbf1b0c32588390d213f76390879a9fb710ac0bc81cc8c4b18ac31288309fb31b0428b85590baa16d27ebc6bf0bb616e628b85b89fab145c35f85db0b693f4e402882a9fa310b45314fcf9a76353c12e8d528f431d8c15b479f8f421b943cf4fcd913625dc4434fcb90622466451893b12fd07460eb8471088d071e0e88637038d117e47f89671231117622f868f08b93f261168fc780160aca7e2c19f03b6083a7e1c795020d3f0638287429f7f1dd43bc86ea9f6f1af40ea8fb69f7b1ddc3bd86ea9f77077c1044fb98806122c1aa83d89f6f12547d94fb58392072c046843096bf1adc32786950d9928d651a8fb516be101c59d4a35946a289c2018a1e9f6b10442058b309f67064c0fc4fb18d2e173c2b746c98cae1b22059c0af01661a427d7c6e11f5b00ec1184fab82ae0dda7d4c03501c1) (ReplayFast.packedGroup 6 0x241e476894891bb23b4483486f925e21ba440c95311b91b764b286dc90b7259442d46dd927e1b7233ac92d0ce921fe494867490e724ac33a462d924e18b22abc90d0aad054643f815090bb22040a840ab90e602aa003c85d000d49460c981f98d7a07e2365c6b70d95493e22782b10dd20abc0098378a49b0ebc3d7815907c20dda89cc65d0d5e44e2925c199041120d635d88348c1f1ac430751558d7e4552909c665242542c636290b0a1671b14859500b8e26402a819c3b3206549263968ffa8f6b17e43da415d8bf6057236bc6bf0dad185e2fb86168c2317dc30846158bee18522dac6c10b6916de36085b68b671b042d945bb8d8216ea423c6c3108d0836362820c840f1b141034fbb8d8a3eea104c6c50411082e362820aa39b19848e651b1897e46c2881c7e7220540be171902e9f8b1b147e25247832e0722107c6c5041d491628c864aa487145c2ee854e8d93195c35b81b5229e1b22920c5590b2d21a6434893ca47f00b404a523d898a443291dc7050faa48e637387448c1f17dc3e6860ea46f1b0428b864aa2ef12b48bb5235873a0e947795233a30a2272918c1cb039e05c48c551098d8a44224b7c7bf12dd473635f86ab0bc21b5a4a7c6b7081a4732480c94f120148be35381d708ee07b2893c7bf224d48b60ea914a92df17cc3538483103605ac4b750f18d6e43c2915c0f701f6005244dc977113645ea893c6a709064342366c6b70d99242689381ae8a2b242428a5229883e05e48cd52278d7a06240fc52258d420594894522382be06ba910d0c109bd487e0af913aa43b23bc26e521b9006200437552198cfe1a3c4155217a29e06ba445c88b12c623cc26d5215a3fa136247dc93d2252226647d8898a427066404781c892eb25dc35d89751061473e20491ce918f258446350db8ffa1aec25187e5106123863f29209235e436c47052118d36483e3fe920d83ae12a4885d10b0c42482e30f8fcaa4131ff42519170a40f03246c5513f8d8a145c2ee913ea40b0cd41198e48a2db197c8b6490b922a242a8d7c7fd0d7646ba901c0d9002918062f98600a40303240f751ff88f2058c8ea84e0a1b3059486c51958d7a46528fec89111e1234e44f896311a646fa8d3c6a5234d43460b590d0a3f700ec0bf51f982d607b28f3c3c123ce0f0a8fbc391071607b2431c007125e218a8e5c4c1239547d634d81d522b31af48ac516d8fa245b28f9c1e3202d47c60c481b28c2717dc3588612a3df157434851ed86c20f027d9c6bd095e3eca8f5c70f045947a62f9815f0c05479e01d822ca3cb071c0e4819d086145ee35e917aa3c719940478147028a02b40738039006a15248f0c6470391477e448887890fb23ec43e491592ee24528eec8052225476e19f89b2836f00b406f41af836e18840d751d9895a46fa8ebc6730cd207b28eac1b323a7453447951398bee44e2856c5f72159474649e88f909c1473e199849309b147360c69150a3970d848dd460f89f6183a8e4c4c30d8642ca282c5050081230e2fb86b10fa2230a8bac7ed22ea45028e3c3330936137a8bec65322f945b62fb86b122d947060cc86c5040e073c0e580f72381471625691c49f9f3c741398fcea38b08cc19a8f18a387014c12051c182de462a8dfc23307b546f60b281eca18b1af486251bb883e42fa8dcc5f722d9430e247818909b6430c87351358d7a0cdc077913509b946de4b588f0a36b1a9c0b19165224a06ca8bac80b0982077c8ba91b09f971aec7e550ef8d7643ba8d9c17b02e600528d8c6c5034a077c10751af894e20c28d6c1d708e2058c0f651ab8c8e19141fc51a98d6220aa8d3c0c903d546962ac8690a34711e426d51778d6e1a643fa917687ef0d3427543f587ea19241fb51a1912e24ec4b8519f8d4205940c490d8a33b11cc40d4fcb9f9607e28cdc19d2333197c0e551978cfa19fc23050f38d8a43ca8cac1f92327430c26f5191a1821372886c67f0cee44328c7c4c121f546360478feca317020403a8014a3130f648c3c44711a323448c2c96d11c1233e4bb88ce924b25dc492862ca3071f9c3f586eaa1eb19cc87a46138cbe184a8c0c3871c6d23e647d88f8a2ff25f448bc955122d45f60b281b2a2971af4257914aa2f712ac7d951798852071a8bbc83121fe1b328bad01908c545ce236848b09b505361eb83db029a0d7a8b8c35503a145be36284c31f7545b60bc8612a2d702cc00a51698f3e31f28b3c7f521e945960b1848303d9458e03281b0a1ab1c2411550b583aa1fd423b84a903da42d486a5161a16a25d288ec6c52239457e36284b922be0124106515f8d8a12e488790b103b600528a5c7f522963eca8aec6410c92447625a8fbaa1e31a6c878493991de23dc4bb893b113624e488e81f8a2b705bc00a50858bee42128acd0f1031224f40fc88a591f622928abce8d1d4e0e6c71c51558d56179436b515392c6234a8a8c69b0cae43c40d9914f926a45364b1888aa297246487a50c5a18a07e28a4c7f508fe43b624b90ed21ed43068608974a28f06342509146a223444444d51478cae1adc0ec8fcd03f1451640488070dd5450e01a817d0026039a881c5f9100e1ed2451c8a3220613728a0c6c31016130c423513f81fe16d289ec5f70d5e184a89dc5f70c2544e627b860ea26f39fc72c831b1c9144d647b90c903f544ce3818782a263)) (q (ReplayFast.packedGroup 6 0x4e368018300a7174e2c9c7938d1e6a0b6c6d5538f85760b441678daca71b0b0c1628dbaa7174e2c7728d9905923b5a9c5d38b1b2e0b5476d538b857e0af46ce41a982a606a279fcf671b860b2479f538980764e1e3898230a70b4dfc9c1c4b1094e2a0a9c0d37f16b2129c5ba537f8956127c2568a96a6fb06247e69226a6f700f428746c980ca1b229bcc7e5144d4dde4bd90daa6eb064c0c689f6a6e7150429a864aa6e3199c9b7c7250e46192a9afc6950c053366520865717b532669af8c99071633629b6c70f05ea08c29b5c6c50d8613329b4c18d03654d7e753935f1d154d9e2728e9aa6cb13bc300536388c23fe422e536183122a229afc3871c8933661d08e3499333a141c78e389913326466c83a1191132661c5838719314d761769028a6b700d4180535986860c0246bc8d713010ea623983a8a6af18dc1045355831a23461aa84a30fca482446883d8a6a7075c353847703dd4d466b68d0f0236377a9a7c093084a06747f6532ba656151a9a6c40723694d2e0b18960a667058c99950dd8fea12a48ec90dd10614c862598361232d23960c99320912f225c47250e580c606ba0c2c89121c906060c2800d03014d262e780c912994d1e0b289608433218c4578218a2cb1c9c12450f9a3b225ac44e49238312075432981650d424594301891b1246404c44c90f903ed4d1644881eca687058c9a0c40712c14cfe01b80dea67b02dc00a528b89724a2a99dc7f512dd226e44d8930a3e70d8440593130fda11748f98846a09b1d748265339a45e4cde7f190f0a66b07548bd9013126243c2999c40703654cc605882b2a65f43d4498532d919e221a995c0330a1d4ca638987d4a23f12c488f53278d2a1b2a992d11116bd246648c8834a2ef1f948bb519d8f7e4672991c649041d4c86255911ea63f1d9c05e82b2a1f718dc31a84b321f54c7625281faa637077c8ee5319895a0f628fdc36123ba0f0c1e0815523f54c5e3879315806e08c23a0c73f0e821baa8cec7f723394c4e1b0931190161182987c0f103ed4c360ec84a5244d4ab60ec92aca617237445847978f2e1e5437553098e1a142a4a9c4ef02d6254a983c015260b077408082069f6707547d95303922a1682980c1d503f14bfe291864aa5fb1f6497dc7bf02d64be62418e2aa5ef13b42cc46298c5207da97ac0b301bd4bce07781faa5e3404c0fd52ef8e0a3f04976c6e70fad4bae96c92e99fc61b32973d12d0d994b963d687d6a5c7066c04c52e1815a037a96fc80b108d4b760ce81cea5b7145c2d95253926622444b59252a5b307540f652d78aaa21fa96ac649039545462899150a4b71a5432785cb09de496a969c0fd002949869308602a5a34a8441552cfa2221b2a966c08d038d4b2e04681cea5930dbc3da52c78c66191c0e652c58fca495a961c5590b754b0638a850ea00b0efc80283c8a57f19240e752bd8332073a314c6290b414aee7df882aa57312840ec9250a56f145c2f652b58eae1e12959c04d05314ac644881ea921b06240ea890ca55f131410452ad8952489a955c0390a154aa63d98faaa54f41fc15052a5815a038a8b2d1650c054a8e0d287ed098a0fe2950c68b0b314a7e0198096a53b1fb42628846921b03bc0fb4895921a225294dc049012d4a6604b9297802205f204fc051013d486e90d8690a3d31edc8f45295806600b42ca52938b2200e42865291806a037a947c7e906ca1ed2946c0b301c543d680990fd21ea3eca945c1df06c246c4407c46108ba203c8405289921e2512943c1df041d4a160178096a507004c0be52818e0a3f0493fc6e70fa948d60d09234a4fb1e4c41a521f8f6e487a93dc75f0b5e158293cc5170b6949de2ae8592a4eb00cc28452738e161e0a938c55b0d213f960d38fe4a4df12c48fa526d831207540fb526ba02624c436652698d361b340ea92679262404c0fb5265a16e07da931d0ff0d99498639e89330d99497e8bf859ea4bb168c8bf8832a4b7180439e89330d9549660cf8014a4af1fd44185255840e077c2635253a3ae206a91ac36302b948c6388850a8fbf15642d947d98fbe1b8c3ec51ff833e05728edc7070a15476635387f708ee206a8b2c91d036140de11c9036a2bf00fc38a8230a2a315542cf5123876209ec1fd511786c20fd286bd12f227605ec28550d1807a142a46cc85b11b142d62ba8690a15f057c89e507f805e00cc3084ffd834e3fce027864a9fd300ec30a4fe5834200527edc65f246125de20891fe92db10ec88b49678d4243424b2c1a522bd258e35390b492c31adc8a849598d7a448a49cc6b7127125563628ff292a717cc7f4494d8d6e3f924a4c7e523b124fe23f90d692771a9c8b2492f874648d219cc33923b524b638090ae8edf1bbc3b7492b8df241fa494c2571ff9249e32f8fda83f71af40fd46d18d6e1b422d0c6b90b41180e2f986028c0b17cc30246cf8d6e1b3a418c6bb106107fe35e81fe83ef1af40fb41fd8d7a07f2419c6bb106520be35d882e906f1aec41b45a58d7216922d1c6b90b45167e35c859e912f24ec44b400792c2001a488c96712b123fe4b388fe9153259c454490f92ce2532486c955122121ee4aa887a8c5b258c31648bb92c622ea466c963119921ce4b6887290bb25b442e40ab92da02aa476c96d121d21fe4bb887e82a325dc0a848df92ee237a2abc8ed0aad) (ReplayFast.packedGroup 6 0x513426453858d861b149c2545ba892315aa25c6c10d861d8ca2554598d821b0c3b187210f45515e20d83fca8ab02dc3d054538d861afc42a545183aa1a6c0f5544f8b922bb2a26c6850d065132623c109188d4c9e3279326a89b0d84232544b8e5a1e8a45cc9071171512610e8c1505d20bbc62e8c61061231f46308307060630dc62c94478e5a2542a22c0230429510e36086c528850c4636086c5060a0c4465e8c4d288702dca20c053021935a66b48ce1198a09946454f07872a0e647824d699ad233341348c869ad309841378c9287af0f5c13482671ad134d625384b114d90f5e78382731a690f561eb862b07a950fe3ae82e72101407e80f8770a87b2374438496182c6104c4b0543b8cc64552a1cc793106550de33181caa86b19545da53fb805a04a49fd4bb197622eb42e28bbe976317042e58bb0a86716cc2dd81310be1373e02581b91b9d486e359921a8a7f14fc38380330a1950c60aa80b500294fa632a93e88da31954368494b8dde252a4bfc05327dd18760d284b90419167e4be897f122e44b42cf861d0d9550be32f808102ee0722a16c69b08da44143664ee59b763b9416f8f62a8570ac415b80b10601413e3d4904ea8271d7438782eb0f093d2e174803701cd34ee2038b6e9a6f05944a74d2f9a5e3bd4769825b1a6d34be697824f04ce351a697cd5b04a23c8a695cd2f04ca09641388d2a9a5f34bc13582531a7534bea098d2e9e773cec7a58f0105763d8279dcf3b057a0b3c76f4f3b9dd20b0c79d54299a4a394c1288e409b9f00bc04d4d9f9b3e3bfc1628dce9b3f0b241618d9e9b673d246d982db1db93d361e48edb82ae0dea6d6cf4d1db636b41638d9c9db70b3476d4f4d9ba63c0c1628f4c9f1b3e3416482db1dc13e366da82c31b453d46005801302fd375e004801102fd372e12982591dc936be6e58daf1ea20b246eb4daf85960b846d74dcb9f1a3d141668dcaa84f0794348542590fa24f24b3c47112cd508e389822aa84335f41618d789db70b7c76d541f806e08a2a0ec8e30869506e0599290a8333f8c0f754178ec60ac2a0ac08700f60052a09c25f1d95504699b91aca81f127c1198e4ea81b0a1c114540b96962e2c1aa8b6ea813004c0c1540781664db406f5405a25e060aa01c70f0455415e01a818283e71cb482b41e983d219ac0f954018e461fc29ffc98b0b9e28ea407c1df101d4ff625e922aa7f702b407053f9816203829fbc03b0c2d4fd633f93570c294fce01d803f0c214fc6370879ca7df09243f5872d108d4cbe99786cca7db12140f753eb88ba11840f182b2a7d31a6436552b1913a032435292b0a7cf109c5a753e58cb61aa49ee87af1f564f7a407c80f04154f8e3d793e18e161f5a9edd12f27b644ea9efc7d70e2218429eed13b225e055c9edc03d02f93ece33e867f08c5246625789191f654f668548248a7af3f149eb820f12aa1a3428f85b4a7af191c0d185b50abe00529eac68d041d42b632e90aca7a70c1c18a8e6aa7870c3472b536d806a00e4308525f8f26144c2aa925f106d48ae9d1922aa553118c954845ca45748ac7f8d3a3041a082c0d18ff080ef020c03b8014a5f300dc9b648e391c64be421393c316954f463fb881aa79702b408353c391c6109c9e193ca8d93174436453cf8cae1b329e6c6e306e94f2e21388e3085a287a44dc89b16bd4f2625a81df08c14f1e0ef820aa78b18dc323854ca7871084598818d168e10049a35325a64a49429e0c189268d4ef628f80fd0b694e5e37487daa1d743ac9cb838d071238e2875ce011d0a0e7c71a447388e643aa9d1c1db033e08229cfc7bf21c5498634a9260a72b4c2c27851ff83b647fa98cc4b5041548260cf911c948306249a548e391c610b42108401273e48245208a2703122582520c8e3241210b49cf81f5272a109c2009375148225849d14a41885a48249cf9319085a238c0fa937524121a6c9cf84011482193c9de93bf909629429dec1d50fca12bc7d9889d113e224439e91530c0647dc1ec5209885a238c97c842108022dbc5228bdb09563f32471c8e3085a4e7c97c842108024824554936112c1482690492f9085a4e7c4718be1263306342008960a41310849ca92f9085a4e7c471840116de38142388b59223a061c4b048e3885a4e7c9ca84210802289c4fb93190912138c25e84b514a228c43f292090ffa11c41aa88e3230a386c8a9897907ae0c3c41b5319885a4be45228421144e4e542139318a7771dfc2cc53199482193c35084012746212c52887e50d9a24c446788df241228c488e81df100a061c230835326314e8e520939f27454ee64378946a76f24cc87853b5831a4d2a9d9c5ab0bd94ec60c68960a75f00b407053ad82d638aa9d4c80508c14e960f08376a6c306349b0539f82c605ac52052f9a72a10b42138421274a1394426884f25f22d1c5ef81630906381297cc7d902ca4e7c59893a725f22dca9cfc7d927524e7c3df8be8a7571ecc1bb539f82ca4e7c5aa53a982ca383292cc1a324b14e9e5b987bf16613f360b2865303aa3f329d2ca1f148205ac42793a38fb2293c3df92f8a1b31a840c690d8a7430754913539f895a381a9cec6e90f094e6e2b08690a7330d5425084731ee94e5e70283871bf14e56216842703013f360c98fcd24a124864908602a72704342ef8104a7231dac40e538f85ee))) (q (q (ReplayFast.packedGroup 6 0x33fc5b1485597561a0c32086c30d7e190c33b83ab07720ffc42a8b6297571a0400e945d17562fcc126946297e700743408c591757092c5d5824304821c9c0268bf319262fe61388bf897e7092c132826328d12eae1958d690496106c1f29113151a3244132826319e2519460246818d0221825cdca8d18d52a7636086c317561e4c5cd4329865230da546c6c30d8a303c54e8a8c8d031b04361868122d11d3e39682428d031a0463086c10d8a0d1c2718109186e0ca4635468198c230eca398c29003a092c1be86c10d0a1a0436183470f3e1d3c5f98c0719ca325c11282ef181602fc67e8273181a01341208095002a05bc91a4c0b803a092c39382270e89301ea398c3706fa00746148c3b0e9e0c8462e4bf386fa0074614874f0d821b0c3cf821117e6301c6058c2304d20c8465c4c0b803a1b04361879f180e092c3938245009a302c1338c23864232c2605c32117f9301e1258c0719c91d3e36086c30f3e0d1c12582b905c60b9c172874f19ca325c603c26904ce33f45f8d46518191d3e62b86c10d7e2fc46718c230e9e1bec011821b1162219c3b985630ad617b466f4bf184961b0435f826904ce2fc402682450e4e30bc67d80230e9e1bec10d88b110ce1dcc2b1856b0bda33e25f8c6c10d7e2fc460580230e9e1bec10d88b110ce1dcc2b1856b0bda301a5f9c24b188230e41348267189251945f94c3ba8e6007436086c328ea1e7ca3b8c3b189a32b418c8cbc987730ec193831b187930ee61d8321193551de171947728f230ec19484e7195151e61938c41049e30e2a3bccad19ca093c64b5475a8e6007461f8cc5193e0974666832706323344a2c8caea8e71b043628109068e3182a2bcc5904aa318a675c3ab08c1336e320864328ad300e6648c0319d6336aa38c6830c821b0c362928f0f6a0da42664c8198c2092c640947118921c9c121824508360134620826d17e551c6125826f04e231045f9841b11813206125805312a20904393841b18ea09bc6314b7d980a09c46784a8d981e1b0c3628a8d09622df25fdcbfb193e2ffc1288c8697f72fec126825717f12fee5fd8263190151be3a787709853204c6144ccb8496332c66e825504da09bca348ca8a2271a143419112a8db51b41398267192551b6604826917f151ae39386ea9ad335a4a37946d198a093c133946aa8df35a41258c87191609541368c8128ca2fe2a36c24b049a09841318ca328ca3002a35c24b1ad2327ca328bfea8d3090c1208727009a3022460c04d048114fe460853ea8cf11942664ceb84aa329a601c24b1992336c136826f180633aca32c04d0e4e091200ec01d0d821b0c3cf802718f9518e640830f192d009e36086c315fa1e4c576401d90c20074060821d0686109c17b945d004e510e61b8c61062a31f2013d443016e009c14b5453884e13aaa26c6c5289a1b0c3629452a8b75134a29ca6709562b4aa26c4b1095a295a52cc6c314b212c42528ade94b31b0c3628a67094e2962a24d449187a0ca465e5449863e0c74626520d864233d267fc6c30d8a113c2644cf78f521f0265fc109186d2156175882b10a932ee34d8655265d32de34186771056514a629c7f52215314611f83fa98971a9c3fb920c953b12942538a9c988f09fc0268c438e5a0912619c6c10d8a04bc0844c2d888a0f341ad4c0f8d861b1424d8499091a2a5a542c047046d218636186bf10ad14fe65e83071899085636086c51509007600e945d18f9009e36086c50092043200ec53f28b60ae41be8c0f004e30b4176801d01620df418783150626310c10a8bf3189600b437d874f0682085c08788b110ce21843b842158d821b14084944302522fea00ec2ed06fa009c15c86c10d8a0c3c18a831318860074084810f0681007600e82151162219c36086bf18961bec3a783410ee2043c61985630bd9310e36186c5099e311c6218c3b188a135c26583e51881311ea218c5898671b04362810f023e311a616c53f1182303a60dc71b0e6d230636086c506120c3c18a8c9b187a014c056810c804f0ae446088ab125a085410b801d004e1bb437a86ff0df6306c1768309196e314465f858d0c1a4dea60dcc5319f5303e29f832b28920bdc18783151836510c6074c298d861afc428453f8c7e190436186bf0c8618c429f8c61185a0b9461484e710ad30b6630853f0d821b146088c2b196a517467a832128c23112608c4e716c71b0c362944d09952a1609481088a7f51243428683091214fc231846106c2318436182e705ca304454284b109322b4c9ac8b62950b304436186c514ae2a2c9ac849b1509304636186c5095a12ac2498c2d14cd14fea24853f18220b9c17286c3186632ec67b8adf09324d645be4cf7896232ee61986c30d8a2a5c52c849b26b22a32619c4a70d8612943628a67091a30b69ac8a9c982314fc61080b10f4233441928c9f28860ca461f453f8d821b0c29f8caf063e1e7c668453fa8b60df4619853f1162219c608831f05721b0c35f8c2d19721dbc61ac81310a130b619283291936422c61e4c11863e30741798cba8a7f0ae44968215042e007401386f50dfe1beca318c5305e630b45f88c110a7e30d2629cc0b18a633fc67b853f8c1a14fa619c6c10d861e7c619546399f60bcc6174c338d821b146198cbd063a3134a30c12b0211517e20f81cea8bb1b04361879ea89b) (ReplayFast.packedGroup 6 0x1ec437486e70f3a1ecc4234ca98332447240fc65b103d329e1de93888c1f19743074ca386d2440a650c35308960a8c17e4c9f88460674a1b469582d61a5264dc8a303f522fe1b08223044222fa64bc5f720c1325634880b924f5324e3f6918e924f067404989268a67013c299852296bb2d741e44c91a24e19cc4b74c8f83be1b1440286b30d21322e0ef8206990f06640e78c83a212462a34ac6950c9e4baa63cd13109a2134c7384c758b7617a2490c7bf124131ae32d86a9225d30ae143822c925334ac61589291da6098c6a34c63a78a3fb262ccd9f1b65315e254883118a718ac0fc4c45842236b416e8f8c88ab11543484c41a8560be260ac7ed182930fe40286909867023c3328548985734ac6a98ee904a23c72611c69528324c9a60ac19d0c95304623881d703d929be0d283fc936308741a182a0932b0d5474248bf87ea08e411d90591fea1182454c21d0781157e07c855f0b69207e35486109033183428647a5801205f2340c8190cd2207a079c6c10d8a1a0453780f313291a0607a80ef13610d0625091f4860b43c487f90da842b0c1410a8329021e1b043628c1518c2044c65f4305842a1a0418283290f4a0df460a8c5718c2511445488bf0681303e0ea910a980307546294bf78d9e44440fd4b7d914a260493e4a6b8cd219cc8ac4215803a0c143408abb14d60ca436086c516fa08540569441052d2df6194801d16fa42aca214b7d8652310229fc53f195e33441908c3e96c70f243858b5d877e1ebc3ea4b1396262d7465982cf19052d7615e8c229627332464382c3195d29ae00e830514d6109c55d8681865230f2182c329060a315c3408c60860b29ac589841b06520c12589c3291ad12a366078a8d059e0b746674a8d990e0b5c64a4a8b97fe0c4253ac0390e1a411a535c01d0f4a2c6c1948c6118ce18fc15e82d718ba312463c4a5998ce0b5c63c463f98c2319c16a8c148653007436086850d061b0c194863f0912118c5468a750836336c52c879f2891296636086c5186604241a48a5914d6254484586df045a2df253ac6c30d8a4e14545937f094a2d72535c6c10d8a22b600488618016043231fc32918ba18fc194886118d62d8c4568c8f186d22b64568c150592319a456c01d0d821b1461b8c63186604245fb8349157609cc12d8c7521163162430cc6b0652138c5b1463f865218fc65a945d241918fe60883298f4a00741be868310c20ca4a1f875d28ba0ac49f582b30876444c1b4800f001602c431f8a6b192233a46228cf518560b6c1938ca90492090436f824b0f06511440988ac94d70ca44308a6b003a51743ae82b10d064fac1b482b3001618fc0588c008c7f1c3c31f828904590ca61948861003a319c6358c7914d632041708c15016200dc159853d0dc20d241164a6b803a1b0c3628b1314ea29ac8898d349627007436184b1094a12ac58c911316252a2e36186c526fe4e145454c7d894a29d2618c3b108c129ae36186c514ea12b4535432990c2007461890ab191e31ac1948c7c8c7f1d7431f8641205e1c3c39986ea98632184341868518621184649945d003a1d741b4863f0c820d2c645870f05121bac8178732992700743d28b1b10aa0ecc65b4c31803a1e9458d8a8d056230ac674875d05c233ca60cc2af0562002c604485590aa309c60c82dd1861323e36086c528c121862738860991700743d28c01163532066338c7905ba315a626c2b308c93126058935c9883318461b830718b930f66308c67059e315a61dc36702b930e61598462985f013404a468184c62fda182c30518c10c4634083109853137c860883498470aec6474c0f99da33241698c8e981b1c241164c0b806e47aa604c6e10459301e05882ae980b1c24601c0370459300660a8c5705b6319a5ffc72704852ff63d4835e97e72fcc6108c27059e30625f9cbf3190e0b546474bf984ca0b4455d4bf385a20b6c6644bf18e120a3c5d5c0310459215642a82df05b633b25cdc36109952df6a368c8b180209ac6704a9d8dca1e1242acc8f05c232523d2c4cf10c11a063408c0904c6324a340c26517f10c161258c57049a099462c830518e90d661ac8cc5193e0974666435986b2328c12c8ce086b309541378caa862710347e64311990e2ffc1358ccc860b1c9c0a4c04d048d007600e824b0d861b143408149060a0c4c121824106221c9c02687a516f90c4e5d5830507560524340801d0d861b143d286850d0611841898ca904b20c3c1818cf119ea516465a43138d861b14185937f270a329c650843d16b90c160a4868106560074125835919960c4c18583050622328c6568c9b04de5164655431186261d3c1884359803a1a0419581490d861b142658359003a515c34047a589ca132a0a4c681065600740a4841b0f4a0d66640824b062a0c1c1ac944b0e5a32c4122826d009a2ff21acc24b19ca0d641368bf08f4b007434081490836515a1acccfd04de33920a4c681003a0ccc5cd885507962eac11382250d020cac614801d05720df436186c518062fcc2648b6319fe10ec15482ab2896121c47488c7029208fc37587a528e20d6c3e48a9d19ad052612582450e4e00540a4835919a609bc66a4bf384961904321911307f22a341b28cdd04de09b46788c05214651aa5cdc85517561a1434183ab07ca11845cd485590aa190432183fd07f6)) (q (ReplayFast.packedGroup 6 0x5392aa3d3bd20b1551625881faaa870874a8f55418fda130496f83ff2492119a297c5130b7e14baa9fc0c103e146fe0c984ab237d54f6386870b225d234e0c984ab11a645eaa9dc03502fd54e63868782aa6f08741a28300aa671a9ca995535a15a0eec89c5533890a1daca8b91a1103954c63db8614aa5f4cdc9a9552d8dca1e0aa95c5030b25248634f8920aa53178c27b8592aa4f1f2c94751598d324562a92c41b28f544c634c9130aa4713748fe81ee9f9b07847e6552182760d42a8fc08d068a073c150829703364592a8ec08702ea071a8cac49503264652a8dc02f02fd54662f2878a8dbb1b744ab55178d4a03340f74c09806e02c41748c0905655456247942caa270c9c7265015a02a07ea432c07520c2050a3b8c14b10c91d463a88770aa231f4c280c5010c2d543e2ac85d90b2d1bd637a821a9f4b23e426e433986723e944d450cd883e4332a86c2a908c9219643288c8aa170d3c10e8350999f075423f8cceaa1310746495507818e07baa82c4cf10a5540e0298104aa034db407054ff89fa41fc9b693f30081228e45181f8a2a316fc8a84895866e262a2b7c555112a15ba87dc4f70cba41b403c854899bb036c0a3446f88de1fdc87d881a8fbf1aac2eb8cdd0fbd47be7f2905923dd53f619b89b8a9f7175c36b54f98bce1e2aa7bc6630dad53d62808c6aa9e702b40a354f18d321b32978d2f111dd4236308908d227553be24c84dca9db133c42c54eba34207baa74d03f0c95539e0ea8ccea9cb075424c81f89d7f159c75f54d5a9aa1a42922c7ef24894b4e17492d2a51b0ae494654e3a0fe0732a70c7ed09824b7aa6fc19d084a0732a6ec5550a2616fc07a85a0a9b7145c2ee8cfea9b3067404984251fdd535e21292cc9227137c47c8912a9ab202c803846329a71d9c2b054d1866e0492a67c3611151533636f879ca10b196c84245db8cc2145c2ed8548a997196c9b6948ea657176c28b86612656428a80ad015024953262ef93bca98f177c3c5492182ce2482a62c7030e851a762aa869c973711945cd8462a9871fac42354c18f9a44ea7d3c3371f4d52fe2ee85b8a97b051c2d5813ca97700dc97552ed8dbe4bb2a5ccf83073e3be2a5bc2490a3a1cb42dd54b5a152091aa30c6df28c152ce9b78742a9630a5c84a82a0a95f02b4a56c049020952ae1fe83f50fd20de2960c03f258152a637086e50e89529e1db94a5807608ba2a2c5450e91528e01d935ca94308741e44f4d9e9a0f02a4fc0ad0209527637086e31021526e0ab837880ff49f403f82a0a9334dbc84d5497a04e31aaa4ac7ab0fae1b7c3f854938482090c02b90a8a923476c9778c6aa91f196c8429231103d5236122805707f1142e29d907f0a15522e40284e508c1522605e82b6a90f146c64b539d8dc64e72a42c75d0569520e15082970e4e3f02a40c4e71d1d51fe27584b710a151f610e9358a8f713ac25d8850a3b714e48ed547982ae0eb41bb547782ae1182a3ac5a70d2151ce387822ea8e31d64423546d8eba1e02a34c70525da1d12a31c7030e8651863728780a8bf18d431b83f8a56718dc31a92b307f5516637086e90fad515e9bf93e0a897012404a5443a8863a5aa24c6e10dd21f52a22c71305de300a6aecf871dee09ac6ae54439c1606b4693544185e21e1a9f5d3eb05f1503614c918f05414fae370942aa5b34dfc96c539785e61e1a9c4c6310d214e163d791e0a7071c2c3868616a6ff1b8c3748780a6cb12ec275459f8aaa17043c9859f10694d763878230a5a702c407140f981f24b4a999c2a908c54c6e3b482fca627410c2a552eb8e2608ba5c7c4b1094a2e3a96cc70b0fa94b5628f85baa56f1b0428b8c96a56708e400a527da4fa0a822cdc6350b354abe4d8821d24fb4acc04b527b81de0cc409252798dbe0922923c0ff041548d62a692b70a95483653a854aa403145c2af51eb805a13ac1fe813504fe013404c51e18e261f5a8dbc5b70b76145c2f850078d86202c8038462a32726a40328ae4a31f013412451698dc24e5a8a7c5cb139544d61528448a26347c48a793cea21719cc0fd50ffa0fe072287dd1b709b9430e004800b0209428e33085db21d13e9e0778499232607f27d2c339067a2aea234c469218538b67d38e2d0bfe3e92845c2b50dc208c2830c0d101ae0052827c65f02e2491a823d09b0e062a727e6c3671f21370e317863d039135d66e185ff1ae93e460cb815c9f1318bc31e81ca9e9718d496a4f078336016a6d9cf5d1ece17fc70d4d9f9c4e3e242ff8f909ad318cc8f04d2b8a36016a67fc54f0a921c1c2874cfd809200b404c4cfb8cca07240e5809308611a762f9869d10e501ce0bc8cf080e301c4000807299f30674a2f4cf3833a023421281ce99e310ac9664ced87920efc3d7837a99d3066c03e81c899cb177493c4ce38fda1f9c1bb4ce18cc2176c36b4cdf841a082c31b867f0dad337631986d699b7177c36b86330c6e16d4346820699af1a749b24cd58d364cba669c6a5240133460c69332999f126489a49b1884e26c2666c7052081332e1c2904e833f067c1034cc5873a3c1a65fd383105a4dfa65ec4c12625217634d92d88beb17d442e41518bea054249fc1d5127d2066388881899731c8484d4cb781623d2a65ac031281932c605b82ae995b106c87d4cab834a4aba25fc4bf263524ae012892a8f63) (q (ReplayFast.packedGroup 6 0x23565b38b6f16d6170471f8e7904c6348a351caff15862bac5778af30d461704241856f10b907f60c984ab237e235486481fc9a8b1b1407d94931e0d2a2e0cd918d084610b42fb808f0cca3f445448aa30466351454594929a8b34ac09680fd0f162a9455485c11a8a3b441318f1a987f023c827834719ba199409e8c3f2c3a10a42169469223e02dc836961f06021d743c084fb28c2426c2a6561fa08608bc384854ca8d3023c33284fd285e05dc30a94692789587661f808f068e051c2f385bd027a413c2fb8fed038e5794321819b02ee50c400a80b910a203ac2758489107a1a443498aaf17c22fde0ea8bf6987f023c1a381470bba04f42fb86650c1e1ac4aab961d1fda071caf284eb0c86066c0ce810d109650c405c8c3f099958768b6904f0bee10b4117830105ee02dc00a819b00a62be4a4ccbfb293224a2b0dc08f0cca15242a6812d0e8a1c9c7835179811e45e2b0cc6972be7509409250cba1964212772d5f31dc950f6459888d150a1b6c1ae40718de614ac038943d09e1585e7f1922eac2b073c0e58049005e50c2b09c709045d58462fd85f70305583e4238850ac1b3d2c1fc50ff8cbe05dc87f560b81b2051ab04c3bd2949581e377871d0a5a1cdaa39d38f007651cc11782fd0dc2581605b82b6ac07046c68f56018092025c6ddc00b020d36766dd8d9cabff130c0ef880b0d865352afed3ef12fe068c10751b98cbe46e2a7fc65d29fd57ee4b9881a8f9712cc7c1836108ba0fd41df83c1047608e48d987d30f960ab43754f83896622fa7b9c76505693be677c8ef11eee0e4c7b94ef99df23c141c08f829df30dfc1c38ef898e331bc638869092eb1fd424e81d508fe228c26e862b12e9553e34f847f2b894466353889112d648bcaa79118abf3223c4b4922f23b2553e0af954ea7bf197c35793df227957de2d985b70a3e0412afac72d068e0d24781d017001e091277ac3b925d5033e05080ce9dc73b8c77a82591d993b967198e3704de39026ddcdbb1dca0b3c1688dd29dcb36ec6e082db1dc936ee16e82df05a636ea6cecf031b3a36641708ee49b3b0b5c6ce4f039dd6368c16a8f02abe757cc13282611d2957ce73d82691ce157c67228df90bfe38f2af7d0a925fd57b62678a34abd71f941ed55e98eca0ac2af3c16312b157960cc8fec8d2f1a5c2e786cea5af1ae434b92d6abc705540be525583324954aeb55878ba2561aaf0c48d2859577e3f68846abbb03fc66d867b0cfe16d43238206abb7108c8c6410b8ce619b408581feabb320d48bf85a498531e4c24d83371851575e0cc820c9e5b12b41198f2cabab0064377856d2ba714ac2784e2585d64d72708ce231c4a0e84708496783ae259aae8c4950326075445151c1a382076c64355cf8ca225ba86fc61f21bd57360b2937ca6534ca41e155cb839e13ac026827f0489572634d86cca91b0fd437387e92919571e0d383f8ab8b05944ac55c383b2123c0fd559b8d321b3aa0ed41d086511a62088468a6bf193c9af548983c2566a66bc65119ad33f60948cfc99d31994674419f83b6067a834c7672911419e1f5844f20ce41a415b54078bee501a92fc5bf24bd4d360c6934c92a719444a95539aa72164a3eec3b30f5e1f72ae0c9310c4b12c43124c5783b243f480987fd18ad56b639690a6a217064cad64625a026442c3124bd997b243d45b555bf816e540a885c0ef22153e967d2893c8da31744368497592ea23baaded01321fa20cc41a867318a556ee38987dca23f0bf4a3982f68c4b43f480984b10c4a447a6cec2d91b3956e63848facab571834ad555b7994e528c4154501a70e140411855b58fea2072ad9c5fb0bf20ddaad8c40909bd1b7636e87c0ab5f44b4a7855a9881a252296ac55925a929ae03195a88cd7195c0c484af0fca4cbc535866b1f9556b63f28fcaa263195c89855aba4e61662ad4c40d0369569e2589438ab4b404c98e47298e521fc2a68c0ef29a148062ee9200a5a700dc969526ba4d64c72ad1d55d0f92568a235c46b2b41568e37587cf2ab9568619784dca9b3408438a94d90a194ca699483beab3f1f84a43559d8b3216542ac85eeab370db47c84fef80fa3fbaaccc5590b6d565e3bf882aa34b01740e649158d824692314c915202619cc3378628ab2b140c30849d781ea275aac9c09d0e9224a2ac8c5870af616caac7c73709e2563647f8944ab17156c159531d83b24c72ac4c5590baa4b6aac3c065024d4c76077931caae755cc4bc52e98d364ba4a28551d885654728b5c63d033645aaac2c51d0c95560e9b78744ab03191c67f803d0a91167e34b859ea57f18d495f557f82ca180aa9bc77f01b654daabec4a523e955ee05980e6aaf3057c461557788ea545aabad13b0c2e19748135573a30a1122ab8c70d0a1d55be1638e5eaadb43bcab5d55509b555a6830813c903300f440c55678b7a1e2aab2c8f7225a1b42891c29f22460a5aab1c30f1d6155863638856a4631844918913aa5cf4b9c47b550f8d66036c3bf950eaabf00ec114555da51e4aea7e6c16f1f99550e2159542aab704f40a385dd0219556605c813caaaf19940bb94feaa831fb42fd815502ae48dcaa0555591e222448eb5553865e2c9aaa8c7d12109553e3db9084a5931f1c964554d89a21354739554b98f23a6aaa4c797108d33762f18cdca3531f448d454e58312) (ReplayFast.packedGroup 6 0x8b413b83491c964b8429e8de1063239728cec6e10e1e3a5c16582e11cba4cc46c1431d863a0c8c72e902f1c95440e9c186172276163432e92aa873b440c7028ea7073a3a32881d1031c060e5c7065103872a0e8c74c50c98ace14a4278506d88b241da832c2b90f091f0e2ff87c320d53f7e09c80e4888b3ddc74d843d088a397a1f4c3e707d13dde21e84431cc10a9e3a982a69bd7417412380570c9537766ee8e7f278637aa6eecddd062a0c9c7244ddd9bbe0c3c6ee4ef181be02bc1034e21801e002c04c4e1f9c3e37fc6fc824d1bf5387e70f8e3903ce35e270fce0f03ce35fc1268d7a9c1f39cc1268e4c874b383c1d28e1f07420e1c7104e0f9c1e3bc478283911ddd3bc61c483a31de1383e7078e130716385270fc3a51c3e0e3c71543a5874a0e7c1c68f769f1b003c00580949b5b36b47c682e10596365a0b6c14b02d915062a087489e571ea41ae4f07879e50f26b2c1a52bbe1a3c1074d45893a256267ac40b26d133a60cc81cf190e322609881db040d318e25c81a52496108c0ed9615295618d44a883f90dce0de261fc48d08da13722b7c6a5210a31ac0af84ed0ade07a25ecc5df2bb92a960cd80fb040d2a2e04786650d5e13dc85685e32aae15240b8906d01a649da4b6c1cb25c6071a468c1c70a161e2a311c5190a9914fe38892aa8a6b0ed47d545118022004c08340fd801614d2013c53f0a2203f42148027068e1394468845d05520aac3da862301ae4164a45846110c3202c42847b5801200440c18ce88a7f03f421684230852009c047834719ba19943da886119d207240cb83770dc61b9c374853f2086143c17b800b0c4521860478347004e03f4214842d0f6a051c2ee813d0a2232a42118cdd0cca055c7d586e30dce1d149bd854d0a3621840c148d1811e179c3a58147232e1ed606b906512d9144607e851108522d3a288c0fd187e0d1c0478cdd004e144406b88d10f6925b6047866519d207240cb906091a3199404784290846318c216840109ca48ac4b688d110961f648818aa917ca2f645b748d195522dbc5c588d117cd25b6047866518c61afc42785e70fb233fc323851b15162fa43df848315491ed6332808f0852108c631842d15e6213c2f3874b0fb233fc33e867f09ca191492587b515862b6c5318acf12da2bfa631c373225605640e44c3f811e0d1c0a385e70a222f825ecc96d17152bbe4018300954b33bc6b28f6704e2095c7cc8f2b26de091a46ac15503c9200ea30909a81fb0d1c0478fed032e066c4019061027a0674af281c7004e3374aad800b016a02dc0c184eb05ee0bf41d882272ae203f4a30884b1046519a401c08f038e3fb40ce8197004e1994aa188d52a3d1446013808f0cca14444718cf31fda071c0cb880301ae550c0c148038a22023c1a380271005235610f81829007238c7f6819b032e57940e3866519e6550caad800b0305144604783470a22061c0cc81970336418434d8aaf028e16f409e80eb0c511a8e3df93ac8c53075493386ce8a23023c1a386650392144406b803b0c520c0233bd211160118a6047866503921444004803b068e035c00582f70eba188e047955b19520ada29ac0b7223d14460478027231a19940e4842910061b8429a81830c460d1c66e94db0026158436f84230022091c0aa85fb02be1b1c28886c315f224a4821884b0a961ad42de869110162bbc46a462382aa0d1c90482070cee51cc096920c8a23200c36f918d084610a404786650392009c0c18011048e14d41a38cdd02be14440758145027a16f40608311155d144634d808f0cca536c0e4815f231a108c28886a303aa03040a385bd0d9e24c48098bd90c5207dc311819325ae2d9a33bc15500260d1c904820728e60adc096931305f11446214866515462a947e88aa70aaa170449493272c3e24c428893028a6b4634214808f0cca072440186e30dc20d1c66e802729b6057c36387030e0a060c00985610cee30fc29a8145028e03ac06084e527462abc351d2e90c421a8a46ac8d517b930fe33281c902aa17ec211864b2802212c2fd86c70d6a3f7a33bc6c310a21a0c33b882a90074634214808f0cca0724013834719ba4dec11788030dce14643ed854d0e4e10a421186e71f56060c2fd936f0d8a2fec5618af11fa2322434a48d1832623425c3c7bf12cd2bbe060955a90074634214808f0cca0724013818308460044123822f10052a2e5b68bdf168e2a9c9cc8b8691ab1a6c327932725d224cc5498a7d156a25ac8ce4803811e0d1c3a2876192522be2307c1d5264914fe0478745278903f6047874518c5009e047904f0bee0d1c66e8665187e035c068906120da33a40cd8179231a10b4211961f01fa183c358961b0ec2200c176802700a614fa013c19b231a108c2168ce902f2023c82785f70cca34aca4c812d0a9e426c65c86e726de0ddc3428027289a522c9b58cf490070be44158fd310060ada29fd4930e9e14fa351c1d524ca514207ec665011e413c61f906119d205e406b80d120da066c8c6842d2c3e0d1c66e80fc86231a6ca2881fd912224cc36740fd83364634211842d19d205e40af80c10bee023c3328d45151603f43a780532926090ca5f86770d7e1c9c976912f062213b435140fd833646342008ce902f2057c060808f0cca34ac075812d01fa15243c584ed0d4623545fd959f03f9))))) (q (q (q (ReplayFast.packedGroup 6 0x255a40cc03f05721c54118816d0a1a409c35791b91bfa06b451c852d1cca1604b35416d86fa00fc38a850d0bfa20641d98dfd1cb6006c0d6814b02da3c1c441568bad0655bc71896890512399c13b8e470e3a5a0468b8047050a397412582b9003e14ac72f968b06fa1ce47368ca7076633de6fe8e5b035a052c488c06f1e0e21aa39cc37d0a561bbc40b86f10e7237f44a283b1122233dc72d568b8ed255bc71896812d065a2414282891cce397c68b852b1cba216c7368397167d5a26ab78e310ed20ae4b448e67180a59aab44d6811a2e55bc71882b92042398c2959689007608a41db8e5d04e62b9ab44d6811a2e55bc71882b92042398c295801f2d061da46fe96852cd55a1e35793f6ad0b408473186f9006e51141148e6d06fa17fc835890312ba397c40b87c4ad035a04b41ce5905ae397ab40d56f1c620ae40188769050e59ac5fec13517f959fe02581bd012959de04b9671801e037a5fece2101bd23760a58bfc90b70ae4a118ca70e264e1c98a824b002e00fc018967f2cc259dcaa68277050a23747348e0b2ce23b04a218e5501461c74023806f10d622cc42d8a8502960f2c8198e8891bb0b346fe8e631cce3974723852b2baa06b402388dd10e201bab3fc24b057235c4b2f8d8f1b123404aa68277050a1be46c68d7b1b0614ac38e8047035a01bc43889070e6d59aeb358d851afa0b2c6c7567d9c62390c1658e38acf717fc75b5679acf255be16e956eacf339a41618ea2acef349c1668d16985700c4615567580664c22b39d6731c620b6c72f567385920b1471c48b991721ce2b36c0c72cd959c6760852b1d6d59be73382c91d4159aeb358e6905923a8ab35c2e1059a397ab32d6632cd65992b36c0cd13a159aeb3382d52cd30afc72f56679b0a0af46be5665acc639646bf82c91ce55636ac6873aacc70ae40725661acc20b641668e58acc339a415f8e7cacbf35fc6c782c11af94c1ea8e80148bd70664a8e842b2c5e073c0e585eb00f605bc98355bda34248baa0cc49d2b791b3e34d81d708ea031ca0c86ce89e71c04279930ba61624b29fbc03f27ed5976655868f2539596e3508165091e11b44ac5565a4b2192a92ec4230fda0ff22e3c349011a04f22d1c5130b8e168a661c79324b9169633785a484eb08cc13a4cc1aaca137a64eccc319820f3c64e528f83aa228c26e862b11de23c487e889123ae20c2400c801251d4e463538485272159660b28600acaf129c89a418b808a062c0d84fcb8312075424e8fcaa6f745bc261880b0c924dec1055655868e13aab29c1df0d2155fe350957ea3a7474c0d7565188fe1382b27c7c7100a3eac230564d801e0382486d0131219244e350816503d515c64898570ac971ac43485649899e215ab23c1d5093a11fc0f7888f202643f4980862b24ad5916331842902f249940e35643810e0732b1fc45d08c6078483d55f386661362644c199221232248c55543abe61b3aa94c2a51cbd4fb606393eca5e70874aa150fb89324bca545d63f0d1a19fc2f190ad2a522a2c0aa95e301a643ec8d9564188f21a52b1fc68d0cfe178c27c80d90b254b46359877f25a158f62d5879eac772124851879ea0631c4c22e83b320614c8e0cc9322ab071c24ac156098e265822b1cc3b1225558de3258537039d574e37995d2ac6b077c40584c308c5530e121874f298558ce35784f70b2158c6ad98690ac5f10acb16c0931fd911ae246846aa42f485c36651ed9f0647b2b15c3610966445c22e83c12c5340bc2755627a0361d7407482b4a20b44148785625822206c28cac1d523292c6e05780e095c3072414881ca93930cdc4ef433986722c6c570833b13915886b108a7cac4702e40835621956a1efc553561d9afe044468c5549a28a5522035c8dd10e201aa60ac6c318293fce0cd8ff2ac371efc57f4ed7859a3b5aa96c6df2a595796a249272973b2e9c5ce87bf167557765f48b4f0f7e2f72aebc48d152545ae0cb916aa8eb080ca3a55af893a07543fa847f21de18ac862559f8cc633ca298c5310e91556e07f861caaaf065c1bd54b9896a12e41bd4f7184ce096c7674e11889e4242497ce11125e52e2776c3a11dd93bbe1c58ef8871f0e3c1c2839b1ddd0e3e779838f1ee1553614490d4aa97055c7d584b306f1550e1a189b1053201349f7407d80fa0224a7dc0152667416499954db88f2100c86351f98d4247e2a4cc5b10211522e359877f1fa51bc600d86f10a5617fc2799481ab1a1ce21f4c3e92925322e0cc8c8aa8d306741fc54678d5653eaa26c02f030525c6ad78970a46712949869233226950f60188094a78718d4b0a533982c64ce289ac1d708ea44d2973c7f708ee075c22351a38806468a313d2e709b9169631385a4a75b47640af83530f6e0f1235ec1d508fe228a085c6bd0a2603d4085925ea5c711fc3fa92e2a4e349c437553998bae56629bdcc95108d4c8e33193232bad46fea8491bea6d31f9424b956ca64f1ff49715323ac2a0822989c2a305f54c0e0cd807d1fd94b8e20590eca5af4c8c4235277893a56f490e5267a0fe48c2932c6a920fe523a906c0d501ba00528dfd5df0fda511c1ff519daa9631e4aa68e8c863b3a3418e8e71057a0b5c16a919c863b0c7471b82dd05860b6c8cece971cba31246c1431da33a360c16482e11cba3a5ca1f8de1063a52028cec037233a) (ReplayFast.packedGroup 6 0x3a1a0b6c47106aa12840ec8193080e579c142866902d9031635080c502d207aa965c423033a197c96552538d36494a802c21d200956ae35795aaad77207c1dd8c6aad7344bc1de8610ad6f0ec41d98616ad6b05f430b56b39b3a2aea930c16524c15ac63c9849b10695abe02e8122a6530d8420d9328ad5b10b496556ab83aa07eab54c0031cf946960af91a4aa8b03d4aa256a7926622449a384d123795a962059346ad47059467a56a19cd2395418c83031bd204ac73e51058816124c882531983be4c628dec69b23795a7e0af87b72b795a7625e924a9e7308cc1968f0e9dbb3d2479c82cf1db95a6e0cc918cad33122ca9155bdab7a4762b4bc93d11f2574a99bd33724493dde40f8ca718d535962628d649b5b3a6c7bb8e86988b31146d64eed9df25a54776838ead2b3be41cb838ea59f4b3c9805693912244a2b3ec65f0c2156a632f95a8acf359e4b3e4c0189623002b48c8250f014ac60ea92b126011a0e34386830c95561e06c8085028d541e23a9506a84b5094ac3568f8d6244bab46d03b2265494e24190f102c6494a3eec7130fb95a2e1458ef4ad1316040704dbbacde3632485c3b71f520bda2d0c1131a01110e68b8d1b0886347a2aac183001236ea297c51309de1554297890b0b4146660bc9198a79b4f3411756859c0a06b468f5165852e45941505453849240229a1c34928a545460c693428b3f1f94256859e92fb25f448b9150ad07102c50a56819ffa41fc04a44ff89fe1baab15c24f1ead20063e488008dbb55fcb2c86fd0db946463fe846d2321581e0058230abdf1874a23965caba70cdc61f55cd8fd20dbc1fc55a5ab4a223a669ccd30d2d571606486971fc607a2ad4c1790c293e161c98e3e87af0f5c7c2558188464b72ab7c361222e0fe4a66c7ef2b9547ce25b91f2a90303bc93454458d9a1884873521d98ae48729c3c34f1ce54bc68e48852a3c753e48e686630bce478c04784e9039e56040e35299992a4b7a8c8d1911065497e24e8910a3e3106cb1551db8fea46d63f284ad24bd059e208816723e1458e32c9162a313126448845098a1249d40e351878eae533495a5181a7e64e1a88ac95b2bdd432620590d8a16f075442e90b703f1334e7f18cd28a6b1ebc29a4e539ca609a47175087831a56a27dcc8cf1f7141c668e88c11c9541ae74191811d19412637387ef06f20fe27efc02f25313cd6205818d1e0f48946f9d12522f933de00f95d2985b12ec1fe4bfd9e46099478a4a858c421b2a535c4a510e1257e2558870928f3c5c6f983191e69142601e85089223075432995cc920f195c66848b98cae220e0c68a6a90e31a9c24195e690b7461c1ea47c5a38609040048ff08f87018c484473ba5e2136239cd42327ee08a239ac6a12b891b6e24591148acf07540c491b4850b07549be416d8c3e4622037c6a52bcd006eafb810880071da4ab780032cf900162c091da80070a14002800305820b2c3b482b92cd63a747398e8d0e2a4084615931504960a2413b8d1f1d42393438e804702da3a7c29696071286251c459886f046e0f3c74283b11c0a06b400d806e82db04e40b64285800a000c16082cb2ade1da415c967d1d3a39cc142902082db1604072406b808a007c37c85292192045c03540e38cbe44ba014c25f1c95001637c800305820b2cab78769057259f4b358e73006e00141258287051209dc68f8ea11c9a007c295871d0632378c056812b01c6158ca4095d2800b1da4ab7967d2cd600dc00182cb058239cc15c8229180a511475080051c0a3a9c1be82b902da00a437c88710f86241436d89470e69001616582c11ce6511475382b9006e08b436f8c051d4208a41be83b707623a34742800502db14942958bfd1a3d00163d482cb058239cc0028d1f026a05b439d825d214239320b6c7a91286223461690871d35001637c801f04e65634278876b0f82412439d4003aade1da415c8e3102da14943e28e6300063974b358e5f006e0b5c72c8285110608a41db8dfc80071da4ab78e3102da14943e28e630df21ce442d8e6d057259ac72f8037180a0b5c1cb8817045a08a47338e590dbe220c6fe83b11cb61ea43e0895712be22cc4468905000a391c2b384f10006007c7958d17079605222b3c7690f8a398c15c966b1cbe0b5c72c85630ace3f7c732488380525a1242dc2b90e2608b401b966a8e731f14731816d0a4a55bc71887690572092c72f82d71cb20a1c13b8d171c8e007c023873910b6329c1d9837d19ed1ce6ab78e311cbe0b5c72c82891cce09dc723871d0f8a398c1438d17049639b41cb8739169d21c6014906a8f8b55bc71882b90e2a1f1468b8c2b2d051f164388e5d2ade38c401f82b90e2a08c41be9021049605b429287c51cda329c1d98dfd1cbe396c00d81ad05ae052c72c82771c8e011c4884871aade38c415c9021050a5a0a3e2d56f1c620ae481087c51c8e09dcb4147c58dee55bc71882b92042092c0b68525008e1f146fe801b035a01bc43889071cbe0b5c72c828920e2399a40cc14b1e0d1f1637b956f1c620ae4810824b007e1c54118816d0a4a0ec472f8e5b05ae0f3c72c82891cce1c7445c855082db55bc718876905725a0468b96832d12092c1448277050a399c7238e5d0dde1c74b458e630e2a00fc28682310bfa0df40b68e6d10320ec472f8e5b102e0f3c3e28a851166)) (q (ReplayFast.packedGroup 6 0x136455a47078e0e1c1489744d9973a1dc440387ff101619f45cf883d1bee1fb40ce842307f20d4ca4d84d9172e1ffc59795c91262237c3f98b609bef1ffc4058df7111e224480989332b9218849808b9709422dca6fbc7ff101619f44038df708e22e5a6fbc1d510ba47e40af84d917bd37d64268be49abf101c5b94b9f83861ffc5d34b9d83861ffc5d38b9d109a1ffc3b88be50ffe202c34d93b7112246b45cb4b9d8ffe293a5b0c4a503a12cbe3278bde952b13645cf816b15292b765bd837516c20d542508f74952b1f645ce8e2a92b71a6ca084897a84a1b42422c00d013109f60ce95da8387070c13e87718ffe2d4a13ec771038611fc405827d091a124c59747718d1e32ac422847f04f900860a580210ee23caa422c80b038612642468a7687cb0f947ad447ba152256a218d22f112e4b9a0e1c1c3086211ec13e44318932202c34784311956575a39dc7ff10b11b6e2078411140d136632f908c89ab410c8974431891a10c2234c3d31c9910c6249880b16b10fa635387f30cfa22444b581ed243e206a13ec83d1d35070e41e880b0ffe2e5c40587ff100e11e40e183750db62dca0e1c3e9038610943ff827d156a11a452743e9907a202c3ff827d09aa11e474683e90386201c404883b0861135624c848d152910c67ad8f8f1e8a3c9413b8efb07320e04713949b1ee90fa6404880b09aa20ec41e83e59f1e0c2418a8df6838709f43ff847903860fa41f28a6487d307541f4848f1012202c21884d91ef221147c08309062a3d04b028df489b31ffc920443187d21ffc920848f0fe63de439d84d9108a23bc7c088df064211221f4c7ff10162b741f2c40f1d19070e40587ff172e133c21883e903aa070c195840108f21fcc247873b09b223bc46f84491d3621141f2831906423ca21f4c27d0ffe2ad21c8d69311e1070e13e87ff08f21a1c36181c307d20e44532848d107a357a1c8c3e903ae1ffc2478aff0802357c42283330e760e4478b43e988021ffc4058add152a126419981d51abe1cec78b884507230c9c7b2406f893201ba0e1c4cf07d24a4c32f81c308621f641ef8e851c0a0e447535293899e10e2920c40f15fd2d6ea9c8786885f10941f4427d90161ffc23c84cf0d1e32ac9208b5b080609f4104819908663a3213ec68f1956133c404880b108a3a347529293040e378c0cc8315064e10bc739827d1c994a4eb028e5f06360c247268e7304fa470a920c80b100e1a3c65583750ffe11e4742835516e53e2e46f88ee9e8b0c9c18d8df79bee58147a24d5f9e4a3d6c126825904ae3bec7c58d5f00624e2280fc5d70ab24a4c920501d83ae548a629cc5324ad34d61cb839521c531f637d901f20392c6669a8c7d163155fe20f81ccaae30f244128b62aabb473442855418bf217dc3ea551f84de2be2a6cc29904c22aeaa69c7570e1620943c154cb84f24282a57c63d0c5e073a9c4c28d2c254dae23a8b2a9dc300ccab842fb827604dc17d45498e0e1522591c7bf164536d63ab879c826704cc1a84da39bae0912022c045022a01b26cbc2691585174e317938888bf13c422f85d285830b0416882d9057e3b82160c2c11b460aec6da42c185820b4c6cb5311a04e582489752cf88f24a3a964c2270781444620a8ac28f371b7c370879a975b17445d65015a2224c7277cc47f03aa326a70ac1d5202916b636086390b5a1a42662c52b167d24be4978e15198a384c1cd8e2a9ddb3bb41c78ef8a55f004400981049ddf19141fd4eed9dde3bb270ac92f198a0e4c1cb8e1488ab115c22a401980320474036506f8fd241ba944c15702fd36f619b89da9aeb35d46de49d783be4c423b7c0ef13ad1bbe377871b0ede4a2439b4071803e01c207ec0ad01f918a634d8628925b00ac49652618c9e4982932c5e32b0d13ce01584f2a4bb067492e517f8ca65962380c65b24c913d638084f4a09b0bac82648dd87222372891c757226543e609494aea00f194cabf4ed3901a3b4a66dc0ff19b53f3e018968a98170bd460540bd817a534a7b5c9510dca42027abc6b32b453cc6359955c9e470d0c9574f1d883a448a78ac1532a813c26679951e80ff002403f48bf883a22fa774c03f29b1140635785009dc7078c8034ed38fd24b22417c6a9299513d601584f48b4720bc8bf85a29da343e495c495ba6d6092402b895a9d9b1a6c9674d5b8b9e58626a9c1d527d9353e0cc942f2455351e01692e0925b1c049ca892c89fb00ec1db8228808304ac097804089f313f427c86b49a7f1abcaca4bfd97fa34fc77382591e1134fe129824d1ed52ff67988f1b04ca3b4212ac25517fa3f3c137826d1a8d2ff612a8d3f1e2a09c4791425584aa2ff412b82591ab52ff612a8d4f04be3d5a12ac25504ba096c6a9426184c258ac771825504ba3ba2130cecd17fa09841348f1c9d9b3b34765826f1da558ae12682532c555b6e36286910c7a08229ffc5c113a9290e9ff8a429fe3002c05b8ff0adb308ac11486e100160ad2b69ccb12da55b5e08d8e78adab185435a40898cca02240e456d384165b460ee82aead9f165c2f784f90b315b360d294aaad975b2c72b83091c8d5b2e18783031cd55b267268e73061e3a9291cc6e324712fde34d8bf6ad8f45bc3249140ad8b12d4b61c0ff278d5b0619e847d09b95afe07d821d22c95af60c1801503363f6aaf3d3a306e6) (q (ReplayFast.packedGroup 6 0xe6c58653efa9864fbc125804d125a14ac6905595896e202ca708eb106360c84727897f1bc9561e25b884b10161c3c82687831cc21d5ca708eb106360c247278e7504ee530a97ac84b096e561c7579595209a565425b95871d5e0ae46348e6125ea361c1648e9aa5eb12dc40586c3006e302c97c93431f664bd2acac4b71c76565473082c31d35565625b8e3b2b0e3abc6248d8705b63a6aac3c4b72b0e38ec16e8e9aab0f12dc00182b91d360b846c3803701620acc3709315045a4d0c99f556f849a096471d8ead0e121d12a9cd40f16e5505639390a12829497625d925c9ca754e47298e4aaa7354e474a824f1c8154e6129825d1c6d50a6a14825304be344aa75ce8d1a3e09cc750507180c6103483854c18396065c67654a580ca296aa4dcd91064a35eaa4bc1e71c0d5096656819d2add50560ce8fed0e914ce699c83f4a823445ca70836126731cb499c53b783a632f2995c7ed034a0ff4992d65d288e0832844c179038d41ae40387ab108d3a2e85490a09d070c6c7304e358f3641043cf879b265538061bf8e01276e0e74006907a9c030dfcaa585350dc652948ab439586fe0e548ab908907310e56992837f9c020dfc742839507260e5c71a96091d150dfe1c0838506fe0e0c7538e392c123812700ce8d1d0641ac1c4838b1c06582474c43959d063a141ca8e00a76f0e749758398a0a71b9c82953ab88ba4eac2314399a76e3a3471c83991c094ede9db8e37073e380a9dbc393072a37e28abd157276e0e841cb8e36a76f3a641c98e44a6af1accacb534186862be2581ca6509622c0a57bca6109622bda82fc68d03c2417c2cc5339848609143f695c6a64b4c741ce9023001a343a98ec03b293636b6371822e97b73a6c747837f1d0d11166d6844517b610fc72d53139d363a3c94bc3931c754a4e9d181a5041a5b348248950a50712c45804adf95be129c24f8ad295bf2b242568adea327464c502524786020bdc385875d2d2149061be842927ce02726edcde303ce376a8b8c081038d3fbe0cd8fee9e7b1dfc359959c83b30764531460382d6180a775c48b22e23e2c8d141d995b60764579456ba30a4b9a0eccacf0d3212840ec819308ee42dc95c932502be22748098af1112225ac49881ef08ee1a643fb91d90d9a566c40e87b70c9a15ac89e8aea8aab14442aa40b58d12235405980b50279370600493e7069208848b24a858d1a19fc06c85d901fe164c019813e920310b4a0a81c683ef21dc43d9013126e2a140fb47739016119a162c2c11dd63cf41628dc08df31be466c89010ee52db623c846d166d23ee5b78b6d0d3623ec5af521f867e277a893c18125120f0285cc2b3263e0ac40f186909eeb5984b2f4ae39eea2b8a81ad68316213f9e059909e9f030ac477182b29eeb10542048a269ecb1ac4a604f5b8856590a7a2c1d9091e24e426d440f881e57ca7a0cc6b21a242126fac47902d647e47f38cd693af130c4eb4d0f87664baa66cc6f9004a13c208cc0b7020d045e08b8d231bce045473c4117822e046408f8d0e822f346408b8dde95c7281c571840b159d2d1e38782f1185615fc178888520420a242a74a9d8dbe2a7256ec6b30b2d29ae357891492431c24144874490b714a449641fd8d3607f40f44567897a491a26cc7d322750fa6557856714910f9666c864f0ca629121c7c3e91bea0f9449084d915ba216c1f48df5071e24840e18add13ee12ec404880b10763d021f4c3e515ba136499c84d915ba070c1f28a6b1bea213455443e5838621344908add09b20f945a58a1f08ee075c8788933112246f45a343e5838621345a583e5038612f426c8add08ee075c3478f4526ae0fa27a2c921143d0f9641e838f09b22b7423b8809101620ec53e84a507c93d0625289eb9cea3ac418483151cc258146f2438f907a27ac1c782e709b22b7423b883b1d363a9418f8e5e871f2d3c4f5838f0386248426c8add08ee201c40487ff101613a47a091e105fe0adc81a8b6121d53d06753839d1d1a526c1c28e84871f070c4f584d915ba11dc403880b01820bbc2748f410f6e0e3ca4d892e9e83136456e8f2b88ee075c35394eb23b129c6497949b1dd927ae6fa89210386136456e8a7113d53ca6a018e3894e3202c40482b109b22b7423b952893d711dc4f58e2b14d24ce44268a7093d727ac715c4a51d3537de32d93da9beb070c26c8add08ee201c404880b0d1e12f49d1820b06f237d22a4c5490e9137d6b028bdb888a3a125d1d2e100124f2a42dc9f708e6289a202c0c126250d56202835510b52e7e00492968f87058c20987c290b7127c119885a92df075c85c931c9243136456e81c31bea2e8c426868f2d3a25bc4908b9e92df21343f9865f0c9a25bc5ed4ba39bea1a3c0e1969d15ba1364557847316e2248432f8ba29beb136456e81c3107a37d4252868f2d3a29f26fac4771d352e8e0eb8b4f173a2f725cfcaa908e62dba5cec64f224d2dee11d83fc87d30fa49db4b6180164a0a597d1e1292d070e0e18ba495bb202c5c84a95831a4d02490c807101612ec0ce8423217e526c0e547718ca6248226cc68f173a1364b4e8b9e89b32e743ff84d903861dc45978b611746198c4058b7b08e2201c343867d0d8620e441e8add033a2a54a4d90bf085f10bc1ff4a9596f611c454a4b618ffe37d2597c7ff1536213455544d98ffe) (ReplayFast.packedGroup 6 0x4a4ca4795e3221e44421f4c6a929f22ed452486592a322f143c585df17a241e43fa884f06fa434c32d848307d2358c1a4927f252648ac25c8f7ea5274fcc953527f88423dfe8da8b709ac71aa4a8c8bc529f22ed43c585df17a2213c1be90791f9e213432d8fd115f201a47bf84e524561e7c83f87931ac53dfe6ab8f7f026e04ec3b5921786022c9a8c0d0f3252544466618aaea1a71aa432d92ef0e0e3d02847c513198712c407a8cc2a0f3213c5f4506b817a1a42417c349109e546483586a929f23f3c3c585df0cb617dc35f935905f2035c4178137017a1154a48817d09d60a6c008815308424f62835c78b0bbe1aa432d94f90bee1afc81393f3165e207c7eecc6b0dd21eb40514fd1a7e64c4497595749a9f353c2728ce89f9f196ca2b953d1e813d7e331819903913d6635589148b5b015431c86910b5a588a27ad30b09e90dce362837706e656cc3d996529dff0ddc1d24ee7a7160bdc55d4b2396462c32129c2531e3d2bae494892b15751b6e36d8aea9daf4ef42ac8f0e95e3195c90b4aeb943e444459d4ae79dae415a4a9c42d15ce3f445758af103aa254a76ec65f037e499a766cedd1dce0b0c7664ee79dce3bfa3d5c7ab0fe13d2621692cc9e7f470c460813c9e23302c21392f89e1f002400780e68e6718cc31a87329de320142324ee79dba0af47734ecd9e920aec7af4dc99b923b2e16182cf1cb1372671982bd1c61371672f82bb1ce536e66e28ecb1b720b5c6e44ecb85c20b547ac4dc59eaa371416c8f7e9be70d9c8284db7900a57a26d5c0b1056936967648ecb057a3b3a683cd071e220aec78b4d07859e0b0c7874cc9a286440a50dd19f14352e3e0ea81891be6244a556cdab171e129c55646b9a00e434c9d0469d8d721a72659c5cb1d9932be79f8caf1baa0afc7a74caf85aa0af46db4c27984e096412b8d0c984f34141388da89843341c6d2825f1b7d307660e8cc918420b246574c1d984e32cc16a8c1c984f0afc15e8c269daf004c00680e69d5b0c347884ea98bee592a584cb09161e2c1c9088a6882db058c0b64e87802200240c14e6980063a5a6d5cb8f151d366632f88ae97b752ac1fe81571e95283e9088a7a9257000c4b0892b1cf925860018e6892570aec7214905980e3672162c02d1a8e3bc2160c2c10589239e1578cb1117b02ec10348b18ffa0a942539573235d1b3e2e886ce915f1ac48af91812d1d229e358861690cf0ac415786e12c0d1bd68c0912e8ddb12a439a43a38eae3f72162c2c507460b7c76b43a39b320b1c6d543a1801a056c83c439f8026003406f4397831225821c5cc57111d0e1e005940885eb18f431d83f8854f406c15882af22d202ec15342ef806208a2153c5f70d2109369f382a0842f3b0475b85271d75029e36f927e81472d84af1939a804712dc74d84b7014e38ec051824b00463abc97a884b042e3acc40b8b2b2682087410f84eb27ce10b41d1838b1c0e41547434217896e029c71d80a325ea085c9f38e8f09d60d0c13b8287194e393c6908e07038e06b450691f30766283c1e78e86842f12dc0538e3b014631a4425880b0d860df49c2945908ba465c2308e8717b642e40f08389085a087c0be8e06814f12dc74d80a3049612dc0118eaf25ea212c0538eb30742205c9f38b2b04234d0427540a7896e008c75786fb0146092c97a821127ce085c27588a7115e22c41a18349117a241443380a71b0e0934a4b40a798d210ec072856328de3ac48558e612c6a3ecc1538ee3014e037c8618de4849b12dc05193e709d60d241a192f5049a0ed4585424d896e008c7578c691096202c361845d232e42e4a0d94491b0e17f4306892b1d5108461089313070e0e7c2108e871c0e055c83e40a3896e028c71d82f51cea2be4126826504c60bba17ac4b7014638ec97a84e91d1e0bd49a08aba85eb09a4127826705df3ab472794651a41028e25b80231d5e4bd442584cf08760bd42748e9b1d1e1bb417182ef1cc240c46c380a31d660a9c40b839711cd1bb697a8b2685eb12dc27584b71cea008c75792f51096133c21d8e9b0dea0bd43768eb311bb0ee4a1146f586fa1bd4759881707160e8c7438e07294e055c36f86e306ee0f7c57d956f1c9d1bd61be9609270a381c1c48e868ddb12dc74d8e7500463abc97a884b099e10ec17a8eb307723f3c38987d725da40c4a2c8d21125a41ac3ce82e91d5a52f46c382710236268a17ac817090e23a44638b51076e0eac70388dd1d0d008e42584b71016008c74d86ed1c760bac38782f105ea117423184eb1b0e0eac9c28eb30dea529ca4b46f5843e4f9c21683a32bc6381a376c023096e3a6c42586ed1d5a1c0c37a84eb125a4f9c1d093951d6524b625b874520821fac96f46f5a68213a48478e8f049e393a376c4b700463a6c42586ed09d239d449686f5272b0df41c393e10f5e3a1a37ac2650de924b625b80230dda13a473a82651d363acc1d086f5a7ce2be2376ce8f09d609a49a04023a5ea12dc634884b10161b0c59587870ac6561c71d892d0eba312485c8783226649cc6c386af0b0616243768ead1d66008c5918eab1d521bd42939394925b12dcac38e3b10964bd43c385631cc256543ab912329a61e0c75686df0e1a1e7475493ef1c9e094c49685271d560c642d58de4a7df12dc75692f510164fbc8f8959707be1172acbceb31d1e)))) (q (q (ReplayFast.packedGroup 6 0x36727f0cfe129e14bd63739310878b1da41e2405983321b0c02c83fc8d0f30fc47788f111be22444b592f480b3016494e8d650d0e4e6e854895080b313140cc872d288e091410780590d1230529cac689040d4e4e33f8206914704ec2ca4495892a064c4514af583b22bd2996c1d914c94c6e0b5939ea627126439a4f0796e206342058f07268e2e222e2c5c5146d4c46374879ca61722444789650992b1ad464a5307831a5a92982c18903aa47d4b5390f09fc73f8c912488b8816222c67a4103a60a040c00a52f5a5ce4eb491752b399e618cca6b8425011a0674884951d02de48ac959801507d64b9607d805aa58f075c2369698a4f7075c23681eea493130c9e35173881645ca874d01329c92bae26196352d8e45bc9e3863703464ecc87481188ee749243ce87730ab61d5c5754d4f8d4a03246a781ee83ef49ec07781f68fd31fa41fc4f2f84663cba953c21d28fa4a669fc82f8a527066c0e7527fa9e60512923cffb1f6548863638850a40705d48b8456b8ad625e28fbc6e30e850e2e1c59352a3c7570434b4f09843a3c228edc02723c546fe21190bea26b404c25893a0a2230024b26410b8962042a872c03105ed434e20990e49ab703246ad507fa36e17b27eed14d11051a2e345868d08c13f46441932d210d3f3e1a38eee9f73075cabb4f97881a3de27c5d4cd07e93dfe21484b328493d0644c87b72bf53c2e1e182fd02be54fa777c4b9083613aa774ce9b09ce39ca6f5c2a3263537663b4947c880b1da420244479f16111a6e8c15706fd373e00882449b43210c752433d818e0cf4a914711883e3ba41e4871116b9358e4478891202624cca224d4f912233ae47895d299870d0c2754ca1894a4b9a458c7e511610f1665083c49803075ca8342cd859a112a010c9311266237c448896b00412d0e24f9134810f13143f690370332083c4aa8689010e05d49638c14967b06648589306965f11f4ad04b1986c2202c8df4b0b92665722575d05901b2165a574c4b112b12b9634d8c0093d7034c901429b853e33ac14d45818b020c024b2c0c703d120be063848103dd1e6625580228ec3130c40581df0c8e191431c9299250d1586201848b285a45cc310861f1f7223ba1f9c6632b0225940178c9e8043075c97386a723b248bc9a991f70041093687b840b244102d621491c0814753e432d86a92a320934051882f1fa1028ea7c824d0e921e2ca8c884f014613a409d8139068e1e1c59380b507e62be205ac0b50ac23c041708da08ac30b7416f8dd087e71d241f9856104d209ac16e8d568ac338dc1398d1287e7357413982691a710b063b58bc4816b376478582db1f2d028e354824d2a32213c32d80a320fe4db409e80b505820fa618083e905ed0b063c38f6b05822c9a05ac6a90cb6028c83f936d29f209343a49519109e24a477380b506020fa6a9e946c816b1e1cb5940a3a9f25464a4780b5049a1d2459e884d109e1e2c05183e9026e373c04d804d009e3ffc3d5949528c20eec1808d9d29b10fc63cf8ddc87d353e412680a30e92196c2fb86bf29261d8217dc0bd08a9028ea7c9519291e02d459e86a90f16177c42785f70d7e142c17d83e928b2028a1f4c50b05f60fa4a7c9519291e02d412687490f16177c427865b0bee1afc0b983bb076a13ac25983f107e6491c09680d120c23f94777805a87e71e1ca6c890515d50fa6a7c9519291e02d41268749167a213c3c5865b0bee1afc09b809b001e01347fe87e90fae0eec1da83f504c2491c77384b3055d0bee3c585df109a1b7c3708799016a1f4ca7c9519291e093459e8b6102fa00449c982451bb902d6354884d0f16177ca8c884f0cb653e42fb86bf210a44bc7a0803d0dc20bec1f483f323e2527428580b50d22158405995588a1712e491543f38cb60bec3c585df109a5464a7c8f410dbe1b8c1268749109e17dc35f87f11bd624a45b88ae915fa2bec57691db15c90fa617d865b0d525464a7c8f410dbe44bc842803d049a1d2459e83e902fa0044122892915810bee3c585df109a1aa4a8c94f91e821b7c370865b0dc644bc842803d049a2cf442786bf1b9e026c2998fff001e00443f8856112ca4f6c2fb91f1293a509a126c3e90d5221343c585df2a32196ca7c834927ce0bec4178b0b0a1642147a0803d0dbe1b843838799049a04dc0988b2f23e254f46208965109a213c3c382b105820fcc58c89ea965f0d24a06450b905e1f4c2859482961753e432d86a92a320bec417834907d24f9c3c5884f18d6520c09b92470f0e367459343f3909a196c2fb86bf0f3e37741f8c3f107e64452417d0272d710beea7c86a906920fa49f38b3d0f16177ca8c884f0cb617dc35f90d32526523c17d8b4281474b9405142fba9f2546432d86a907d24f9c1a4884f21a64a4ca478fcf167a1e2c2ef85f70d7e04dc5978b612bc62c2c41782fb017a412c15b4b0b8d52213c7e78d9d16152cbe3c594f92a32196c35483e927ce0d2442790d32526523c59e85df0bee1afc5974b4385422cbe8138fdd165d2cf6a7c865b2a3259143c5884d109e353c1f485df0b7a2d545a18b5114f62cf428987f519850fa64268beb29f241e43c585df0b7a196c3fa8bd1176a144c1f48d4f22210fa6354878b0bbe2f44a7c8bb50a2641e43fa884f2a320df486985bd0cb629241f48401080e104c5b88af90692) (ReplayFast.packedGroup 6 0x2443b1828d080210dc1d583af05220a2c1a792491f763fc4173948b030e068c0838aeb0f2e1c5c2768293148a289c51c8a4309263302149c6a122fa24748bf428b868a0a2a146c4c303be202c26781c310b258d4afe89d706ce02442fe828d06a20d3c9248fbb1fe208740d18107053a16bcb6d88272a360f22146c1c32c6a1d8c26181df101657f4048820984120b8c145d081278d0826104829d1ca62be2104c12f278d070e87981c3099e10cc10441c383be130c4058091099e57f40e18209086e0a2c14d4209898646720e1d6c70122130c0ef880b099e57f40e18437053658d41048083245508269248809009204620e1c26105322be2048c4cf0122070c146832b112a0824262929d05261c8421c9239267205046e78378912b43cc267828d012257b421996c710b61c84490485b8bfa0604701839909a10a36048828d0fd72db414a88910f0a075c5c847858d4247e40f684d182ca287a14ac93316be2f82146d6c721e6130c26780912bda10cc14682950e425b0c7fd42958122133c26181df0386118a146c5fd030239c4701816b29f90246267809106560a3440396c704110a36048832b099e17f41468209098a0694149874906a20a0c07f93d5227d0a4e149828102810826104848d11290a3639084cf051a1d241a88cb90506426489f867b0f090a360ef84c310161c8449084cf04960a4c14a93a32c6a4f1c7fd943f0b5e16ac80c885901fe5b6c15c82e5104e0f240bf803d051a04042688eab1a42361c08e89de820338e46c28e9f1a3e3a8c0808e9c851b34746c18e931c6e3a5c74881018ada216a048c4cf012204043f588072d8e0a323f5c101012232e482082830e12202414681a50f424cda146c4cf0bfa0f9421b8ae304121fac738410181220404146821d04f6050446296c724924064b1a48c58bfa0f9481a820908fa1fac73941418fda13145374101899e02442fe83e50202201cb638141091208243f58895841211b47d2942c8fd722540b292251126453467a8b7084132d6451893071715050626796c7100e1cec324820d2162082433f868f099e21648ce87eb02821edc801882a8fd723142368b591462102c3f548c59ce62f8493088948fd72d6486c8a30820304042628795883a4672080c4cf118a02443f588090f2a5154080919d0283133c99b85fd10b220940a0877f05ee2e444858a7508da308e7028e9d0bfe3a9a3cac70301221fac4048795099e2314105820d03a61a340ee86470b6a0adc2de814105ee2e44060846d18462f82404c795099e1b0c350880b0986077c8b790f3249258d40c3863d10b203ac08085af0566323c34889d7233a20a41b4947908020c040608809148a263419b8a432a8520260b293471b7a37fa3f5c7210f3a3fec3ab93368e0713140d2820c8123133c04887030e1241043a288070fd6450439d8489099e2b8ca32846d16b228c45c58d3715b51c0e04887490e0603fca5f8cb9227e133c33d872121321e1483493368f0b3f4c42c47038122133c38182832d8e201c84a843715c61e1480196cb1ce1201e3f684c50e751e163c2809105065b1c2678437100d1e16048870305065b1c4048cb1266d1c0e0489239099e17f43818d65086e1ddc3c28f4d100e209491d4807a47231047a686e521311e162678ae3086e40d423e832f1ea91ddea1491408e070244141c72127e24102048c4cf05061c0c40380fb01ee024410e822117e200542fd81db0d86216441487ff20761a443c285750af6051a048c7030122202426788590eee460c8a096051875202607b9029099e21640a087ff2539201e0488809012235941418703099e17f4403875d2306450439d8489056e002c009817f19da10049b8514588da2e4239dc73b108d201e14188072c6a30ee35082f7172203048a248078e060244403875d230645041584807812235940a0d635206a11f40a0938a8507201c14180fb01ee4b5c10e822119623fe492c80150986077c6188c3aa5af024496b8091099e21643ff9537253a0c0484a93fb01ae0a5c91596c7080212249b8cb9108da519296bd6c719610a0e40380910506202610e827b04422fc49eb42838122133c35085fd10b21ffc404830101ae0304058828309862e448a2d44524f50a0e92c8d65108e3f1494389550c8a1f9c1bd953b00ee016c14183be9013133c42c80911aca20242618905206920263ff92d703be5b42403c0910d8617f499b8223043a09ec1108bf127ae03ec07b9259002a17eca048809100e45143a09370a8134a7491584c3206a000cb508f74a7af359426788590ffe4f5c2618f079e0e29229ebc8470c92191402d895482830304a124091a81203fc390942b298a1c0c2ee8fd901224ad40a080d710864f5aa15c721281203fca2b942b266d51968838be0a8571e5442180ff278e50aaa2bc223043a08845f887430bba3f6490080e702815096a129445912224cca16c5fd07ca1a843668be0a84b1a84a125429898619249435337ac6a4cdaa12c1e924f6059451854098e4236d442187211ff658d499b828d233940d658b846d20694cde49582f9164a2c5c99b8a14a06b40d45928b171622122c88353f988da11f458b53ef9c9239ec12f8d18917b00b471080e08f431e84a2a88bca7b350a472653ad8aee161434852ff8022065c97f539f85f252ec17e5311a156)) (q (ReplayFast.packedGroup 6 0x5a413a94e715250a5602081c32396107c0b48b9104ea198c0ce86a113be567c19981cb02be137c557848f0722137213ac4c5264505a613a816909c2111c2368294888f5a5c5af429583ae353c5e1427582d209d45af893d11f2574c27042758082070c20f94ed0ffe05a48e584cf0d4217f45c5846d052a2244a738c0124f62aa459280c1098a0504403877f23761cb47988f5720161d8c17f4191888e13720b4c9df04ea1384247846d0082070c1e5837d03561a845f0864f16be358ca8a8627126244a493d901302c205a487395c303220284199824b11b21062199c33315f1138602081c323962e4213ac04103862abc0ce841f098a050495993248387070c4248275069f11fc5f443398cc6138213acb710672070c13a834f09ff277c23dc33708f50d3e020866309c20d3c557427586720ae402081c30cc60df4350819923920a6c27f89df1722075c19b84dd258e23c406488912252057c7af81cb00ba10042158af917d2137447988bb11e225ac47788df0fee112440e875318fa09d227fc0410386472419c866328762f642708af917222fa45e28bd1239e075c3fb869d11e113862158f0889bf11b423f8b9688f75744557434fa18e102457c433996e2070c02084df053611f433186c3069e066419c8e9b18ca210c4208ea508f60c6c72644df808247241a7c47d164e0d3c557447d88fa2c9a269c4ef153d070e0e18b70892b124c19995b088731f2465141c383861a845f0864f0d9a24c48098fb7155d0d3e0ea832f0929070e5f0834f038610e414d864f0d4227248a2862688734514020829b0c9e1a8431391071d360cac20088431d4a0ccc18a8af91bc60234b5f434f80820d3c8e4829b27f2193c35095530c4d10de2498b72869f0664592847d23922e2c152833991ce397a173c7f716850a6e246849316b1070e8e4804082cf0cdc19789b481ef05d47ad4041949217f40b280f7030201045b68e04808303dc32980411092070c0b3847f19224c4c53e41678ca62d4c55a847903aa059c89291f8838743cc0e141af8e6a2aba07bc0f7008221245f440f788fe03dc0d7829b02ca1a8491281ed03aa2a4a0d7c47f01ee05940e186a1035e0a6e447828ba026539455741afa76e07b207bc04110922fa407b847f0203059470240f78202070c07b81a5098a1fb40d7840107f20ec44ef8337172208262468686835f11fc0d7841d1d1906be0b282090516594447888f31122453491281af00c62b6a145d21f15f108264e389ab244a487c985410188fe070c02080f7098a1fb40d281650d861a845ec8cab247a59743a5820d03a61a24346868f0f4240fc91581ed0c96224c44886d5123e23c48bf84ed0412164c0808e071c1235c42b4848d17050406262922b2cba11fc01d802f028e0cacb288401082a0504995823b1b6a3614b3981008413035c06c8fe71c0903de26280f683872924020884917d22dc423f81650ca6124c44540f7834a2c648d8409191f62d62020c5fd07ca1a8402080910386060414580f709820824195829b260a06244bb8b4a85372aa453e86cd082211e48e8428b948a27dcb208a1e841305946ff8e0709a638120e1c091008217f41f286a103860cac14580f709820822145ca4513ee1b340ea8499126224e480984df187e4c042008a31030e324a104c4cf0fda1cec07b885923ba19fc0f1911b202e0b9c7e987b7200e498448d90e91551070e04880410bfa0f940e184c1149203de07b86a115522a4c7f186cc8387070c200919c838701045249189155d03deb2d93051715024602080910932124c54440918bfa0f9407b816526c202441429347155103de52289f70c1e289a048c40b16de4c145444041899e082414580410536542c26287ed01ee0d2c112922a80830a2c267809106a20a6c048828b0656133c1048807034a13143f681c3051a10041a7944707fe0eb4915804109da4514350829509c21cf447b917f225a2d7c522428d898a4caa048c29b0516133c1048807034a13143f680910d8617f420e814107f240dc623872d06ca0d8c1a78339195642c43448fc3020e0a342d5854b09fe040a19cc1c3099e0824403834f28aa06943f684c5083a0fe41b281410e5a0a2c1a2812b195644340e9868d0d1e133c42c86a10bfa0ce46da95711f7e44fc0af843708fa4d1414a4437964a2c8492d8b1e867331144158b25142a1edc930428b899e082440381a5098a1fb42fe828b05361e5419c944707fe0eac0a04339900e069426287ed1f8a083c33f868f03ba2164400833907560ee41ff882b0e5a1d5c38786ea867320040d284c50fda05041fc872d2016091441580090eae1c3c81c429b83861faa07bc1a5044210741fc903706c60a6c07b8014853706944aa428b899e082440381a5098a1fb40e180910d8617f414d828b195608343d0868910b20a3499b833905ee1dfc53a8b1b005a4ecc2a54339899e2c9c19c847d1ce50a2e14d84cf0412201c0d284c50fda070c36185fd069e03dca2a80ff01f6511c1ff814108720d8c99b801519561a24145828d24ca461a1a7c70304110a6e10484c5038632ac0e9879516da1e14148c89105290a3633394e88517418417b42099e0e070e87984cf03865b1c0ef84c31016024414595ed086657f4b1a876304120d3c171885a8517133c26181c310b258d44eb83690656) (q (ReplayFast.packedGroup 6 0x2ac24d86630122043c02086a1099e131c92a950524964e8c35681d30dae27242018e7505220d42055c5eb015503dea45877f0ab2175c0a7844715ba33347ec90f92c7503160ce8361083e3f3407b835d1736416403d8cf88157059c0fc80c5155e0584048833701863f34331810f0d7e133c0cc90b31916077c05586ad100a1b5c148835118be1a44a3a80b9020e01247af81cf075a0eec778948b01790a460cc842b05fd02ae0b080c3191603ac331819903be3f34048855716e61f940558aff2c5e03dc5dd810317ae1e4c2d185130cde57620fdc15f03d107e6409813082cf024408784cf08fa059c9c3414fa9161dfcac487cf088d031624d855681870df40618a490aae12740ea80910d42059449181892742553c958889d113e224439e914d018a45fc8b186fd09e2240c4ae87c10f4e1f8c7e540c3829e15a48a280c283a3105403191d3238d030e2ab849b06fa02440618b90832b2c9c14891fd2d81053e2b4837d0122155c3f2814f0dba28c2048c557032a02444dd8479029607444df89c721e626740ea849d03f502460ca849504ea155c048849d03aa05843318b4f08de47e44478891202623c40fc84db030e10040e7808d06650246048827588f22d3a048c557012212445a7413180825412048c1610cc6155c26782750d5a1b5c557819921e6322c8598fb5026212240af81cf16e2100404842758aae09d453e8295156909d60b0943b0aae2f6487990b3091213240a5827516e513265a08b53168a2cc43fa91b522922cfc200969a892b06542ab85fd099e060424a86b908f211f45b68a1f099229f492f84d70db60d146ff46b9832a12542fe84cb83023812264d0f3146a1c5a24ac16b09a106560ca89df02c211f42ab8041092a07d424e84c90672198c267833310a61ab436b85df0f3e132c3c98bd08997198c7588e7f099604ec67c44c98aae12540fa847d08da010426786b91462132492f8401082a2b6c1a28c788d73125435c8a4915f210548c446b986fa125438f8557093a11f45b8841d299e1edc35c8a48892b0584236873b17222abc7e68c8b01f6125239dc46d0ad22e4238fc557029e29222b4c37d0e3d065639d819513be05842ab86630ea60cccae8856902be43345b8475382c21a84acf8cf102be42ec5b841958e76277c2ab8041099e1d543a9819509923a6a3a9c1610cc61d4c5b8841f23811d4e2ab8041099e0f2c24b84c727461d4a3aacaaf1f9a43cc85984890ea512560cc910909291d4e0b086630eaa066488485570666137447888910ea6475c0af918b1ebd1d4e3a98b708eab10ac04692bc8ea743b420091c08e771cec2ab849d0e6a292239dc37d13be1c7c524855702c21cec5ec8195035d1cee2ab8b9117a2126c3fe922522c250e238fc5571492053c38ccb710bd743cc557414fa5c6053a17fc0f7043a17ac95e81030efe01ec9e5811905fd1c5e87984331c05155e0208bea892b462c00a81751ebd12465c881d18ffa12440b586a12252223c46f81d1112223c487e883109b6187c1c2896686bf0d7c1e043d986c2446c1fa945f05ea0aac85486ea86bb0aac15486eb002a1fbc62842938f9e4b220cac491093a2a4a0c7c1d503ae2a4a0a7cf35029d05860209648829b127490e40ed85be3612061c3370ffa075c35d86a10be61b74ae981912322548c3f188ef11e21e3c3c980c9018621fc44885572252232c0b0835c815708cc20484970fca0df421d849511de23c446790fd112225241ea90f7031e06541a986730cde1fcc3fc80c5029a2324431846501da030c15180aa82d3126c890414f8d76194c2f990c9031a05a420587e5092e0a4c4438889229a249437e88cf21fa1cf4af5814f07b11c0e2369215182107ee8fc888f202607ec237831528311b76ae990c1235d1a763f289188d0f49147de468181b64b4233ac02f22c9189ea45931f191d053e38f814e8c1f075424e84028323075c3fe8491032118160cd8075039d15a624e928e89c3475c87b448fa6060052237c49d02d64b3a223c6ab203d100e23e833d164d0d7e8f483be852b126c13a414f8f52194c35d86a10be61b743e087fb12ae20dc446875506be053c33a429188fa2594593427588fe1a843df90df267508260d38fe520b254320e1d0cf19ad052e0b58479029505a632996a28297100c9b440918fca55b2020c14b00822db404885fd10921f64aee8ea68083070c23c804103aa47e444888f102d22724a7740418082472455741c3812221240b4814b137601048e481c282d3082402091c902d2075423c91f9113225cc449891f02d617f40a58041012221243ec943b0d422f146fa95dd17d22ed434086050bce3afa0b4c4790bfa052c04888490fb258847534091841211e40b480910d2a2aba0b4c14b169611e4048816915510246104847902d601042fe91c904ea2d7c499893d112223e48fc81d319560a6c8d1809084eb01048e48b8b041205ac3508291182108260a58b4e83872d4c6678a7c82d32f8434a8b4e829705a442482950082070c8e584df29ce05a40208663052a043c35081c3088e27240eb91cb09be107c13a87ed033a0f2c1be8ab52bae1fdc237833d09ba08243dd87b914e623bc478821d11be22444b592e7089244a440e835302960d743a9815f07f6232c0e689410e324282223c2950082070c8e584df083e) (ReplayFast.packedGroup 6 0xd440fc819103a211b423c847d169e1f44a458b9083a3126c02c81d10fa2554489c815f155e29245da81d50312489c32c889f20264df48a688ef082a458c57c89df2a6e2cbc59341d1893606565578a49169e07542084191884a126c02c81f92a3227241a882090fa212fcaa8815f172229244ef8291032a06440e8840106a622a457c42098ac2126c524846f169d07e602c835103f20fec236847908fa196c2fb86bf17222d3c4028ed30fa255440bd8361235231ac104868726110fee02c8bc5155e29243528d4502be55442b0427580b2196c356810f0dae126c4e485bd07f507e613a81f8891b1e7c752427580b21234aa8835104ea05a60b485619492058c5a7448d891a07e602c86ad09362f144ef8cdb0e9643cc5e88bb503f22e42246c15f02d2109623c846d169e12fc5c84169978a03240b481e886a30a2c02c8351084a1234a1d8556891b01641a8842522da1ab4267848d13be196cacf874b24ce4792212d16d0cb61ab426790f31ebe1b5c8cd8b6d0a6639cc212952086a30d44297c05910922faa1a8c35102be14ba2abcaaf29ce277a297c0590a660a2c24d928f155d1236a738aae87f72f1455780ef019238521a8c05922da196c35688490dae01648798b6d0a6605c40af865b091a175c2f085e517d60164299819d0cb617dc35f84cf09362e4426e87fd032223bc1a990fd10621f8488a83fb084a06fc3a4835127de2be2246cb6d0a2214bc5cc89e716aa2f34352848d190e1004381452f89362e4429784dc8a672724acf83328a5f23c44488bc50d4a44a2288c3370a222e645e681d701921a9428fc48d2a45144624d84dd11e222440f480c9178905a644881688a1f19545b244db8d821fbcac2432f8d4a0334197952288d739cc9e98de288730c0c726442f92b62d52207c30b1c991016527840b16e50cfe8c19140852b1124202881c80b3133c02c8856851701045ee847908fe2d3c0e6d16d17d102e614a8b70810f26fc4ce94db13750166207804117ba02e432f8be117221a6c0eb846d091a0164557808729ce3d1449c815f13be100461f846b06560ccc593808d29be07345b8819b0ac2459410e8b4e80b3103c5c88be100822f7405c84cf00b22dc42b0828b169d021e26d8aae80b317dc32f8c150fda06743618807098a1cac02c88590d62021c19f879d0b62147c7e28955204605dc89d4087833a10bc1fc40598fda067426285f70cbe30540bc841f039a0164049903f010d103e287843900822f7405c865f0bee53b43588be1155e2d3c34d81d529b611e45b894e1182a3b4c3958499092e24e40af840f1eca184457c87970a66537a287d1c90171138623c847f16a510e60208bdd0172133c145d16d10b1058632a8a9e817329245f080b921e20a2c49840b9899e215c5248be1099e01045ee816101722724878893d11f230fc5c840b98d8a17dc0ef924910165b1c8b7885903461ac434880b90b5e041a0b0d64908722f840b0843394921a6c878893311222d3c8d68b9082c3133c21c90f3086628d42618161144e287c24984e082c310e45f08161169d10e6267885700822f74a76843917c22e44524804117ba1f4434d865721e224cc49e889111f244a40af8c3f2bc211ac199840129422c9a21cc6c50bee077c40594ed0d621f4421c86911fa658d4313931f2bfe1dec07f87970eed13ee1528b24872311b40b1839089c311e47bc41f98ffa07e21a2c3452ad1136e34d8d632251135e3db90ae8823062420890c4899305dc69f449d88ba4e94231449189222dc224bc85d216e22443108b0a892b058c42e44918816431a245c5f72d0105a6478816888df1044148442ba23233aa20cc7b70add10262888fc48807148c7ff431b86363a9214ac497052a13721ddc09d1a3d0e462458eeb2aaa468a1aec6972b8a334c1ae893302be19cc276896b2a62206a1aec0c90d2e334c499867111da3ec219fd0a50ebd0cf619b92c685ff3fd4938429591de23c487e889109c10a4e5b88b4926aa2e22148d56b21de136c315861f23a907e63c9897d2871070e2fb953d2079058623c816082cf457c7f44161a20a2dc20a7c4fb0c2905367528e4d064e378a0a5d0ad2d3e44e2098c48b1115044e2bf830081ef1b1492c9114818b40ec3c140c38d42070a055d3930dad024632885bf0a5d01062ab8041012202ac19b846e808301042ab80c316da124405540c38082155c5a7814b0e3102ae5a780418122043c0558041139245140a640418d4202ac0b080910aae183c0ea81f50186198c02085fd099e0cdc089841f06c20674098880510020a4c87d80ef0c4a031445088a510ee223c48b8981029e2f4407b8bc50192469c8d28120829f1e4cad385a52d61044e0898b710d4202ac0b080910aae183c19b849d03ea043c2fe869d21ea064c8ca878d10ee10042048af901de1e4c10e8bd1029e2f1406492b129a204840af85cd00ba0f245da85db0f9e3f5c861850e8227044c5f4414d8aae12740ea809102c21a840a692771936548c3c680eb01e203245c293991705044e2ab80ab093a075406181ab06fa024435d86a10be611fc3fa922d2c8e56bc49f8975067a032408987bb067e5aac20c889d11b625ac439890f0ea256d2055caaf0156451404880ab02ce05840618663066e43340af855709361a8426e83911721059e06181610aae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe140d944dd89ba155c2ae84e1155213b42118b250ac312e42758343230113b665484ec89c313742ab84e08abb13745228557909e14ce0208ba48a5f42b404c451fa0b24eaa281c6a72179137626e850310a1144632f96148a07292442983f3155d13fe0208a9889db2dbc5f38b4b11c22e2a270c0411741137607b885309ba2aba26fc0411751137625a8ca91d3629342568b7089931fbc5bd44c791aa1a4224dc16f06c647fa24cc2b905760afc71c93171b09124e07286af280d1246984830088ff1f14792447d8e0e1d1223dd4931e4911e689e902688df075c9f640c382ca030a236d239280110de4328144885700e4b44441d883a47b2212c41d1f0510663f68c2c87071004b4a424d8706093220ac4bb237d1046214920288170ec498e44098ada3362202c1291a8d100e382954087f70ecc9c243db8d4245fa1c8c65f0991001601c800486af109c979434f9952318a19ec7d12c9d0cde3329636866710743e5431d884e3c8a14dc64322d50a2e15c831c84eb202c78a424d84b62062104c6a71aa50646004824082d34d44b0e81150b4104ce354865b06020be40589500826302cca804125901a549a05cd2ed292a100a043cb6108121e940834073833a55fa02cd15f1eed0106020805917b901be5e28bd129ba2ed202cc087024a064402c8b6d22da04c202cc4cf00de04940c884c700e602e40b4829b021e016432d8131139213fc0cc92550f16144473a813302be2b820b4c06f05362d9c5ac86a501920cdc236901c826304948a2812502d20d3a05cc125010e01bc267829b0322131c05c916d16da3a6a05cc19100e6043c04389c900de049414d80b908da11f45b68b5914622e643bf824c81730644039810f00b2021c4e4812500de08243e895512272057c05c813116e9093612687f3235105a65f58b91264e2922098c131173104960928087100a01cc08780590d5217dc35f89c9069e124c0b48479169e45b43e891a918d61da4276827503be1a442a98bc514921a94064840b0ae109d609280730322021c13a8bea82d306441a7849300e6043c4e48125010e0164354865b00de133c26e84ff11e22244145815f2aa205a40cc8f5f039633ec76e428b821e272403780b903d203245e6416980e604940b4819117d504960438805024a11e423e877f23522d3a092c073021e0164043865b1392064440288130d5217dc03786bf069e124c26e88f510f613fc0ef8c8f122a15743cf828b0412322c0cc80eb0b5a041c3c58fff009216f42ba85731ebe0494897815f0a6a031c3e380b91d0a50047518ea516aa0d5c4a58ea0851720142fb86bf0fa246a42bc8c6a841308245f541918322021e039806f0666021c1458b7317962e5c35280c906790a2e353808700e6043c0378b710516272406492c717210a2e043833300e601642158b82810f0ccc1458059099e214c35486bf0bee021a199c28b00e6016403784cf072211fc26f833725e210dc0ef8b73021e1aa42fb8333149e10145f787e5049a30a43f983da872301cc087805900de0e4414d89c909ba23c45c8911917d10e4614584cf25e20e421edc91517ad0e4602c806f00e6043c14595050667077c35485f71016130c48a840906664f944eb43338d7e1aa42fb81df10161a442ad855d0986196c0fc9259002a4a1c02a8fff23060cbe3e994f485170cbc145833308f601ca197c07300de0ccc9ba832f08fe2ad42028fa6866701cc0378a89199e2dca039c07313bd0646424805881ef2dc45f58b9111c22d3a039c0f700b201cc42486a90e96336ca8c834f17d62f145e88bb50fca1e4c4be96b0826301645288bbd072219645aa8191026103de039833313be0164354819921fe196c2fb84cf2876336c3a591092462214c0bc817109c2005491580fb1bc6210c4208ea501ee544a199c07313be016435485f70d7e133ca8c8853069e021c5c88be9149244644789172810f077c9bd407386660f6c8b6808700e62aba1edc05906662abc24c834f26ea3edc44f915310922fac52487e50d3a102c1ed830f23290d3e0378b7086670d3c55789df00e70a2c0378b7129b657441998073169d0d3e1a7832e86a3279491689e6810f01bc043432f80de2abc2488a4885231c1c3a141f982f634fa0e8c0c917222f4479585c3083106560b894888323057caa8406f80822f740c88be900b201bc0ca9519034a1aa435f81d10fda3ffc0fc81df2362202c2d641f980b201bca8c89df08562e420cac19117d211fc55794e713be064402c806f155e11fca82849928760a4402c806f287607e40ca429180b229245c894e5202657e20fcc80b03f213042f286a90cb617dc35f8291034e0cbca0896bb0a0647ba197c36129c2130420e911704761dca148c36109821fb4a84908307fd07e62f286a90bee15647ac94c903c227aca95905880df06441a78bc50d4a01bc0d281f900b21aa435f8291066e03245f587ed1ffe1d845c881d70a3d0a4603781a500b21aa40c884cf10a61fb47ff89df098a06943a5965d207e0832037c19117d22f142ab819100b22abc0ea8499065e2c9c0378a49298e14cc5e880f51df101be24c81d50d4e0164354865b00de0624a7286bd113a0cac1998891043a07bc06083e883f71a9c448896b03f6432a0fcc82d03a354140c8c04103222f72037cb4f178a01bc55741918a5e) (ReplayFast.packedGroup 6 0x154e64f9557286d138637186e90f05132e3b28810852b059435088912a7e154a0f8c1d70d4e436c2518979112246144b5829503e10e0e86d84a30ad503c633180f08353207c32d86a911a103c60cc81ca810f021c05c8b4b0082213c59d4087810e03c405c83830aae06a427081ab03021ac415c84cb104620942b98cc9006a16342bd95e30ba65a3a2b9c1a9010e0ae41c180f10172155c27084cb294606ac5b0810089bb05f4af19476899702e407881ab03021ac45b08087057213748a180352bc6132cadb8805211615860018ea289970ae4546892b2b16132c75444e180822e8415c84e90692557c27082c709ff20948ab44e185720d2427481ab173e450c6e889ea89bf0b4471c44dd85723dd46ce95b7099720147b94383810e0ae407880b90aae15cc0d58b61252215846c242c79d4603b471c42b5805a59da0d9c02d24f902e60788087017221420d4c57301e10406814938a817306ac05c81a9014604020d4c1ab02020ae40d581a916c24a4402c865b0d520ae471c8d8505be59cc751875d2a7a1e0a0d4c2b900b2196c35485f70d7e421484694590f5a49cca0390b9188902e60208b3b0356058c26581ab05721aa432d80590172028c0d9878701ca367427486710356058c15c80590f0e028c07281a916c216bc62241b38356058c05c80a3057201643c582c716c24a440d982b900b2196c3548c6b27ba13820d9c1ab05722d84948945924e656ac98f8c4481730ae402c865b0d5202e40b181ab09be06cc27f82b50f6e4f741c185ea856b075402084dd174d02e60b181ab017206045ee87d9283a1a8c6af8e228173058c0d582b900b2214c05193e501721e1c0728d9d188a13a4776945903522d8415941a99c2638a416f8d7681730ad49f280a30572016432d9467239a1e2c1638b61173e4a440d480b918d61386776857f09d2367215ad3e501460ae402c862109c21e1c0728d9d188a13a42738ff11dda516415a44e18f16028c15c80590cb6519c16384e116c24a44a2c82b524e63112310d3e50c410b1e32d881f0afe384c7148d3f05a60b7c1638e1b1aee14f470c44dd89ba24ea334c2ef045200ec0e34659a846059c1144651897213aa2d7d4590565158606389dc81e303c45f041fb8cbe572a0f6c5d90ab2551c48a412389622df4aa240f197d6021c299884f0cb203c4524410b96e22f1c5db8bd303261f94328810a81e32d3c0788bdd0246476c3348be882472f740b587d92bba07b44ef40f181e20ae405180e50b5e031c6c240f1a87647340788bdd0fb257740b5866903da2782078c6630d561b5c2de9467287607ec4f08bd3018e15840788b71193e56040af805d03d2477c09141fb8cc61aac36b85bd28ce4734a1d87f503f6272c84789d483f71fd433186ab0dae16f4a33943b03ea031c2b081fb16e221e4ac0900d2d5d19c69ee8eec8cdf124c6ce46598cb22922334d33b0ca22ed232ccaaf19520fcc07b462b94961dac51d46278f7e293a310c4b5101d15860ea90f50ac2223c334882e8bc3055c82b450389ba08221c2c0d31fb6065c0cd89ea83db0ae408780c71c1a364c1cf9056810f14cc2f0808703da0e145a58503109e2d4a281c6a715d2057c0b28bdd210a1edc281913512d1178604381ed0a660e145f085e120f10e165aa808703da14cc5f38385109e2fba1c2c1d5070a24ec5ee888f202649b405180ef13cd183e25585d68bd712c40c481d512b20a14334920a8bc312c443845d7a6ce3a320f6c1ed17c1169621183470b5907b62ab81ec8ac312bc88541318bee04c20f6c85317d6292404385a517ba198c2b08c9f2b02057c017818302ae07b42d88be90bae258c59b45d7a6761efc30f865121ba2dfc8ed89c68b63108c0ce866309663e2c1fc41ed993e057c5ee86a103d915865ee85610fb22f747538b5303aa47e49d390f5111d15860ea8561245a2cc22d2cbe9010e028c2d289de8b5f028c4ef45a58526327c0af86a703db07542d281ec8b5b12cc27545a58c4a223a2d0cc572bf115863df91f909bb4684281429383aa452c5b84087810e14cc4278b4b010e14cc4278aa909ba021c299884f164a0a4c0b190f30ac212e427493a30b4a12e44ee955b0f3e2f8c5c48bcf094e1e4c7c7429382c606ac69d82930302507471142939a762f9c2d082928b4b06ac7028e7302fa00d401796031b09168635881ab100a12d40ef84611d1a44749048637249a4f6a2a9c6a10be61cf443983db0aa64bda2b9c1631c0915c62ac96328adf4b142b4c97b22a625222aec0c11bd5021e26e885310a2021c55744e181461aa48428df716c22e7c083819e810f021c5a7410197ba06040804087810e2fa2218c4b52ca9021e218808721e615740e8c7f509c1021e8e6816303562fac3fa877117ba1aa40518ce1010e277c5b888e103a22e0a043c4b52632021c70244e18fee2e62218c4e10fea15742188b268abb1dc45ee86a90d4e06ac25c910f2746074c6fb8f41127510c63fa877117ba058c0d5843101ed13b647089c688634f94051865b0d5212d40ef9319223a482421884611c0a01446fb805d101a05f401d92ed25de4f849b6824906024f649a044e182c606ac5de865919222f7405189e700ca10c668f8fdf1c090e163298c90836701045d3816321e62de4ade922f2bf2129c44990fd24ae10c48a6862b0c3e)) (q (ReplayFast.packedGroup 6 0x1d0410e83c9200a1f4c808833e93a711dc9a987f7103a03046ec455d83ae11dc9a987f7103a1574225490f89d239ca1e2c477078923be1d583ad01ae387a2b3d53915fd050611a84bd11765b4c9d1814121e224cc448884b088a0dec3d786e30f624ff42b38a8501fe19fc346820d227e18dc86b8bdd121e25049b5420f805e083a45dd6c7117658d20a0c41b028212f49a195ee87bb436c1ee42358d8e08d2429c6a711dd1f8e21687e2883f02bc4294363883e0d8a022c271008908160288204939f3b5c3e4495d8f9a25723a8c2790ea119c6094867092eb45b46cc46a38b1a1a8a475d6bd02f9225e1e59070906b0df470043a180260e82419c67f20bd0a9eaf482a690634334a6047fd8bf64bfa3c8d41517fd1be66138c208cdb341c6d24515968e4b0225fc56d0df10e561be8394889b1edc3e88974846b214411a8a4887bb3004594423593aa273c15c844d16e22fac0c690f1126243f446789350cae204c02086b706fa1f9418284ad13a620d441884b503be20143c987910cda1184316835307ba0c3c193823513be3a6c44b88eb0a2911364ea84bf097206945f5841b21e224c487e88df13be2e440eb87fd094e46bc41994390fc21e345e883f906a611341848321112e356c5da95891789273e4ea8beb21e224cc448893121fa1b144e78b710fca12b44e98831096a077c40284630ce64c7c7548bdd1226277c0638b26939f43c449888df139d27564f98beb1f9e2dc4878893121fa233c4ea49f397d643c449890fd11be233c4e78b7113ab1f942569087106a1e4c4e996c5096a4d0c57649d3860a2e424e7c4bf1722272e3fe9657164d17062e08a3e85471fd40eb847705464b9a4e4c347164d26d623b8a2e889345dc5b842a3a17a56d422483530f6e1da41518f0a92fb12d410e834322ca52c44be49aba38609044bec1a3250d25de198898a92eb49845ee49738f3e29345028a3f0f263cb21e8ce8d1d360f4472649678d66406c848896692e315642ec93bd122a07740ed8a850029259e15882af180e02ec2cc86e100163aa4286495d8a0e229a4acc0031d5d255e93190da92ab454c843494b86fa020c6e04363833a05bc1b1960c929306641629291038d251e0838053128d25063278940928f4f0c1fe494182ca24e249fc4b9127710449154939ac2e53c2492d21114e511be34c8b2708de277a491ce1d1ed217fc7b74921a67a255247bc88f11be23da48fc6991fc1131634c84c489831304a08491d9e7e3c6a48dd311125501de03b82a0923307548de490f83ae46f2262c97127a10f163fb81d70d3643c4498893311be22444b5922f26a6476440e815f01821edc1e2449b883e1fb4262849b206e2cf2485d5a5180123ee0af817910ba06145ee48f9aa5a426a47bc2a503ae2d0c2258b7106a64a8a0a7c65d029d23d6357951091e711cc5b240c383aa030a478c6ed17b923be3fb88ee91db031c47648ef83ae21fa476c3311afd236e0eb818f17b22e1244cd483113123665e68a3d15464ab45c144d980822a6a04bc0970096013c7ff420fa536083a0d8c65302ca06c20d4c6630d5205e426c81a891a3198c96e450581ba1412465c6632579232668c8e7b04d638ca462ce751b0e046c69048bba0324f1a44cc89918d522a698f869091330a8414b85390e4e403a44ac5e52c151bc638d86f0911b1e4c51f488ba8722f42014cd1d00523a52444c0031a4d019e444806300ce28e2444c9cd00d2263243cc6b3101d21960c4865724d10bce2c382f290c7003401a8efe90b71d5c84948598d7a276a42bc75d05d61c3c7e444f39d3a13cc71c45bf97622ecc5e085bf179d214e1cf81e490933d1c70c85ff1e9d21069c18782901f1d7440790908b4f169c05e48378eba3f2240dc4b3056120666468cc705a23092407c8052171203624c8e5e901335dc6e685ff1ba9201e7df80e48fff59cc6c247fb849e3bea3fcce0f1c711fae13d87ca8fc701340de8423038a52d23e5c709208909b61368f611eaa09cc6a847a78f4e347a396c72d1e051f2600496708f830ae415947bb81620ba499f47ad8caa32ca08ac1151ce514ae295958d19ed1e9e6c281111bc50c0e18189468f4b00c497540df8572037a3c2d31f0f3e429c80c87848f4308ac11486e11f8d1e5633e92a08f1f17bc96a85f08f0b1cac2da43759e9a0dd23bbcef304a23c7a3b9cf011a6609cc77947718486090436f800904591d861208243001e40aa048cbcb17762f7c0488bd68ebf003c005809a8eab0ae415847538d8a5592107d259041d140647184270a01081605b820502190c1eb0f866508690c0e1838df1060637ba183c3071d59045608a8de2836706cc15044578f5a115c2654751806230ba39dc11f1d3d1bbe29586ee822b045468f426d8e7635841368f7c8e7709c41378d568e3f38e41698ea28e331154603471799624204a8181df2095011629580448e070b8c3b18fc88dfb1d8c172c2e52661000600084f08dbb0f445b842f382720bcc0724045803e1bcc02293b918351a9635286db8b9e2eb235ed3ff139d1ae638782f118551a968a789ce8d471c34955469787a21542343c80b29a919c6016944a8c4318844f9806713d1188603194a489a72a8c2698aa68bd71d7483480e9056d13ee27d8b8a8b5f031c06689d28ae735c46c485ff1b25155e635857f0f15) (q (ReplayFast.packedGroup 6 0xd3c49f43798d8e050465480b500662dc449f9221128e11f4013874909ca066492593a3041a1f1433f868d01f603fc1bc892888fb050401980b519522dc449f89472442139492593a307aa19fc344847c87ab492c3e283d51251251e0cc91092d36071c3a48255119e090249fcac115fa238456c48cf801200444754379a08641840a393bb0bd105d60a080270e9248841a38199221202d40198ca906f201d404088c1119e05d448ec19f190505d6094938d02e9233e1a390430f4a4f3400a8681033e47fc9fd947286f359540138749068e32a40cc81cf038e0de432f90570022090412a8835906a2b0a24dc4e5093511f60cc86c50e92484c332874924724dbc23e87f120ae4dcc0a343d58d1e19fca11940310550d3e05a8141038e557c0198199039e197cb4d874907aa060c008834e87ab00241a7c2411ca502d605a869b028200cc0cc842923322f744f18ca9138a2dc432789568543072c3328099001a00c4676423da2ca52c41509483052e08f410394c5243102d60a084292d3610440cc910923322f74327922100661a6c1a7808d0e9224fc44280b52316322491581c1033e47fc24484e701fe04a41a98d0f128e4b445d88eb90d9624c44678af916e208cc1ea826f1239251e0a08ca90332239c116870f1eea2c9a49fc4292d3602343a48075048206648cc8ca91276139c49f81c1016924feab88ced033e04a40ba830119610d3e214969b08220664884919917ba193c0e3815f02de24fc1a4834f002a2a9407d823d0b8e05142de86cb12661cf49af87b7243253142c389b101cd24fe21481c702de10440cc9109127e0ef4915834f002a139c79f8aa51816486249fc429038e05bc2088ca91276139c1a7864f2386090c0a286e70b7a0dec3658feb06bd2406494936f21364fac3a248b98d8a470c9ca94928aab4e8c285820d0d8a1f14494874924724dbc23e87f1246e1552285d609208600eca02449b810248aa1bcd47302790d3e8e08633033244240e392e522b507ee37380a71e9905d6097812904c23b9a019c1411952066421184b9221e08340e98033109614445ee81fb02ea2d3a0fdc1410066108c24d828c82eb2e740c28b9680670504019837d0d8e21440fd8bdd069e05d20fdc199097232a421193a32d9a41240fd434f8282443c34781d31952193c0b5818516be438c9a489330f6e2e0c44888b926ae2c5a0bac03302820de425c910d1952066428590ff17ba06144e340338282066425c820d221a4e8c211910f195200ccb66805302ea466c87f943082eb1a6c0a0803302ea12e4654842327465b340cc9049041a443c0e98bdd16be24cc448834f02be07ac27589510686031c586434f833212e410693a3216224041a7417586f226ea019c6c7028221441bc850b033212e4858820d221e3bbc0ba80328a170de48878199097242c410693a30846040c4a340338d1a108c0e58f4b038e18cc33283fd23d60124623827f128e02641a6943300663cf21bcc4b92746108c65481992d3624fc641850b230241240e781c700760d24a2f82a123ee0de24aec0c7090a361248fc477166d10ce31a87e72119050652490f1126a453432b814119a210cc5b848f7960a2c1c4ab8b0e8e671ac44ae94ff1a7e1bac3a4873291df0aa49d548b989022592313c5f714d50f164d583c4830b05ac34d8185182105060a08b4e8b8b171451f45c18b8228ea301c69b0d8e2f741f286270c0510ce0a090f308651fa64ad8b588acf294c2418a228abb157450884811431157623884751419124692c85070f2d05060a0853288df409c2484469a12246a21b2c3650fd10f16504898f238a28a21b3c233095a3c621abc567172d0b9e5b989e51fa22bfa166d0212d6d07a6063848503d10a9625a84ea846b11dc5cc420f912246144b582a2828308d44258be9046a0df40a082cd03be32f410793e705ce2dc2107c235059a077c65e8b710282043c173880b097a077c65e89d706d258d442582a506ae0aac154820f12f90b9e52490f1126a453417342cd82820df452482cd08024f9c20d8b7121e224d48a688b915b211dc19fc49f0bad0b3652482cd067e0d0c10e83c517210cfe524814121e224d48a6833f16e20b9e45c8af8859b050411a869b059a043c8788933112211bc5c842cd821e28bc50984770fee25dc600890f11ed050611a814103be32f45b889d7101612f4afe82cd05ce277c0c6963505520aac15c89d706ce12f4425965513925b14b63916f278e10041d58ffb0c6e014492c93470dbe41845ee830103f21e02173c2b9097a262c9a1965513924ff44778a04859b08d40a082a5897a22ea0a0c2cd0282106c1be93e7080208d425e82a50d3643c4498893311be22444b589df05722dc425e89c90f8a2e4423b855d08d2175a152cb71145e281423b8233093e11fa0a0c2a5059a106c5b890f11262237c0a089c505ce26ca0a0c37d27ce2c9c0a0848515b20cb448742a5859a106c5b8837d27ce08d425e8a2f140a284c15296d30f8a13a479c42cd846a12f434d89f3268627144c581d708ee1fdc32b891f21e254bc49c87b7126224cc0af88df112225ac1e189d3103a0d4c16689b293e708d452484bd067e2dc44f99655138a26a424f84771f2d27ce5b884bd164e1f1424283d093ab4a148b2433f851a08d2107c741041e58d415589d706d2) (ReplayFast.packedGroup 6 0x446c0ce82a105ea0d7c854885110ae532c7e983bd00e50ade1b084b30836445c88d962906bd0a66255831283b7076c050829917ba067c5af8931202607540c2429997ba2d7c499873d0c9e1a6c7bf82990543106c1b0842506bd0a66259841b0d8e08f442891fb089a294211ec41b0981073e21381ce840f07ac0e7c117039d076e050819f03b62f7432781c083e7045c4fb41eb822e2a220eec1171569076e41686c70966106c7bf885123f6113452441d38d8e30d20e7ca631a6e27da0e0ccd516e1001e46381cf000d06168bd8b70816b58243d281c681432e440e0884b17ba070405a80a103a606145af893111be076c5af893120264ae40c28b3083b710541a98ca116a5074e0e080b517ba193c08b8a7b170e074a050c0b503822f740ed81850142287a0edcbdd03b6212c08b89f912b629fa0edc64f022e25045c389ec816b07045ee81db033e2d7c498901325722dc442580b513bd076e5ee8b5f1262404c0ed930d1491076e5ee811713ea25040e9c84b156102d636384bb24ba54949a18347016a10a45ee88fb038e1c4485080a7184507060e08b90839f0d6c2fa41cb822e2a4a0e0c19f24222faa050cb5f126a4534499873d112224c480981d70c9e17cc34d86b702ca47d40c4891924da244c1ed8441087a054423a818b004a028443f8565019e001c43a419f822e2aba0c1c117128227da0bac77d252a14120a0c16b24b5048634d835c823b172c9f4411ba5320c0208bc02d0a65040eab0802d828200b4019cca9172100b60a0802d2d3a00cc0818429169e11c434681db0cfe0dcc4ca82a0820700b40a08103033212f4106969d0d1e00cc27582a1022e4d044bf940e822f12f40cc820d2d3a07740ed868f109632a44a48cb1088a0dec3f384e1108e59ac0f98b2b08ee0f42081c141033200b425e820d2d3a24ec5a781850a222f7205ac47726d500b608b84e7028200b40cc842d2c5a32a434d80b5286a1b344998891169e040c5ee865f0396057c6088b90820706145c840b5805a0504081805d022e0664216962d016a00cc65486c50d361b1c8cc8bdd10a2193c5af8931126624f446f90fd11221cf443e811b0542048410e835f053204740e08edb0dc617e4a594121821e0b141ee88ed162904760a0842d1f1206648cc962d006632a4362829919da55c41e481db033e20844138fc101d61a44372872120d23104b658120823709e48c7835f0dce419c7a6882512560be459489cb1629040e0a0802d085a06640e7865f17ba071c0af864d2c5a092c05a80331952040c743838722ca514c01d86e503060adc0ed820702360a7c39082f082371fac0f9811b1a32345c1848d2882371a6c36689330e7a180449890fd023a05d408f811b16e225341a781d7172905d67388e7b1a6a331208ed5c50a563a82081c0b5028200b421681992c5a00cc3638851047a0874081810f033205a410381dd1291040e0a08ca9033200b4019842d2c5a1b1c428823d043a239c0e383b102de547405a869b039e193436689331122057c08792e111da2c540eb8443020607ac08e85ef2dad045e0a08199005a10b4b1680b5041a03ac08b832b068605d402e812110f624dc34d94350d9904860908127018e174458e4175828200b42168199039e197c5ee81c702be193465481170686239c925868f03a619fc106962d016a00cc34d86c70d9a438c49987b7112221440f5882b018e05d458a8445225658e414e8f4d0dce53120bac27700a609248ab86e71e9a23da08bc141005a10b4275402d816a00cc08b8175005a138c1ea402d822e13a40a08117005a10a40ba93a3033242c4106804906f206fc0198ca915be579c7038e3b071a2b02016c141022e05d49d181992162083402483790d8a492c34487e3037e02d408786c7041a012485893a310a2387c0db802d27f61dfc49082f882eb045c272811709d202d423e8141033208340198ca902ea2b7c6908e751c9e047c755963d2ac505d605a811708fa050401986c724961a2408781990d8a05d424d833527dd126e3a486652b0505d69258689085232a40cc86c5125221443a481750cca240223ec0330f890f5646083d5054300cc5b841178542139c1508033028202d408b88c116e20f569028af8822f139c0cc8fed0e921b1c08b825515f1045e087874f0482470c3c7811685e35b2c89b42a1806605040cc86c524964e8c10690b10d120a84024833709d61f141788e5306f300c400a42f1816a043c1784337866e1d22150c2a1028206649d180b5021e00cc0e781c71fda197c3a48183007613ac3e28e5305e34d041a642a18282066410690b1274602d4087803319520bc402482a1005e0052178c1410066066427587c5016a46645ee8b5f1266224436388512496074c34d81c71fda057c3a490e303d61edc063921915f2394c1788b26866f48e4a008336816b050401980b501fe32a44df89bb09da279a0bad24b0d1219fc0cc83d50e9219942aa81c881ff02d49108033028232a40cc869b22122dc40ba842d2c5a5ab40468349259a50d432f88cf22ca514c442803b0dbe1b9c47582310fb6076c340820701fe2ec4365893121fa2fac1a7d0db172105d60a08199069e126c0ba812f123905d60a0834f011e1d2401988c1195202d45b8893f02ea0bbc130434f86f213a41bc8347028232a405a803316e2)))) (q (q (ReplayFast.packedGroup 6 0x1d241b28929076e0ee41d591972276193407a94f086f3007421385f70cba524c1a384270d8e214466e8379140a24a41c6c3b707720eac8cb957486f31974213892d0dbe1c1c1af83ad232d081e010814b0052109c3638865040e03ac3a48365068e109c428813d1016530c06d8929075632dc22e4207800e1004010869b0d8e4f3c43291311262057c809820686bf24b484c814e840f03ac00e85f7084e1974a49834703aa21440a2813d1016177406b80d11be60054695864925be0a0c1af83b9040d0d7e0ea913b232e0eac103c929040d091632b818910d24f3a014c1d5004200a40e7c489096e45640cfcae514a100a69a18028829b4c7c80b85ba81eb073c49840298042052c910880b1be6530c003838d068e008c0a6802906ca394c07a875f06f230aa07ad4eb090a12ac5884029868e202ca6180070bee00a402e813b00f2021400a8ee324021abc1af85c1142a121474f4029800e19749218029142a1214a7583d113fd00a632b818924d2091407a8028829b0d1c40594c3000e1d24496865d0dc21f4c0a7870702be3ecc159908124020a0c0a68485033d0e3601086c728fd0de637082b31f660b3422e435f8d36195c9e78931126a404c8a6835e848b075434d865703124f3c1229268833f067c55d436583aa1a6c50393cf1262404c8bd8ace86bf07540c4926d036a081c07ac40d01ea2daa184c2f706020aac3c042c5876211e430a42459262404c103c0f522f62b2a0e5c09f2365067e50a894f1621049688d82ab05520d84092819f077e0f040bd81730fa640e20cfd11b0552444c11282271fca0f620b0c5911892164a0a5c0210d8e0476a92885123e60d0c11e402197d2067c0b08b910396052c10381ab0fee11dc0ea80070bfa09142398b672a66334c58889bf004e129418480210239091610387f708ee07545a08b312a66334c2508193161a26ec3d680270611081e003865f189611dc0ea85f717d60b1410341d9885e29420e5c14b02c2072c5c886c708ee0754003811703b2081e5e28cd313bd0766214817922f23d248448e8d0e920764750825d03e7230472641eb81de18a20e5c1612452001a039c1790cbe01cc0ce84290bee1b0c3f684bb24ba3ff41b290a9048a532c49383c90fa6081a0b0c1eb1721052e5c88be9000e052c0b0865f03e505860f581171526045c55a81cb000e197c08b814b02c1072e0e5834f822e29f44ad89f682c305841a741cb97d2001c0e5865f02f242b40f98b90840f1b0c25d87ed182a49740398ffd0e62552429141f3a86a0d3a0e5c1f30396081c5188657031252020f9c1eb000e081c0a58477022e043c34d835f03e643c4499889112d6274c31083ba86bf045c0f9952f018e29ca15bc31f1d49081e910820717222fa4003865f0d5e17dc0cf814b069e19544e682c5056e0c221a7c4771272135c262430991e62cfa162c6c3033a49743f68cf321050ade23b91b924521edc2628ed10a1d081e1038b90854312ac5ac4207833e07ae25291f5149107a608b89f114ee454454141dd956e2e64abe8a5083b71b3449881db18ae43d45ac41db9526255c544414196aa484459b40078142212c5ee864f0d36001c3668931022e2abc3128bea814b004442240a197ba02840b590e306fa5772050cb4f17ba193c00381dd0d361b34498901311ca050405081db239602945b941db97ba193c00380a503b61a6c0f481dd814a07720f4c6cd1262404c472862516ed076e050814117ba1a6c32786c7058902960cf8141014202948e58b7103aa226c5ee40a5814a02840a086c70d362f7432786cd12661cf41508bdd0c9e060e34d86cd031624c2052c0a102821b1c34d811717ba193c36689330e7a0a840524141833e2e445ee864f0d3649ac00340a197ba193c00380a116be05040c18a1f0d362f74327800703aa2d7c498814112661cf415b81cfa0260d3a0c1c0a117ba193c0038b5f028240545184141926a453449988911262404c0ea8165031249b4b1289128143028408b8bdd028227b4b10926082832f7434d864f000e1b34499873d056e07740a081eb039e1b1ca3f8343040d0506448811703e605940f48a72814b112455940a197ba077408b81831525001e00389de804b1acc95d4007833e02845ee864f0d36001c012816b0d2a438c2408d350f6e4f04052884b100a033c0ed932f165a4d5c0138bcd02822ef20edcb1126ae009c5b3814116c9062e80981d503820c22067ca27265e2942052cbdd26362d7c498901303aa45ec5b9402583b6001c5ee819f16be24c480981d522f62cc2003cbdd033e028425980071096009434a84811a6a4f0452485a508463a3c2588b2c804b076c5a7400797ba076c05080070b4a09f421180a502d60092052c007084602842d28bdd033e076c32786c725d2438c428947f29c249741a495f50cd259cc5918b2a804b1f640af8f490cd257743a48e991c8a365c761400797ba067c5af89330e7a001c34a86031a6a4f02003c3cb17ba067c5af8935229a24cc498901303b6028421d864f06be4ba48718b530d361cf43278601004a224442e81d50be61adc3dc8815090a287c439818924da1594052818b019e001c43a435f83b613445ee435d99a22a221adca0711a6289a1a7d17b144d0c268bd8b7485eb45ec4df42c5a1c20a862148361096632b488b91132642) (ReplayFast.packedGroup 6 0xbac2cc444588b61164ad986910aea0c040188099045e00443718376885700a410384350cc6037406a842b22020722215c029040e10d433186ab0dae473406a842b103e1f642c3857701ba1afc04c8011169e111422e82f91b5a0dda222c2e9074a116c22c963088830cd44ed44339f1a52b220ac24304821b9c0088376881f261c4c884ad0add0f762558f2e877712c44cc4275a10e12b446b92c482eb064c2b49166805300a4428410d890602e2033c3b707720eac8cb913a805312dc405849b040e00a465489d72c6a43cc9048435075e0eb41d5836900ce113423c4067840e00a4026911d0c7a43cc654843513ae0eac1d6880b096e1f14b6393c703be13a43618c9500ce036c70f4067805244740d186470c7a18dc8798207195210d44eb83ab075a202c25b87c52d8e4f1c8ae81df09d2126c08385ab122a05d42488929009b045c5794029840e00a420d94e109d2108c0a784450fda202c25b806717c20434a238c43009a0f7c09e8b9f08ba0ba48758b4e821b10040d0810d04ea24a4a5e82e9006e036ca5d8fb309ba55d213ac69b03db017455782451491043624d81ed07121abc06d8275125204f4821810d115a2e7c77a861684eb0c2413a43898bd216fc0c242758d5e036c13a4309805e137213ace1f20861e9430b41ed8cba069c4949043278a188c1ff83fb248e44ba0d3c08500f23f9400a836d07fd019e20082070052106c21181a129c213a425b814f088a019a0d0caf314c62b0c5208a0680cf53843f686c30342310c02b804d07be2e7ca4380671a3e344468d8389169d0686a7087ed1016126c36184c50cba07b413a92b7034e0f840d0919727e6109213ac65d0bee17b426890430a963ff4a1e41ed8cba1fb436186af215a122c13a8414829f2f743ec8181000e0c22014c14f040e2f840f68435155e00a45f441ed840e12dc40594c317c2130426b83bb0bee053c274849b0d86197c214802707b224a40df8081037a0f740f692310cf61a4c207883f0c9640fc2d4814301822abc0ea8b4f286a57244998891088207ba207d2df0c8a50ca0f6c5f70d5e07b21eec92900ea02048c590591f221ec49ef85e90b7e2ff21c6c00715e50c265f292fb1695053e10384d7077613a425b880b0936530c260840f07ba10d42629535071a54d432e8929084a4ebc8cb8309075e0eb40a743dd840e0eec27484b71016126c32f842908660f7226bc00717c10f6632f83d88867197c40586c30d5e189c1c8843303c206fc20ac50b1251103e10384c1096e202ca618be1000e0eec2748415107e126c2078435098a54d42f6838d09a3197421283db1f66151c28c8ffa898b027403393ef1a4a096468a440f840e0eec27484b70d86197c214839107bb0f741ecc40f07b1126e007800b26650e461c8849b12524bac1ec44c194c61e64567449b8722197c2fb81bf1fe614ba20ac109040e12dc40594c309d237721eec425082a0f721ddc7490cba0eea248c6470c6e4904b3f84f90a8d05d6b1a82a9125a05d43a9447dabe2098e464826504c6349223cc4b7223a4f1cb638637034618542488118889b58d415583472d8a4474b63879d0c6e068c36f913d20c20c22224c0630489111640584b706be24b43848cb926b613721ddc4b724720d7c4969479232e1c1a1aec65d0879081e22484e506ba4f9c2138207109a110a103c35d27ce109c10384450171081e1dd835d10164f9c210840115522f940ef95fd0906081a1ddc3bb0893213c1ae8be0888b120c5f243bb86ba4f9c21383bb088702e4220c48317d10eee1ae842d27ce1084200884d07762f944af8b6e8777289452384830c1d0d7621693e708421004220835d244210b49f384210802008c52083ba8883045c4fb9361269510be7068ea703ce364a1aec42d27ce1084217811706ba43c44fb435d822e24d48a689f50cae0d7221ed3dd20a24f6a217c84b085a10840c1c1830cae2922212d50107d1105635791971f6641ec154800d01c2046c3858308881f410cb0492eb0c22003483d919687bb197c357919707b618540bb8fab26fe046a1edc3db0a0e00e418443db81c2046c386830887b3197c82180e30c2a465c0bb8dad1f5503d67d9865f01c644ec821803d25520bdc07a82f886f3001c0e786c70cbe17dc428836f833a1b0c3f6908324b90a0e58d81c283d70dbca4641cf8042488425b8cc3039d06860d094fa839f0084910880b096e01cc3638379004651fc9a083d5173e137401d802f001a07ac0e794c31ca612ac91c892d0e0a285c1bb8eec83d753846218e53199a455c4dd94e10fda001c3a4892d0506197495b85170a92061c2de81ea87ab12dc1ea82e307322d3a1eac39d169d0de60109221096e5952171c2e320610b167e681790cbe46e41e483c30cfa08941628fef29f501ce0cf80212442001c039837886bf1d2449686df06bd0bd62558b68833f052c01082f5033d0eee2558a2683174f3c498865703150bd6014814b039f075434d93cf10ca24c480980ef05e903d62c68b1a8053075401081cf0052052c01080f50d36100402e8245033f067c1bcc02306cb12ac5b841859d72394412c8e7881eb00840a580290802109c07a8185142a067c242880b2986081e2eb840f121d06160ea869b279e24c4809818481eb00840ea814b0052109c0038347040e067c40583792986)) (q (ReplayFast.packedGroup 6 0x197c180882b2a0214d483e90ad014a413a048c00500cf213c26b40298ace02e2002c005040e2be2002c4e9000a00a488e81a30c6e4c640759209096a081c87989ab195210d404c806701462f64830915524560894180880312520174042809080cf02640028ca9005243cc10384b5086a44740d1863713564c6442681df0226019c5ee8bef078a194c1734099800a32a401490f3040e12d421a911d034618dc90489ab013241848aa922b044a0c044018929005e387a04cc099000a43cc08a827516e1019e3548066822b00a400284b5040e43cc4d5884d13ce48145ba4099800a32a401490f3040e12d44d5884d022a2f6404c4115822a00a400284b5223a061c10390f3135621346548401081e0cd41b38a2680cf1afc03381c30265044ea3391cd0232580422e83ad022504560148005109a32a452640058052081c002884d02ea028c5ee8401039204545328b03122104565ee8401022a516c20d829883932bfc05181c90836108c12b89fc83931b1c5038429021a11120bac1750052001442680a317ba10040e4841b05320c345f7429983562f7412b8b5505d229f20e4c029000a028c5ee8175109a10040e48299061b0ba4558429996ee0a6455c41c983920ba4183c27515110ba6258891083932adc48884ab16e905d60148005014605d420d8423149e095c50f4175955e2fa41038029000a21340ea80a317ba10040ba842914a24de41ad417580520d1c42680a30d7e081c20084350fb2009c331874903922d540ba8b308393120c3df92fb19de3d9c7cc81bf292609641388d48800b00a410380050836108c42681c9140e298c57f8ac3250621c20e4c00503920ba41838ab5000a07241748307083629f4014884d08361b1c2418086860f106c1838b5302c6434c4868886860f0754183841b169d0c1e35384830f850ba600289e5083600a442682e885eb12c443889b885d31b1c05c8483137107262748029000a12cc20d8423109a072212bcbdd03024bf20cdc19b010d072636380b90ace066c19a81bd096239d20dec9ed090627e20cdc9850906263a08ac91114c503262bf8580813325cc5b8400589ca001204ad4931bb9013e0848ddc800b13a400284290052081c426804f075a0edc8cb845d0552025404c81151252516c73a80c91c9d0456121824120ba1cbc6eb80571ffd02663a491cd1f522bba04ac3b7085200a41039241005e47343308095084a375a027c029109a00142148207009e0264a2d8e7528b60324727874f23863ac418a8de4819334841878eb10f361e7c82090a3232502660278029109a001421482070192090c12091c320ba1cbc02b8fff17ba04541d5845d05d205a404c41158486090402b905d0e5e3ffc05380090dbe470c5ff811502d244448e6850d08f904564c6816504c637e2064c04f0052001410381130192196c842881f00ce0ebc1ed82a908b903261038029000a013c089884d08522f7408a83ab25821174174819b118a05a408485db0e921be455780c909620bd20cdc98d02ca37fc68882571bf5045649488030e92046c18090c30989044e8e686ab0e9224a41dc83ab044a089c842868b08ba143417582e90b31013e1038005085200a442688c11f1a52b4920804f28b6393c73a830d1bc9013e7c694ad1182013c1d5868b091502665b8898b0113278413a89e2809f3e348e693af1182387a002c4e9011200a41038435109a1b1c0898099009e0014743824109a23ea40b4844d13b21f6424880b909062ad41ee89c0800b013c1038029086a044c04c87d9109a022433186c7000a35a40e4945b089a11140cd8197118a005406080370072218c91c854d12a5013e1038029086a044c04c884d0cc606fc0de8005009d0266044866307b21aa4212404fa8b602249d794ad17ba1f642228115208600c41178d9f0dc61e6c23c8fd7014a02641bb804f0d1616ea08ac7d928b60c041d2937f28c23b842fd80a50fe2367c91b84788113078c08a4005822600a410384350cc61afc0448dc329260c1c1ec86a90f16207c1f4800512510c1e10384350052198c04481c903361344089884d060e05a42174307886a198c0e4819703361afc6e19493060e1d2449482e9006e147a268c0fd02090c1e21a86630392066c35f8dc3292635a4a4f84d1006e0c1a268c9291006046c262c0390bb60fc2248c7d913b2265c1ee89b68113044c01480890f161c0429d881e8113081c21a81bd022600a442686630d7e1f640448e21117a2d3c05283a5006208bc00a86df0dc6013c3f883771fe61a0c215c68908c10e9618083a526fe0dda044c207086a06f44608113005221343da808920b204549d78015223e17ec7c8845b085652b433d848b9faa0fc223cc48302d62ad43b78ddb1ae110be3ec842e88571afc670906a822b004c47741138052081c21a884d0cc61b1ca3381090856113408981bf022a2bfc2418ac0889b26b408689a2888b2af452a8ac7245a2b12215c029040e47343a486ab086a198ca33884d0d7e044c0dd81bf085624a4121824120ba1cbc7ff8e86885710d428594a70dbe1b8c3f887fc822700a410384350cc61aac36b842b088a0f64089881e888b10ac0148207086a198ca3381090fb211140b4842f93b210ba222c7d90052081c21a86630d561b5c8e686bf169e1114872911e888b111434583a52086) (q (ReplayFast.packedGroup 6 0x9c47204011800a081c008804f084610a442784e507b20e32027c4e50022001400b8207004e1d244278423085232a400e8347100a212c40982b92c7e516c1558827104a0c0406b80db0a7e0e342fb865f0f8e1f3476e904f0c2206ec19e8685012a53ec375852100b6192c07c812d0e5216fc7cf8fa31ace3e743778fa080231394002884f084610a4103801107b2135a008c01d000a005c1a38825104e108c42780270852081c18080db00ae1d3c12091c320ba1054008804f086d015e3a489291dba135a00ec4e5003901562da85b70a3a429a00ec005040e1004427801d21e6106c21181a1003a106c002805507be044a02ac01d0846106c0028017068e20149ab820700ae1ac421e8fd30c6a18dc32e83ff0e920db402a817d00760c244944055aaea015430b4057803a108c20d801721e600141a3884f08022f740c08007148a059455489111bf60c2c6ff405180f2021424d8fe5034e53ec82c83e302b9007600b8347000a20149ab80511be600740ef96c5278e118c23080bd01f60eacb6d906110520c0200ec005100a01446f98429002e0d1c427849b26ae212c10380910d6246a403e8f3f00ae516c00e817b00ba04f40a380eb0b7a2f8407c8bf714ce295c52e859f14bd01760af877b0d62100402e809921ae1934052809f140d0296501828514c1007640291a90d6217dc00e93572aea230c30b83c705ee59d422c813d028e169c348407da2060bb41d6845c80af00140288805012246a43bd86b10852007400b8347109e126c9ab884b040e100402b845d05da0bac1e3815f00fa017404c90d70c9a2f84557869b019e027e34d8af0813301e48d9407d8bee04f40a389290e9248e4a0085410395015e35883ab075a230c30b874900ab59d44944051800a005c1a3884f040e10d4013804509ad013e3458c74808b20149ab86b101c6184c7e986a3007b00f4237401789d20014427804508520014402884b040e100400b804f0fa20ebc9e48114809f1394002880526ae005c022884b040e10ec15c804d083610a41be88130802133ca2d8eb31d36045424386b111d222ac8318e3b076e55d200bc045002e00143e884d6802f1394002880526ae011420d8429040e01440ef8461002e013c8d44017808a0014402805103be11841d583ad0836081c4d58bdd100a077c2319357102610ec00b82ed1c3d005e1be82b9099e0c0408d8039002e1fe4af8848711d222ac10d86fb0dfe3b1a028c005100a126c9ab8045083610a400e884b040e135c8d4804f0d16117417582ed078e46cc02882430e9e23045ff91c300ae1cbc8db907f04c6521c2df8e3e80a317dcac9865d0a365a3c02894ad014a027a028d59313be05a429d85b507e1013e35883ad0756230c30b91032b260644237404589d201442118005040e100442790f3034201f41038005104a4e7c155884b00a243cc4278423104e1edc40284b3093610040278055218602642fb87cd0f8e1bac3f780dd07ce0f7cad6946b0e621a2c230907f0b761a148418c970c0e02742df8ebd1d72379c73c8eb5008a348a06ec0dd2c1200c4a7f87490be24fbc0c286a50881037618095930cba540204ccbdd0302001c04c816b088237fa027c07d040e0014412939f0556212c02890f3104e213c2598423100a013c3e687c70dd603841ef95bf2b5a1cc411f868b08c216ec82c80dd2d9d03863e3939f05561f3437587ef100a126c07a846107fe078431b8fe527e6038207ac7c7273e0aac402836d08b2189c3cf80e11dea582439940e18602564c06e817d2159013e21190f30f6e12cc2008bdd0302001c0278099943629e2027c09907be013a04cc68b21d6410ca5d8598809f1ebc80587db2b261e6cac4804e80fb0014402935700a2108c259884b040e100442790f30132430c957817d00fa0454358843d0cba185c9848fd280fb014487980992186081c002880526ae12cc24d80e1223e134402994ad109e108c03e86b101ea3f4a03ec005100a0144259849b01c2108c03e8007271203f204cc05121e600144278423040e100404c81a0822b2f740038a6114062bdc4884099800a014425980990227465c22e8fd305d632645a74109800e2d2204cc005109e014421184b31096081c1f083df013219e433d86b11f66001c6ee879f0f36429c820872b09b616d4333854301f90266402935710963f4c3bd80f508c61a3404c843d0c6619743a485f10b6a0e2204cc0071bba32e404c822f006203f622093ee81eb0bac176959306ba01f60c08e1e80a313a402840559dea046a028c20715f2081c0288ca908690146103807d01fa470c00284d1021252b402a80510d82212c272884f086a135c2fb865f07b2192c052c46d125101f6272807c81330bdc17c9111074648fc4944095882a10aca49407d800a20141038435109e01f422e849d0f5e03d426b407d800a081c21a884f1096201404a945d0e9e1e7c829879b0e52429c820872b0132465c34584610b6a078403e87db0cbe0f641c880a502620c0203ec80526ae3f4c17585f100fa24a204cd5b306ee00340cb822f0c9607144944095840e0014402809908c210d404a8090814b197c402877b0efe2094309968f037606fc0bb90d11a5653ea04ac6890d0a197c04a4099840e105421a8005100a126c04883d9013220943099479037e48e449440998d62) (ReplayFast.packedGroup 6 0x2660108af480f3017403c8b7103aa198c35f81f5109a13349c092511d3631a4452949313020d5c8b38234812b13ac42684cc80f30174002802117162dbc4ee8be504661a9c23b896f02be07cc0e3405d800a01742fb865f00f206749148195233616b496e836f2682214435f86a9012a142c7458e528123267c241899681072ae42418a8080f3020c02e8ca9000a024403c934114ca51fc04c86c7021a295203cc08300ba197c2fb800510a21afc04a9493014a139c03c8e52814b1aa432f809904c202d426a409180ba0014048934109d651fc41a80998cbe05e40d48067215a25b204ac6a90f16197c04a4091800a017404180910cbe17dc42886bf0f161aa4a4984e700f2394c04ad2390e92151429c870721121f5c89740918cbe17dca3f86bf29262dc490283508107017400284b71016017ca6184eb268201e4729835f0e9205c40bb848e80f30b8c16283d880bb001402e8f7f0b5a01e442888d10b62327c1b6944c80f33dfca70925d188e310c74381c680bb32a4557805d17d60a4c5f4405d909a0172030c80b20b2118a02fc4b71016126a02ec0070f322dba028c00528fd00760038aaa80232fac57f8a63245a2b3a002c051003a238c051842d27ce109c21080050802004402e81170129017604a805d12b6017c47093be80bf27bc908884b145501760308a308023001400e842127ce014447180a3049601740108427002201e404384bd00bd01e65c58b6f02da2aa202fc05f01ae4ff2030ca4103d1017e1a393fd2746002410f8083271e0d1200ecaf900a200740518bdd00c2017c4278079109a106c1a384e517d205945f58b710fee11dc25181f1076e389a03cc429149101a62f38e3525b5017e030801d0d8e213c426805f17d1018600e800500c210a420d8a3116b201a44278b9680d30014426827517310186028801d01462f740028061109e028c5cb8257166d01860028027109e21345cb81d1166e573c5bf401d803a2bcc00e8061000a2f9c5c580690852106c5b7937712aa2912034c08708e22d2a00ec06100a2043c00280ff003a2b6c33b8a62803b001c0288061003a043c07f8005080201e4034841b01220d3c90881d881232cdc5498a41146101a62008435010a02449ba8069156e0c144fb4069a572227c8a68a490cae451c0da815f00d2230c5da408597322a4c518866b16b101e608780ff000a10042148423004e01e4042809196ea48445444085810a29f44708ab6810b12840a084710bad01e65cc8a9316fe32ec5ac40619096007202fc4770171015e24f84a5150d014602f884f00be01e402f884f00a2015c002840115b60184042841b15a211dc56f85d6810b015c02f800515b60184048405180be213c02f805100f34f9c21386c7000a213404286c70172120c5cb405180be213c02b807900c22bfc200847700a22c02048c6c7010e11dc2388ac480f3015c0028ada80c3213402fc00500be01e40488421084e4f9c04c87e900c22d5a04cc09127ce109c03c805f000a10049da809580c22e2a048c07900be015c048809508362b3a04ac0050802212c04a8ad7010a2afa04ac1ab022e0682048c0790356017c02b800508020f2c21a809115e6063408b80070d36195c36493b10d9a057c49888c320262b5495c8a5a812326944d381170682264a03cc05700f2109c2148a0680f3001402f8401012210849f3842d012a289c08b8a3100f227da04ac06114590246002805700be024404a8a0308462b3204ac095022e02644258423013f282c90889e88133295c908884b15a50256564842314010246002805715b62bcc20081171586298c03cc47100f10186238884b010d017e02b80050572008402f842715e5017e010805d0802024421093e716de058c008818d13ba2e2c5f2940b03ae1a9c3fb922f269a242444788930c361864030805f11be0544466885308960ea41d380a90f7a0862048c02115e5017602e802114890176010842d15e5015e02e884f0122106c214805d000a100404a80991722027c0528b6f00c6015c86d864d07ca25ec35887d1229a488c89d40a58836001408b869b0cae076a04fc9dd022e48444ce4099885228c45228117242227da04ac05d0122212c214840114a2279c0318be7022e1a6c1228ab2812301744278091000a100407b8423012a2fac04c8471169d02660439211069d02565188b37138e2e2c0b18063013d0246425805d89d20172042c471010d017602e8be880af015c86d40798942175a033c2250016196c35481f908490176033801d0d8e001402e841b00f211dc04340798d8e01e405c405d80ce0074002807d0852017423b8b7108020cfa02ec4e508022d644e3824b00ba2a4c3e2920480bb0754150805c80fb1b1c05c847700f3120c59a4067909a007202ed251113e453451888830c3e234a02bcfdd12f5014625185d6803b001400bc02117c100460088b8d08e22d32008c48308ee2cca002c401040e015c20d90f3000a213c00b80110341005e00e80050802005c3db801100ae43cc20d805d0f9a1f1c2598347100a081c4128be100a252ec77a8031027a03ac5248865155d01469cf82ab08020c0406b84dd00a21a6c0f6804e80a3126c3a490990e4a51ac83780511fca2fec64b405d97ba001c522919f1551015e0088207086a007400287d100cd013e46482631a26))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa04bc5d50ae101fe557801100fe02264278be080ff022403f8beb012348445c8407f812e00140088089012212cc402807f09362fac0fa80ef096237947479503295a393c12d8d20812f004400280910112279c003921124de12c435889c7131a12cc2d68f7f032a466c32f8e8f1d360d0c4dd850b252d0246008884f13be02245b881d517d62f843f2869d23c63354091878d178a50d4ac48bd08113212c00840838db62ecc2e68bc080ff0014108407d96de03745f24067843a07ec04b80ff2819012e363884d017100460088be8805f02845a64011802203ec10e80050686033c025802f0cb617dc35f806701ee0cbc04884b301061e2c8e6807d24fa3f94a59407d819e213401786a90bee1afc008834301ee035406482f726b231ac22b85ea805f00441a1804b01f63bbc03f801101f6087403e804b019e0d0c00284eb005e51246208b6325b2375c8e69285290500be1e483c1224e0fbc1f683eb005e3c7203fc0cf109a01f40258c9f02be02945c8407d817a012e00280cf00fe01f4008821d0112020c32d85f70d7e0d0c03380f7065e044c3c591cd11320c74a59804b2509044e2fb821d000a0efc67690ad02b252cc18e40838cb6020a044c01100fa087403f80cf068600140fd8097281a47348028089002208741a18005254e4dfc96c8f4c821f384c77e85ff1e09041e776912b125d03de354865b021e002c212407d819e213403f807c812f50343a194c527d501fe06780f701f6004410e8343000a041c03f865b0d52019c18e82910e461c9c04b829680ff004410e8343000a044c4d8807f03664a145b1947c822708748028dd713a9041e008821d068619840838067239a043e35486bf02660a0c1f441078022022e10e8343000a041c4d8808b281a029e36f80a7224e2d72083c21d000a0d0c42680ffa00a375c8b2873f0cc21afc29b808b224e05fc20187ab02a6192a07ec92f169d03ee067884d01f503de00880050686033c331807b109a03dc07dc6c70172120c5a740f7843a3f34a8e91650126005415482f905ee4834a319461281901ee03d929281eb12b41dd40e1938612ac4d040cf819e005a06ecaa908e62e2a067c0110686014205ec011068600142d640a98792055c1e04091800a330a044c0090ce9020e0bc883080c71ddc6ab405f8b4223c202ec3b12275015e32f85f706dd013602b8a8f00ae12ac5ab402996e6120c598401195f20134008805d000a017c35f802921e612e40d2910d221e13ac10690b10d121a3419580eb011218d43f086d7273616f41fa8353012202a40418063024e21dc87e91af1721020e5278083146102a6b1e85bd01d62944031812710ee2fbc5cc88df08ee4b9c75283251c9902464f389e5138e020e253856b235d00a602f804d00ba00a44ef80831496024455a4083810602a40488a91066a033a054c33513ea12c44da8ee88107020c55c809114a5020e0418ab301230624031833501de49b444f88a1229a21ec0d880bd024d020e4fd8a33066a129405440298022001402f86c7009a017425980f7017202440148083149e037455a40838906020c53e80dd80c60382041c483143900a605c80290106018c5aa841301ba03bc6f0409180be1b1c026805d002203dc05c80f50336024417a89e481ef001425981eb024a47c488b9329014e368a07ac04d13cd038625880ef1a4210cc6f240898d7e0ff4a23805312a2420c083851d0daa16ca02fc851009b0014008828d09762134026802117162aa45f284771c55013600280110976213402e828d0b5a08f4026805f00c602242098a7d16a60de45a540899016001468e830907a9017e00289dd133a0de44f2404d80ba2134522805d002212ec002828d109a0134a70933906da08f4405805f0b5a0f545cf817d06120414621803500761e9c72981bd199a0de48ab8a20809b00144c4898f06f2260a008c04d011200445678005268213ac426848916022bfc1ca86a7258a25e4448918512d62b641518ac0802302249a0804d000a13ac42684b5002102260448b70819f129c054c4771dd1022607080cf000a02a404440e180ba292206ece8d1a3a512c338802f1b06079c70140cf909a013203cc4770e69013603c934100a2013404c40a98466225a03cc07900422dbc03c805d004200145c58a4517ca103423b8e8c80f301e44284095949e27dc0cf8a4480f3001402e8079022e2dbc4ee8233112e291203cc005096e202ca61805d0046025403c8b72812b017404a8b6f000a073c544409580ba008c00284b71016530c03cc4ab0466392c20689f680bb2be403c805d000a025464f815f015212e425d8b9117d202960528963155d02a664f88d10cc61afc0ce884d26462e445f4815f08ee02942538f7919ce3a2c1fa8f2508161fea052c4770d4e2adc4b789e6812b017400b407995f22dc402e8079014a02540cc8663109a1afc05488b904662e44067847717d1033e0028ca51e3e0cdc793826f09ce3c5a04acab5019e001404a40cf952611dc5448663000a1afc4268ab7197e0e0c7bc8ce7079e11ea05ed56717b902a60029322812b139c04a40a580f20174052804d2659029602e802116de0174010807915522f945c581d70fee11dc3538005093e08cc1aa8b4b08fe12f45f390db12f222448c2896b09ce0a8a03cc05d000a07d403c9341012a) (ReplayFast.packedGroup 6 0x108c0ca865f033a17dc27592dd21fe03e403d827f20b20ff400a84630c820ab485c40f9884603de259807081eb0cec4f04029902600a405040f1800a45d2077c3311dd103b625987d929c20e3c00290bf24ba0db4396846303c603b4a01933f1ee903b69c5905701f9038e05a82cd28bd038621085ac807b457c045867d0079024622e8fb306da024206ec71f121d036e16c8d8481af116498f85d281ab367484e892a81a3116c22c88a8805300b4409814b005103260648c44819f505caf495de8193301cb3c40bd920a24aa05ad0212d7102ae002891a80ef0db425984c90692001435780771236457c048c3fb012101dea6280a716c2528c03b40a78eae210204bd0f1142902568788a4881234fdcb5a408989660d24002808910a20e3ca70891b22be022c01ed19707f618540b384dc805300f401483490842204c2d680208117457c37a4029800a00a459340898f0e1abc270952d27c254f49ee93db0dd63fd40f0875d08cd00a60148485102600842598699000a1b1c044890f10a20e3c045864d0cba53c43a489331d42224455781d503de0b645fc8f291d45022e32c8e3905a20b4c6c28ea30f0e13842c793e1087902260148485102600842598699000a074ca7080890c9a166ca78872d1266000c448896b103a19cc0f780c10ffe500c2b04089800a196424288131d1a38e404580890f0e59e475190ab01d9022e3a48ea1169e09a41cd9253140d022689c92ed28b2534c04b879c807b00f4042c005164d01fe3a4809d009d00f63638813007a04740104071800a0fda022d67328421ffa01ec1d309761b1c4098021090a00f4210804500e2166c13b947e80e300148af842104961b1c0108023071e1b0c249947f1d3a361413b954d196a031c06684191c9a3a8468f8071030e195c4ce832324d1011601e8421090a204c0e984bb071e577c0228b4f00fb455c3048398808b1b0c2fb8005092638e43ff8d850ec60b7c7c08ea30d5e1e1a01ec48503a612ec1c795df0d86001401e890f008a38e48af84fd2806508c30b8ea30d5e0b02022c5f705a20b4c6c28ea301ca16342c794d32836185a01ec81300421b1c002834d28fd00a60e984bb24ba17dc32f8c150e62108c0ce95ca804f05dca714011833a2f6c1fa40058052213c5f08011068e001403e8651155e00a4013807d007a0244003916d00220d1c00286511096077201ec029007a009c022407d804e00f40148007022e1a6c022916d109601f40ed8085241e195c4fb407d800e212c8b68117156e2dd452883411731011608b804500df283c59b404590962d52013c03d000a001c01384b3024a2d3a013c029008a009c425806f1492195c0e08aae80df1a6c55b818b14a1011600880050861009e0148011068e00142758027000e1ac48b6865f008a181441287c700de01fc91881712a96022400a403d86fa045c01e808b00fa0d3c549408b807a045c0088347000a01f44fb90f1126a453448385ad151101f601e807d24de2922044c1e305523bc203ec029109600f408b8011068e0014275848900f32adc8fa8a50807b00a400386b1022e0df40088347000a197c275884b004e01f40458079012a00f407188250111025632f8011000a45c491840798cbe035c918817100f1022e008800510960d1c275865f0d62036c3bf80898602022467984cc80fb00440148005004e0d1c003865f0d620df4022882500fe01bc918817100f20bf415488ea80f30344475406f802200141a384eb01b6543c03782fd0b8e0814b56406f81b61dfca4580b50601019e35780e280532fa40028011068e00a4b2a84b5097a01bc03e80a317ba2f6424484b90d3e01e40338a4901161fd404a820f12f2222a04acb5904ea2b6a045c011000a00a4b2a84bd17d501e600280110052595425a84bd00f201ba03ec0f11196066433191c119d20234055812928e501e6363804b021a247a037c011000a00a4b2a84bd10a1014634d8c0e805300a40088347000a0144037807d0116028c2758bdd09122fa4557807914920594064407994a201e45cc408b804200441a38005012a2e2c5f28aa917ce315c95684a90d4e223c4b4889d230a0a8a03ec051002201f45ee80a310a101f60378051005200441a3800510a213ac2d6848900fa022c55a8a4f16e60c4c57f408b95f2022c053830713ed029e524831316e101a63a5867b00d1022e55b8a5116ea0c4c580406f80a200a40088347000a009c42880a328762f7419c850900de02f464f815f17d2029c0648a9309a6022a064c963172102f65f4818f155e14240538749017a11dc5da8bc509de3e4c7ae951f1ef502f68a58b58814f2f345de8b9909de022e23b8e9c80df004400288510cc61814a1d834709d6122420880271f9a416400a906105520bdc17e822728c23fdc3c083b10eb650dc05f818701d603e455781d503fe228448b806e80fb00441a38005014608744a5808b014e50349409127200901460288017909a005a028c84d00a100a60088347000a01f4363884d09d602f45aa8b5314fa07540438477166e12cc8a58028817b01f442686c7088501f60088347000a21449b2805100fa00845a5407d80a2008403e405180220d1c028408381061a944ed40b9800e2772052c0f501c1022632f904327e64bac071407fa7e64db4180401180fe0224008407f805a)) (q (ReplayFast.packedGroup 6 0xb44258029000a01e435880270122014423a806e80a31f4435885f718ce39cc2b08e5f10460aec15f8e391b0a0884abd91030166235483b402780ba01f4739807f004e014203fd091101901f623a855d23ea29da028c82b0fe657a4028856108ea29da02ec481004e0e748ab886729461582008c02d005201f4008805d091201bc9088aae80df28bc8fa8a9280bb00a401e805700ee001c016807d0d6217dc00284eb00de1f44194809100fe09dc1fa859b00b901fe1e496792ce601fc411941b28410246af4846880ff59e43ff8823283501be358806f022612048ab802798ce209415385608023001c32f803d22da1ac40ce80270052015c016807700fa560403f84eb04fe004203fc007000a25d48b684e700de13fc06a407d807a212c0168077005201f403f89e703aa1a6c0638091170217440fb40918d36242a03fc9a1152e1b3c550407d807a212c016869b00ee015c014807d1266224403f89a118022a5a03fc029007a015c03b884b00fa24cc448800713ce075434d80c7180220bca289579167101f642590f1269e294203bc02d007a0014425802900f9015e016803d00ee212c014800500ae1224070807f145e11d404f832d1dd101fe34d90f123ea24cc4488a93000a075c23a8ee903de0b4415f8e391832397a02bc03d109600a4002805700fb01f458b40718d6217dc9c5892b1626034c41288230af6131c8814057807a01c403b80070d62212c014800509d6015c3e880e30792057c048809500fe24cc06688911f72514454940918d62038c3e883c902f6057c0548329100244e404880c92ce6208c3ba87791e6240e455792e90622195c2de85c50a3a157a048d5e912cd01fe04a893120262362038c077007a001c4258029000a015c03884e701c21f44358807f18320b34001966523ce1de47518089ad520af44b0407f8fa21ac42fb8215079205ec06a88230bd6506c9c5407d924a2cb203bc03d000e00a48b68057872a2d3a01ec021005300a400286c7096600f403e884b23e653844058b2b00ae108c21084e915fe01fc06e807709c24f845ee802f030203b203bc4e9000a03743c3952d21361abc0278309014d015e03e94e1000a00a44258b2b101647cc01e90f309661b1c02b834901424b2c04486370c9a1974a2f80770f0e246c8af809101ae1a4c366893311222cac5a88481156a125452740a180fa212c050405780fa212c0508005005201f442591f30966015c57f80f120421e8404840f1800a2cac0338b5280fb00f4259807d08420d2427540e1942a29cc9378b2c80fb12cc910800500fa038420d8f7f195a446c88b9321016a47ec3e7902d0459038603e84b324420014a1194031fa61e847d9407da44201f420d8361077e0f040af87b70fa2438c5ee407d800a03c458680f100fa108c00280e081db30f487583e107c60f7c10980ed18aa14c4af840f180fa108c87980aa81db084c7198e4104b238ba06ec4e901ba034606882cf05ba39f2068ce3305ae390a055cb4f08021b1c03381a080fb001c05590f3000a01f406880e181f62aea068cb0f14d249bc506407da44202ac5a784810d62455c412837f073201f4163836d26da05f2055c007244212cc01e84eb033a201400285f70cbe1ac4a1786052b0204d482c8463263e1a445938855012f20948ab8b4e80ff0bbc114940321aa00dc7ba813d1ed64fbc37c82d500d70b6475140678902084c71c403d896600a4002807f109647cc033806b08420284070809704ee166c01e409781420014595828b16a21204068406b80fe03c403380291096001459591f315fe03dc20084e90d36025c24080f51ce5019e03f80291096001459594e123e6108c92e80ed01e6019c6238277038e4b74b3c865f070e405a033c02900fe212ca7080f101e6001459580ed24ba12cc211819d2b9a202c8f980ab22be478413c81ab0052001459586c3000e2d442fb865f0926019c30a8481182a16bc0af949900d503ce002878729a61d5c3c1870d00ce0282076c423000a47cc4258057069a03b203fc4b300fe106c1b0911b000a445c8f884eb0f6e40bc1df815f21c62f74199834c812f26f4510844914fd01ae0fe8dcd1a16374c0358d6e80ff045c00384b30052001436380f900fe2cac04b893101fe1084275810501e6044e45782770b3503ce595807d22ae20940794105935e2c3c3128a6881e72cac40286b1087a1f341258ed30bfa0e645cf8b610c1a13741848035020a03cc0898e371d2e3a446c1856d09e9044e1cc860d049617dc2fe81130a4a045414e87410e9a13cc1c98e3d1c8612fc6bc4115850208ec91a883305fd03ce0798c36822756742f880831f0a3a7a07fc00515762c3407dc117142a0e5c539407f81f212cc002922101f61004210834d000a001c358873901fe197408b86c700fe0682086cd7f1b0a0b3c6bc40ff8d62201432c843d187a209433740fb800e488476986b1100a12cc36380f90bee001427580f701f618c431b865d28be166c264827701ae59e44038fbf101e17c40418c5881f71ac440286c70bee22bc21e88252cf2320498f90b909263aa41568763058e116424083f5235609fc11c82810e2e053482c96cf20fe153c0418b41240e26e2068cc670bee455c1cc8e3916c2182c1c092911d0a03443ff40278cbe009a07cc00724421ac400288050966) (q (ReplayFast.packedGroup 6 0x42240e3816f00ce1d243c88665231a4c0c31e864700fa3034031806f1ee234cc1278d4080df092ca548005164e01d4133825b1b2a0b841648ed500de3b2203ac24b29520014593807505b60b841648d3900de34b203acd03049e3412031c24b000a2c9c03180f700f201d4684407d827227ac67f40798496001459380f700ea366c1288da680eb52a40028b2705b60b2477b8ed900df411c43c913280cf0154214804d000a2c9c037806700ea01e41358e3680f334c46ab82c305b60b746a58d091892357203ac06700de013413982691a25019e037802709ce013402a8429038e4afc12580050762019c49d83f5155e01d4139825d1a7a350c1e68b7080eb0fd403a825f1ab235541e98b7080eb0d94790406f80aa10a4208804d004e092c0028b2700de34bc11686e10e1e01d403c825b1f0e3df417082cb1b8e0b947a140799ad6358417082cb1a1a0b946a640759e4e3ccc17082cb1b520b94789406f804e139c02680550852071c95f824b000a2c9c033807500de1d848e1874f00fa0b0c03c8f4280fb3b7c6f683211e1901e616180f280df013402a8429000a092c01392bf038e139c03383d7127623447bf806e80eb3df403c8f0080df00a4273800500de033c733800509f5019e1d894690ee1015601384e900aa01d4026824b000a2c9c33480670ee6084c5a7407984ce358202ac075004e013427481c700fa01541c284d680ab009c02684e90192071c01a80050496507c59380e715ce02c432f9581048201e403180551ee2044c444407d800a50ec0518ae680eb001407f8b2680cf092c3a4827d23b652a491c8027000a55340268b2709d2139c0e3918d1f5618f43218067188a420498f82b1056604fc67281e3232e11842f186871b6e2142033c02709d20014aa680972265013601384e9004e092c002804d0d7201d403e8a9d00cd01f6013804d00ea1ae4125943b17c2394c01488c080f301e4134825280f33b3c12e8ef280eb023c125874880ab3df403c8f00809b0134a1d808f014649d41258749004e04ec4278135000a2c9c02a8ea3042e363c24280cd175d01560268663109e009c09d80cb09ce04bc66f8aaf0dae19fc33d8135000a2c9c02a8daf017e12ac8c5836316e10156026824b004e139c09d812f19be023c5578663109e032c36b867b2876028c5ee884d026a0014593805500ea3dfc60c805080eb0b040858bec809b00145938027026a01441258027000a30ac36f90a10e26408465a95a9026a1b8402984e7010248ac097808f00ea04ec0268c1920b201f442886b510163e046188f8880fb092c0028c19263e2f748108b27109636dc02a8c310b7e035c716404d800a2c9c6d7804d109601bc7d98fd280df01bc556404d90a201f4030806f0099019e8508e5280a704d4451402780a6009c214824b000a1e8403340cb800a2c9c0258b4e80cf009c2148005164e019c5a740538496009c0028b270196108c02940cb800a2c9c12580270852032c9c58057020a044e84d90470e9214642c68587186504161258027085200140658b270cda3cec6e580ff89022d3a07dc005266103e67b68f6105c236fa013c02701f2092c0028669082208b481087132b52135a013c0fb01f2092c0028669082208b4384802704aa0d6438784eb164e198c426943b2382133407f86d3026e177c04a844f05f62dc41968c9c81ff001412580f90cd21044116871309d6213407d866323821334384802704aa1b8c36f87f1011e01d41ac870f164e1b5c33c867b0cfa03fc1e1844f011103fe82c8fcd076206e4232864b267a015429140fb81f2092c0028669082208b4384802704aa023c38786e109d62c9c25984bb10361e6c04a802919fa03ec427846b090a11d45c940fb81f60c0a013c0f9049600143348411045a1c2436f84eb164e532c3b8826d11a212cca92802701f711d45c540f989d6092c0028b2701f2015c6ce80b105661b84372874504c2090c25980bc81f3092c00280f92a5a1e1ca1d88f904c251ec12140f99052209441184eb000a03e45a7841107823844275824b000a2c9c9c5829b231a1d2413083eb00a7230402940f9904a13ac0028b2706fa3bb4497924f2a964e2c9ce83850bc1027e0028b27090a027a05ec005017a2c9a050c37d0141012e1be8481009503de16e82e11b3503d60029679164d03ce1338d4c81e318ec320907681db1abc9f0861681c74f1cb6d82011f7503866c88d7d063e361a028c051058d035e74f82e11b15035606a88590b8617245e040d5979e1af42e78bbe80af0be402b40cba80608a401b809480a7090479f877100a63c3c49585870289032603a80c9038d02ae002842d06923d2404680c90156459493c8fac8193003c46740ab853e56e414b40a78ac6032c3b5878701ca374a050c481010d02260448560813f001c04340959eea0bf4593409180063a8c72f84991ce501fe2ad903b0b2101f692e885080f3093c7934077880e2902037c02122da001a02ecbf3151a2c4c227909680af24ac593405180a20b7416d8d8e80a335e41708e42807b0af46b985ff1b6100b616a82c91c2e17fc79b40298052008400884230836100401480050d8e212c013811716122854520895b14d9009e008841b0846108400386b1000a1ce408b80aa8023015c008834909d6122401e805700ee001c00892cb0692) (ReplayFast.packedGroup 6 0x41615c909082030ae484540ff85722fc207cc2b9183103de15c941681e70ae480c40ef8572405a075c2b92805039e15c8cb081cb0ae465340d18572427a066c2b92041032e15c903281930ae47fc40c385723eba05fc2b9046102ae1758b26814f0ae411640a3857208a2050c2b90695027e15c834c812f0ae4157409585721e1a047c2b90f11019617b8b2680bf0ae43c1404b8a6600165f09079000a2c9c0508b4f17c2017c0258b910cc600145938485102600c47bf8b7100ca029c01981d50412064c916888f1792404ca33930f17a9019601889de809700c44ef8005164e12140188beb00962abc0ea82090a0648b44478b71202643f462984891722106c3db8005083a0d8488b806523ce0f04384902f0ea209b457c40658966446a025cbeb0fea00c40028b27090a204c0538065145e28ec9459319223a4734075863726f228dca338a3f0096168a032c005164e031c2428d8501ca473415a8d1f00ca2ed202fc005164e2f843fb808f012a017c04b8a4d24662aca04bc005164e031c1c58aae80bf001459384850062262c4f1805f133502565f0803113be001459380c700660e2c5f5408f97c202540478b7103ae00145938485006222c44f14095800a2c9c2428095091203ba04ac005164e10ec24296d32a51023e21d8005164e121430e8cb12a51010634486850d1e02bca0d81b7038d00ce0198aaf022e2f82019c041011e2abc0198ba4811f0104557808f109a2e92047cbeb011e11d459380051749023e04783f31749023e0eb8ba516e200144588b2680fb316c03e82bd0576323203eccc705863212034c055021a39cc719909700d101aea2789a880d30b0c72c4003800a2c9c0348003194e1c4ca1187d120162eac601837d104a01f4047809500d600145938db9012a40842678ee91ea6386c7ae8d51079a06b404b88fd120609344408f17082e1f2c13640979ec6575420480f90a4a1d2204ac005164e0b541708e7c811f000c41280050e26300c03e8d85000a2c9c046cd7f05ae363a03ec003104a00143898c031756508c3e8900b194e01a459384e72cd6071c81783f5010200446c38d811b0634046b88d7b035a0f3403e4081838e347c7028e8d1c9a0f440d6807d84b627fa008c2e103ce382a006ce8905c23a12001c0052042000c387822d0076229c6058b2717ba021c00280030e1e20da001c069000a4864427800d1806301436f86e10dc601f42738003100a009465b8462800700145938dab1cd225842b0800312b23b0421f8b8b15b609cc12e88891caa00440a4407d800a2c9c0068c030dc21b7c371807d1b56022203ec005164e20140128cb701110036006809510960014810807d007608b43709025056602dc3cd8ddc801b486400680052042139c03e83b1275200145938c192cd501f60028b27114e2f74611857305c201e6763967b1c1500360028b272806507c00696d92cd500360028229001a002c11586e30dc2500c90c880500de0ddc2598c3880df20140028c4c80d3001481084fd11ba01a4a01941f00f101a600288dd075601a403e822d0e1e1394037407d800a13f481088dd001600dc03c9029010101a600284fd204223744538b2700d2002c01b8079290a01f2043cc230ae60b247318dfd0bfe39b2016c02d195d020600284fd204223744538b2700fb13a403dccaf17ba00b60168c2280f3229c0028b2709d200f2034c00509fa408446e88a7164e08b4370870f09d202246d5803d97ba01a42b982d512460b846ba402d805a00f46ba40758966106c88d9629222d01be8cb8fd280d336cc40482d91c523e542ff8f9a80cf0014593805581a23a8c71c82d31ce50126428803180622f445f587930091012e4468a4c809301240028b27090a41e2024c48d006300c41a480a3009247340344049909e2f640518bdd002e0014593804900962adc5268bed17722f2424280c28097001442780a317b22f7400b8b270d422fa45248aaf090a059457440498fbe1e6c82d84468063213c02a80670062028c4718afa8063019c00b8a4b01462f74018806f00ce015420080a311c601240028b27009613945a88bc7083603345b88b8f15621f141b34049800a0cb4593403180ce01540188017149d00c627280a311c647342f2840117ba005c03c875f0062026c915804900ea050a018c5e5000a2c9c06c92950062040203cc5e5112a051c915807581822e3c558406f97da019e5f580550146238c04f841b15f2005c5b88275149101562758489109e028c5ee8017000a2c9c02a865109662fac0338a4f172e11d43768ab080cf292424281ae80ab2fac0518bdd0d4213ac244884f0be6005c0028b270d762dc43f28be9090a1fd4962897912f625acada939114921da45e28653031a1cd48e686ab0c5a2abc5da8295054a144c46d4027890a021a00bc027085a0d2403384eb00aa01bc00b808d099a232c428406f80aa009c216834900dd015602a807480cf01540338075909e2d3c8b684d680cf009c216808d295e0d240028b2700ce1afc331943b2b3e13ac03d96ad0f0e02ac4a58197002a49fc2ef86d305f60222033c027085a0d24a3f4055804e10b41a4806700aa01beacf947a80cf0df403380ab004d019e427806380522f8202ac02706fa02aa026c37f22ae14d41cc402795f20134013824b000a015419484110852)))) (q (q (ReplayFast.packedGroup 6 0x3b8c0b181a710a10036194843b010a047481784e709d205d406481d71be61a4400a84590086035400880e5019e526c00682e1079a39547608ec70aa222d466540cf9d5e0b846c340118022033c6c340d589ce13a40ea40cf83ae004408a8b70814b3eec7f89258812f0214273809f09d2029404b80cf050e071ca5792bf01ca4b7c42886b3034e20ac08d83290321025e052808509ce027c14384e90eaa048c04b816501760ca406794af257e01dcb0740cf810a139c3dd809f050e40bc27480d5020a025c0e180e703ae3d4406783f501ae00445b88d87022b0f346c040cf812e004c3aa86e90dca048c1bd83b3019e3cc442840d597ba021427387bb013e0a1c08e84e901aa07240c0812d0b321acc8cb87dd073a308c2b981d105c2510a06ac085013e139c11080d507623d446eb9059022903562738085013e0ca45ee80a501aa1eec14382890496047407b904d029e05843ee845b10a2211c31d86910afa308c2b982e1009505862738461101600ca0a7c329010a13a433f86890d1e11640b19449078503de4258032814b035404284e701de1d8c07b945d001602ec5ee80a510961acc0d393a90f3e1e6c0b1900b0baa02fc2868c31022331b462785ff18fd029604284e70f7603bc05d8bdd1fe2002c07b80f301aa027c143811d205e13a4826814f0f3e1e6c2ea80bf0a1a22fc2cc8795232e30c43ee81c701ae15cc1708eaf1bd2349c08880a4829f004c005828709ce13a441d8461029e071c1d88386829f05fc0b08223029d0586042828709ce02fc45f83690f2e074c06b82e1201a35b206bc4e709d20cac1e887a7039e261a06ac08509ce1eec04f8287051240bc27480d50cfe1acc357904d0b2a1c5401f812d0a1a0584079819701ee082c7ec8cbd25ea1f540e980d7030607561e88b7083070b846c98be1102e060a0e9d00d1bd1058633e81610a9e1914b0741618c6a583a06ac11d02c2165c096875d209a05d419488230176058c75485d30c721452041c5bd01aa16e404140ff9d2e39540e981d5049e03fc72141ddabe20b6c2b94087810e2f720edce651d3e0b0c71f4059810a213c02c40058d8e213400241d98c5610345b841d783ae3a5a0e9c1d31d2d075e74682e11b05075674b8e5504b6349a0e9ce5504ba3b020e7d6850345061671f8ebb05ba3a7a09bc2dd1bd23b141938e5480e7598cb35402b805609a403940dfa36e41fc06a8c708167598c06f858f015e02cc41180c4825359bc7338d8d0586302c72040eb823a1154074c11d024603a404b40a183365312013c027158901668e68094807b073c01880a1021a0164826812d0252061401e40a1839e1ab405080eb02523f4c09b40a1821a00c6050884d0062027a0e8c4851441073e02280eb2cd507363ae81ba839702240e582d5059e0af471892f91af9072e72c82c9058635fc97c8e32839305d40058e24838b043404241c382ca07060828050820f02a408340778dc201da0dfc37d14e1007600e84d882fb05f404241a3921e3a3205ac25d0d2d022e05a808a834306840d141b58f6606d20c7c18f010906f6426803083771f040424065a71601920a9c5fb02a506e66ce9216836f0ec408541b588b6132a09dc11d01de57da083ca71020e0dc4776410d8276043416a84de8277043473982db1c6502ae09d80aa8363007c03941af823a1a420cec4c3033906b672d83cf1cb906ae3d98810834b160c85a418397a617244f0408fa0761c34047415f825a1662090c70f00bd040e38781a480ef1b942ad921a80e71bcc293871b2b1d012e7608eb71d8a349c70586f11d8d00ce025800502062abc0258085006612045a78485000a001c0e6804b000a00a40c14033809600140148b7100ee00cc0399335149901ce3358a48806701dc0198b4f00960014003916d00e62fa203bc04b000a040c557403380960014081802916e201dc019915113e901de0af804b000a001c0148b71010a01dc0d581ad17da293400b865f13c608240908891179224cc85686d1177106b603b81d50d36021487a922d111e292c417801713c106ae025800500522dc403b81d502be1a6c00380850d622fac87a8cd5111e1934a1a8a492a2e20bc30884f7002e27420afc04b000a00a45b8815f0356125c2578bea8357012c002802916e2057c54a8103006627d2025d5610095010615c804083530ae446e41a7857236da0d2c2b920b5033e15c80ce83470ae439c40b5857202d2045c2b90115068615c82cc833f0ae4952419d857222ea0cdc2b92a59066615c81b6832f0ae43c2419585721e820c9c2b90f91064615c880e831f0ae440d418d8572300a0c5c2b9083d062615c8760830f0ae427041858572557a0bec2b90a0105ee15c929082f30ae438c41778572124a02cc2b900b1031615c80c482eb0ae4814417185723f220b7c2b92af505b615c89ce82d70ae454e41698572506a0b3c2b9267d059615c886682c70ae485c415d857210120acc2b9073d054e15c83a082a30ae4b69414d8572589a0a5c2b92265051e15c8c0682870ae4a69414185722d6a09ec2b9174504ee15c9484826f0ae4b6c413385725a32098c2b9256904be15c9122825b0ae48af41298572508a093c2b92bc9049615c931482470ae4af4411d85724c7a08dc2b92b6d045e15c9272822b0ae49b1411385724d72085c2b92945) (ReplayFast.packedGroup 6 0xc032801b085202140c98427247e106c07a96630b1a161c0ac84e5003201f40cd8247213624a4005878b220646cc4288ee30131002e032808517ba54ec010800a8023000c03280f5010a007400c801122062f7453a80219d9657c200ec01b004213941e0800300ca00d4042807d162603d400e802308a6114483b4023802e000c032803500421394893808501ea2c4c03e801d003606f403881872a4a3d32010c00300ca00d400d81bd0182021403e8b1301ea13ac9a1841b075a117400c801d01a6235483b8823033602640998f3b00d2013c1328259029238ba00ec019012a208c0b7401b8006002404240199052163c04a401180ca440c005c065010a2f7453a8db310920aec087400983960242003c37d1dda41d449740038066001c0de83490006139c27480851096002400594a905ca052c028400b810a002c0a381c08017212c3618349002e0214405801100a205d43ae943f012a003c00580130176045c8ab803101362d3c09f83c9034a17dc0bf40119016047409a813902561bf462481850b6e0064a7086350c9219140c4804d0a9e016c2df8b4f1be627aa004c0070006021400481390089002642580070692000c19580850022006c004856301ea066c2c68db5213600745f481db090a068c71c8ea500563a7200ec08502523a8200dc003003500460018085008a021427484e70006001c095816d109659e49cb959901b227ac0a18061020e02a45a74009a72e59e2003c01d0d82001c00184e709d20214b3181930ab2004405886fd028e0b9406481992b121b843728009293e04ec96185850c8e191431c809f0d2211641fc94b70e860a72004c147001a4f1c2c28008802300cc00e8007010a598c2ac86c1000613a401082f30b1e00442da95990c6618e40a1883b02ee05a4ab880fc8023001c04296630b1a139c425818703260564002800309d202b4a4f817b033a008c0df8011079200bc5ee84851845008604280032cf10076003800309ce13a40428033027a0074b3c808509d2139c0018007000a00cc425813d003a00840c3819b1b6a00e44238759071e045c0318f4c8073598c324883901e208340c5402183260564b31845d00c200d4b3c819b1b6a4b7c31a8ce31a7e2d8a00ec0850326598c42580b10dfa051c1728c490a7a05ec00c94e10dc21b9401c8635049234fc5ee8b5d22d257c409b8c22800f0014003401b808a0212003c01b010a027c00184e709d2008400e8be10052001c018819b030e4c0c049803a800f2f8400e80210036209489c800680774afc124829d025e1d04a38885080630214022875d02ea017c08b800b0e1a44e45ee9127007500760428003003a0112011c143022e049ca2c965d236633b200ec0210036000c27380850eba05d40828ff1006220a42c486af022e2f740198023003a00ee0ee8c22803b02141c39321017225745b984ab003900c600d8085020a03dc430801b0eba021408e80f7028217bc0ba80bb004224543138c13010a031c05c40218036021404a88231052212c0018085008a05ac08e8175287e429c05d80de8037021400180508033211c96f8122801b04740a88ff10192038a004c11d01ce02dc00d80a51f76002432385b30231000e273800d0006006413b8085004200c41658e55010a0c5c4ac40318032021400685608043003400c896101090066010800304ee0a1c14483490496003427384e9010a03dc081803b006236ec07080191a2e0b2468f40198096158c01f801905920c6a00cc0471cc2398c05a857f116e3994437852d003100fe021803e8097391c1648e4c808733dc47e88b3008e02d4741403f9cae39ac18b8eb08077040c38785630b0e00dc2c692f9065202cc6378bf518e631b40d88c7a80633a3472e82c91b0500860018349001a139c0428021288220944278829104600c401d8037007e4fdc0434031810a59b438790650eb604c4089832901c2067c946808320fe31ba010c003069200340398084800700342738021010a027c001800d09ce00c424285611cbe3a6c08182b6806306f45f240218006021400380211f66068422e4011a7ea185a006c4e7010a047400680110692033400180f9032a00c403a80430096032c22d80531f76038c31b96d480a70214008834901f2065403a84e9002e3024001800d282640bc0eb805300660d24260405383b203fa025c4e909ce00441a48043010a03e40ca80030786465c38981710e061ba43ea8003010a022c31a92df0091010e042801701f2000c01d8043014e1b843e080bb08c2202c024404380760ec482a4011802200a40028be08023003496980111b0a59b40424011810a004407984e7001a4b4ca09902f00860b846bd808509ce40bc006941325a60044079804305c2033c1918d6c8087395406783231bd1004604284e7001a4b4ca09902f09d2075c067801105c21b746bd40119caa0c94762400d800a021408e902f09ce00341a480cd1812215c07c819500a616542cc879500ea176433f86af232e30c45ee80cb0086002c05386df0e123fec0084043810a04742cc86af17ba16542f1805306921f0407786e10dca1d1c008c4e709d20214040857305c203fc025400d810a1eec04b85f70d5e0044194800d01d1004608e81c902bd00362fb8085013e0a2412584e706520884199801101de0032008c5f7055a)) (q (ReplayFast.packedGroup 6 0x2f7461182d700f100360428009000202c40018055006e13ac0dd86e1017e00341e1844f028d003604280090006015400080b109d606ec3b387650dd2296465b800f001a19fc0bc4013810a07340dd80c300a9003e63b82d718c90016001800528fd001e00080090006021400580010012000c6248085016206ec3708763031a09e400382d71d8a0c3c72a4007810a02c40dd86e1031a09e43b196c8800300240018085011200642c685870ac600047398dc51c72397c74e8c0b1e2213ac0038d1f04f210e2003ce9f0e7610e4294801f049609ec75086f30362117c6d08ea50b3a4002000c003010a022400c85630012161c2c680071b92302c788824b09d6003c15e8e651cc6000468b811f003e14a40098e4704f6399c37981b108be39ac2ce88432001004e00f8047035a01b4435886d116623fc11b86d909e10006125828f04f2399c72386f30a4e1c740d687371286251445988ff000208da007c003010a02240048c0b001e09e4724801302ba377a009c00306323962007c0850006002404480190b0e39e4788858d1cee13ac6058563001e09ec009884305e1004e1d182f0801f34641258e7b053e06c473f884310b5002600180850012003c00982d505923962009d6691ce5003eb338d7e80130214001800f0c7e0024086904d010a20a40c8400f9826317c16a8c64801300247518e7d05aa363a004c00905c20232004c0db1ce5001e004815b000e003c01b80af002a02147888003032600440f2845109d500469fe80328013003c624800f010a001c00c8009036e163c8818bdd0e1e00642c68003010a308c088802b18ba0af4630400f81ee008c04280070026033400c858900220ec41d580030242061c0cd904d0eb2307401d804f02b61144a5c837b03ca54941f5800f037a154c02c929f2011004e0038019002200841d880850012000c5ee802d002600fc04240138006001c00883b1010a0064004802117ba00b400e8013089e008e00880070756010a009c37b002602aa010c6af2d6d007600883690071004600c8007010a00240899687021604b4001807b03920212004c0e50f5e0ecc41295bb025a03b2003c003010a001c004806503721d7441281168013001c3d78003010a0044412801d09d601746248009097a12d4a5c804d02a5007641283af27c500460018066801b156c370869100ee1abc3ea400b98920152003c0530032001c35785f70042000c042800b00121d74008912f001a18c42758023089e1ecc0a640118b1a0432006c6af0c2e055c1d690730219002e00c86af010a002c014800c80171b1400c86af0bee0214032857b0b1a161c881912f20ea18dc77783ad223a3b6c27586e70dd21ecc25e85d30096080c4b881450f46463c6ee4007804200440298003005e002c275800718920024013810906d654ec1e4400b80a60064017858d0af6163c5ee8021000602140058009212e116c00e8c3d02a61a44a9d8110801713940298019005e16342bd858f0042000c04293a30016007484b845b2db5009e25a84b906e9008e275844f031e0dd2010c053003200842c7802e8043000c042802100ca008c22d81228047014c010800300ca1d740428bf30062058a010c053189200642c3858d0042000c0428b13001201f403f8ca92d3a41dc41181aa8043005c00180850cfe1a340ad801d00120194020842308520dca00ec68f0d0a1a2433f801c8023014c00c8003010a1afc426884f0d560044a7b858700ca00c40da81a5003b11640a64011909e06f442686c700a60064001808500420074aae855701422f74471941d013a0f7c49480272c36004200ec021037a014c00e884f010a0164050800309d6066c624875d004600f2010c04501520f24029884f010a061c00c800309d6155ca5c8f51039a0082022c41b005e014c4278085030e006435581bd109a1afc2c381590dae0dec3178637223a01140104053810a0374001805700a6113c0214053800602f2028c6e10249013e2bc808e806b060405880d10d5e00d4af19611071e06ba026c7591021012e01a81690d5e4a22022c1b520d9006e01b801a806300c440c82d505b63212021c00309d500fe1b081048077316c01d8c25057a307a01dc2c9057e331a018c031103100e608280848063307c1678c16805f000c0e24029810a12d408240238006063c272940c8037021405f8427014d006604280f7012900467228e81059e3a9a004c0f500121c2c4128003010a01f40328b13012a066c015801100323f0454581268033000c03280f50012209400881bd010a0254589807d0e1600ac057858d022e1d640cd801902862f84019802928b2049c00d88470c6a184446a83b508b9006e00184e5096e3b94a0680988023000c042806501ea002441280950b0e3b342c681170eb2066c00c814300fa2c4c0b48011024e207c856861110a23f0431986352b22211c2728be11dca06cc0354011800602140328825012a163400c967d024d00260018085003603d40328019002201f458984eb004605a4347883d104600aca4e845307820022015c01920760314832882320ed008e1e480088043006c07a8011003b021400180650032213c04a858729ee16346358159000e54ec1e48b4e8037021407a800300ca0064008807d1626598c0ac858d003610a400e882302d2440c005401d8022) (q (ReplayFast.packedGroup 3 0x217c3b64005801200040588003010a00140e681bb00a20152002c0f70016021400480010162059c65b8003000e37fc62f8c61000a003473b80cd0b1603ac9a14005801602140048001196e23d400d8005028d00365ee85ff1d02512407d400b80060024000800b0109001e00480011892001c00480010162000c0428055001e00dc65b8167002e004452c800d01ca005427581bb00261b9437487650ece009400c953b02aa4eb40a280e7096e012200cc6af02e61154a134015810a02c40b38017037a00dc1db95e30186040483a803500de2142006c0090002000c0428055196e00dc006817d0036033405181a911ea) (ReplayFast.packedGroup 1 0xa66000c00380850002002405881cd00aa001400983b11cde0ef474087a91cfa1bdc739881703760df43a68cb70ac6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34323 : (runProg 6 (evenMask 217) (s34323,get4 s34323 0) p34323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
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
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h56 h60 h64 h78 h80 h87 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have u14 := (R (R (R (R (R Z5187 u56 56) u60 60) u78 78) u120 120) u124 124)
  have good : Claims4 f s34323 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3137 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z761,Z4941,Z761,Z761⟩,⟨Z1413,Z5992,Z1413,Z1413⟩,⟨Z2177,(R (R Z7177 u16 16) u80 80),Z2177,Z2177⟩⟩,⟨⟨Z178,Z3403,Z178,Z178⟩,⟨Z1022,Z5246,Z1022,Z1022⟩,⟨(R u14 Z1536 14),Z6296,(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u109 Z2319 109),(R (R Z7341 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z341,Z3635,Z341,Z341⟩,⟨(R Z1147 u94 94),(R (R Z5416 u60 60) u124 124),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1774,(R (R Z6715 u16 16) u80 80),Z1774,Z1774⟩,⟨(R u49 Z2532 49),(R Z7456 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3886,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1309,Z5724,Z1309,Z1309⟩,⟨Z1982,(R (R Z6921 u16 16) u80 80),Z1982,Z1982⟩,⟨(R Z2781 u120 120),(R Z7738 u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 Z3185 128),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z923,Z4989,Z923,Z923⟩,⟨Z1444,Z6056,Z1444,Z1444⟩,⟨(R u43 Z2214 43),Z7246,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3464,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1041,Z5284,Z1041,Z1041⟩,⟨Z1584,Z6360,Z1584,Z1584⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R Z374 u16 16),Z3713,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1164 23),(R (R Z5485 u60 60) u124 124),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z1830 107),(R (R Z6771 u16 16) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2602 113),Z7523,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4783,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1325,(R (R Z5780 u60 60) u124 124),Z1325,Z1325⟩,⟨Z2018,Z6941,Z2018,Z2018⟩,⟨(R (R Z2838 u87 87) u120 120),Z7804,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨Z87,(R u128 Z3244 128),Z87,Z87⟩,⟨(R (R Z983 u81 81) u87 87),(R (R Z5044 u60 60) u124 124),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1470,Z6132,Z1470,Z1470⟩,⟨(R u107 Z2236 107),(R (R Z7302 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z247,Z3547,Z247,Z247⟩,⟨Z1099,(R (R Z5348 u56 56) u120 120),Z1099,Z1099⟩,⟨Z1611,Z6450,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7388 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z402,Z3774,Z402,Z402⟩,⟨(R Z1227 u56 56),(R (R Z5629 u60 60) u124 124),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1880,(R Z6797 u94 94),Z1880,Z1880⟩,⟨Z2670,(R Z7588 u94 94),Z2670,Z2670⟩⟩,⟨⟨Z606,Z4847,Z606,Z606⟩,⟨(R Z1355 u94 94),(R (R Z5828 u56 56) u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2051,Z6978,Z2051,Z2051⟩,(R Z2968 u60 60)⟩⟩,⟨⟨⟨Z152,Z3324,Z152,Z152⟩,⟨Z1000,Z5203,Z1000,Z1000⟩,⟨(R Z1515 u94 94),(R (R Z6248 u16 16) u80 80),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2273 107),(R (R Z7324 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R Z295 u78 78),Z3591,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1115,(R (R Z5378 u56 56) u120 120),Z1115,Z1115⟩,⟨(R (R Z1651 u16 16) u64 64),Z6552,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z7419,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u14 Z466 14),Z3854,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1281,Z5670,Z1281,Z1281⟩,⟨(R Z1939 u97 97),(R Z6851 u94 94),(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨(R u113 Z2719 113),(R Z7655 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4899 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1389,(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124),Z1389,Z1389⟩,⟨Z2086,(R (R Z7058 u16 16) u80 80),Z2086,Z2086⟩,Z2999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3145 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),Z4950,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1418,Z6012,Z1418,Z1418⟩,⟨Z2197,(R (R Z7182 u16 16) u80 80),Z2197,Z2197⟩⟩,⟨⟨Z182,Z3433,Z182,Z182⟩,⟨Z1028,(R (R Z5255 u60 60) u124 124),Z1028,Z1028⟩,⟨Z1572,Z6308,Z1572,Z1572⟩,⟨(R u109 Z2324 109),(R (R Z7349 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z350 u87 87),Z3647,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1152 23),Z5438,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z1779 u97 97),Z6721,(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u113 Z2552 113),Z7474,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4746,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1313,(R (R Z5743 u56 56) u120 120),Z1313,Z1313⟩,⟨Z1986,(R (R Z6925 u16 16) u80 80),Z1986,Z1986⟩,⟨Z2785,(R Z7769 u94 94),Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z3198 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z930 u81 81),Z5000,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1451,Z6070,Z1451,Z1451⟩,⟨(R u43 Z2223 43),(R Z7261 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u1 Z213 1),Z3489,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1076,(R (R Z5304 u60 60) u124 124),Z1076,Z1076⟩,⟨Z1588,Z6372,Z1588,Z1588⟩,⟨(R u109 Z2356 109),(R (R Z7370 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z380,Z3733,Z380,Z380⟩,⟨(R u23 Z1168 23),(R (R Z5505 u56 56) u120 120),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1850,(R (R Z6776 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R Z7536 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z559,(R (R Z4795 u56 56) u120 120),Z559,Z559⟩,⟨Z1330,(R (R Z5787 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2028,Z6954,Z2028,Z2028⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 Z3293 128),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z988 u81 81) u87 87),(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1490,Z6152,Z1490,Z1490⟩,⟨(R u107 Z2240 107),(R (R Z7308 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u14 Z262 14),Z3560,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1103,Z5352,Z1103,Z1103⟩,⟨(R Z1622 u87 87),(R Z6460 u94 94),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R Z2456 u64 64),Z7398,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z406,Z3800,Z406,Z406⟩,⟨Z1244,(R (R Z5643 u56 56) u120 120),Z1244,Z1244⟩,⟨Z1885,Z6804,Z1885,Z1885⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7599 u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4864 u56 56) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1359 u94 94),(R (R Z5834 u56 56) u120 120),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2058,Z6997,Z2058,Z2058⟩,Z2979⟩⟩,⟨⟨⟨Z161,Z3339,Z161,Z161⟩,⟨Z1004,Z5209,Z1004,Z1004⟩,⟨Z1520,(R (R Z6262 u16 16) u80 80),Z1520,Z1520⟩,⟨(R u45 Z2300 45),(R (R Z7328 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3601,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1127,(R (R Z5393 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u128 Z1669 128),(R Z6572 u94 94),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2515 113),Z7429,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u14 Z477 14),Z3873,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1287,Z5686,Z1287,Z1287⟩,⟨Z1956,Z6858,Z1956,Z1956⟩,⟨Z2734,Z7669,Z2734,Z2734⟩⟩,⟨⟨(R (R u14 Z692 14) u16 16),Z4921,(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,⟨Z1395,(R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124),Z1395,Z1395⟩,⟨(R Z2096 u120 120),(R (R Z7064 u16 16) u80 80),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3153,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z4955,Z883,Z883⟩,⟨Z1425,Z6036,Z1425,Z1425⟩,⟨Z2203,Z7192,Z2203,Z2203⟩⟩,⟨⟨Z186,Z3452,Z186,Z186⟩,⟨Z1032,(R (R Z5264 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1576,Z6320,Z1576,Z1576⟩,⟨(R u109 Z2328 109),(R (R Z7355 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z354,Z3675,Z354,Z354⟩,⟨(R u23 Z1156 23),(R (R Z5451 u60 60) u124 124),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1784,(R (R Z6748 u16 16) u80 80),Z1784,Z1784⟩,⟨(R u113 Z2556 113),(R Z7492 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u43 Z530 43),Z4750,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1317,(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),Z1317,Z1317⟩,⟨Z1990,(R (R Z6929 u16 16) u80 80),Z1990,Z1990⟩,⟨(R u23 Z2805 23),(R Z7774 u94 94),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3234 u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z934 u81 81),(R (R Z5009 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1461 u124 124),Z6088,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u107 Z2227 107),(R (R Z7294 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3496,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1090 u81 81) u87 87),(R (R Z5308 u56 56) u120 120),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨(R u23 Z1592 23),Z6412,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2361 109),(R (R Z7374 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z386,Z3758,Z386,Z386⟩,⟨(R u23 Z1204 23),(R (R Z5595 u60 60) u124 124),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1866,Z6783,Z1866,Z1866⟩,⟨(R u113 Z2617 113),Z7552,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4806,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1341,(R (R Z5798 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2041,Z6964,Z2041,Z2041⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,(R (R Z5055 u60 60) u124 124),Z992,Z992⟩,⟨Z1504,Z6184,Z1504,Z1504⟩,⟨(R u43 Z2244 43),(R (R Z7314 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z276,Z3574,Z276,Z276⟩,⟨Z1107,Z5361,Z1107,Z1107⟩,⟨Z1626,Z6484,Z1626,Z1626⟩,⟨(R (R Z2460 u16 16) u64 64),Z7405,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z429,Z3817,Z429,Z429⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z5648 u56 56) u120 120),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z1889,(R Z6820 u94 94),Z1889,Z1889⟩,⟨(R u49 Z2687 49),Z7608,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4880 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1365,(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),Z1365,Z1365⟩,⟨Z2067,(R Z7004 u94 94),Z2067,Z2067⟩,Z2991⟩⟩,⟨⟨⟨Z166,Z3359,Z166,Z166⟩,⟨Z1008,Z5217,Z1008,Z1008⟩,⟨(R u14 Z1525 14),(R (R Z6272 u16 16) u80 80),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u45 Z2310 45),(R (R Z7333 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z309,Z3615,Z309,Z309⟩,⟨Z1134,(R (R Z5405 u60 60) u124 124),Z1134,Z1134⟩,⟨(R Z1754 u33 33),Z6612,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u49 Z2524 49),Z7442,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z489,Z3878,Z489,Z489⟩,⟨Z1296,(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),Z1296,Z1296⟩,⟨Z1968,(R (R Z6901 u16 16) u80 80),Z1968,Z1968⟩,⟨(R Z2757 u56 56),(R Z7688 u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u14 Z696 14),Z4926,(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1403,Z5956,Z1403,Z1403⟩,⟨(R Z2101 u120 120),(R Z7098 u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3180 u64 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z906 u17 17),Z4980,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1437 u60 60),Z6044,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u43 Z2210 43),(R Z7218 u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨Z190,Z3458,Z190,Z190⟩,⟨Z1037,(R (R Z5274 u60 60) u124 124),Z1037,Z1037⟩,⟨(R u23 Z1580 23),Z6344,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2332 45),(R (R Z7360 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z363,Z3690,Z363,Z363⟩,⟨(R u23 Z1160 23),Z5463,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z1818 107),(R (R Z6767 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,Z7504,Z2575,Z2575⟩⟩,⟨⟨(R u107 Z545 107),Z4772,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1321,(R (R Z5751 u60 60) u124 124),Z1321,Z1321⟩,⟨Z1994,Z6934,Z1994,Z1994⟩,⟨(R Z2834 u120 120),(R Z7789 u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 Z3238 128),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,(R (R Z5026 u60 60) u124 124),Z970,Z970⟩,⟨(R Z1465 u124 124),Z6112,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u107 Z2232 107),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3506,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z5312,Z1095,Z1095⟩,⟨Z1604,Z6432,Z1604,Z1604⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7383 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z395,Z3762,Z395,Z395⟩,⟨Z1212,Z5607,Z1212,Z1212⟩,⟨Z1875,Z6789,Z1875,Z1875⟩,⟨(R Z2652 u60 60),Z7572,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z593,(R (R Z4834 u56 56) u120 120),Z593,Z593⟩,⟨Z1348,(R (R Z5813 u56 56) u120 120),Z1348,Z1348⟩,⟨Z2047,Z6972,Z2047,Z2047⟩,Z2952⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z996,Z5197,Z996,Z996⟩,⟨Z1509,(R (R Z6240 u16 16) u80 80),Z1509,Z1509⟩,⟨(R u43 Z2251 43),(R (R Z7320 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z286,Z3581,Z286,Z286⟩,⟨Z1111,(R (R Z5369 u56 56) u120 120),Z1111,Z1111⟩,⟨(R Z1646 u16 16),Z6528,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2490 49),Z7413,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3843,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1275 u17 17),(R (R Z5660 u60 60) u124 124),(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u109 Z1918 109),Z6840,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2712 113),Z7648,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4891 u60 60) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1383,(R (R Z5851 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2079,Z7027,Z2079,Z2079⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨Z174,Z3393,Z174,Z174⟩,⟨Z1018,Z5242,Z1018,Z1018⟩,⟨(R u14 Z1531 14),(R (R Z6280 u16 16) u80 80),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u109 Z2314 109),(R (R Z7337 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z330,Z3619,Z330,Z330⟩,⟨(R Z1143 u94 94),(R (R (R (R Z5412 u56 56) u60 60) u120 120) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1770,Z6656,Z1770,Z1770⟩,⟨(R u49 Z2528 49),Z7451,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z501,Z3882,Z501,Z501⟩,⟨(R Z1305 u81 81),(R (R Z5714 u60 60) u124 124),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z1975,(R (R Z6917 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2777,(R Z7733 u94 94),Z2777,Z2777⟩⟩,⟨⟨(R Z747 u16 16),Z4935,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1409,Z5972,Z1409,Z1409⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7173 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 Z3139 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z764,Z4947,Z764,Z764⟩,⟨Z1414,(R Z5996 u94 94),Z1414,Z1414⟩,⟨Z2178,(R (R Z7178 u16 16) u80 80),Z2178,Z2178⟩⟩,⟨⟨Z179,Z3412,Z179,Z179⟩,⟨Z1024,Z5247,Z1024,Z1024⟩,⟨(R u14 Z1538 14),Z6300,(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u109 Z2320 109),(R (R Z7343 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z344,Z3637,Z344,Z344⟩,⟨(R u23 Z1149 23),Z5417,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1775,Z6716,Z1775,Z1775⟩,⟨(R u113 Z2549 113),(R Z7457 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4734,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1310,(R (R Z5729 u60 60) u124 124),Z1310,Z1310⟩,⟨Z1983,(R (R Z6922 u16 16) u80 80),Z1983,Z1983⟩,⟨(R Z2782 u120 120),(R Z7739 u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z3186 128),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,Z4990,Z924,Z924⟩,⟨Z1445,Z6064,Z1445,Z1445⟩,⟨(R u43 Z2218 43),(R Z7248 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3465,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1042,(R (R Z5289 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1585,Z6364,Z1585,Z1585⟩,⟨(R u45 Z2337 45),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3715,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1165 23),(R (R Z5496 u60 60) u124 124),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R Z1833 u97 97),(R (R Z6773 u16 16) u80 80),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u113 Z2603 113),Z7526,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4786,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1326,Z5781,Z1326,Z1326⟩,⟨Z2021,Z6942,Z2021,Z2021⟩,⟨(R Z2839 u87 87),Z7805,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3246 128),Z88,Z88⟩,⟨(R (R Z984 u81 81) u87 87),(R (R Z5047 u56 56) u120 120),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1471,(R Z6136 u94 94),Z1471,Z1471⟩,⟨(R u107 Z2237 107),(R (R Z7303 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R u14 Z249 14),Z3553,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1100,(R (R Z5349 u60 60) u124 124),Z1100,Z1100⟩,⟨Z1614,Z6454,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7390 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z403 u80 80),Z3793,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1238,(R (R Z5634 u56 56) u120 120),Z1238,Z1238⟩,⟨Z1881,Z6798,Z1881,Z1881⟩,⟨(R (R Z2675 u120 120) u124 124),Z7592,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z607,Z4848,Z607,Z607⟩,⟨(R Z1356 u94 94),(R (R Z5829 u60 60) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2053,Z6980,Z2053,Z2053⟩,(R Z2970 u60 60)⟩⟩,⟨⟨⟨Z158,Z3325,Z158,Z158⟩,⟨Z1001,(R (R Z5205 u60 60) u124 124),Z1001,Z1001⟩,⟨(R Z1516 u94 94),(R (R Z6256 u16 16) u80 80),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2275 107),(R (R Z7325 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z296,Z3593,Z296,Z296⟩,⟨Z1122,(R (R Z5379 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1656,Z6556,Z1656,Z1656⟩,⟨(R u113 Z2508 113),Z7424,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u14 Z471 14),Z3861,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1283,Z5671,Z1283,Z1283⟩,⟨Z1943,(R Z6853 u94 94),Z1943,Z1943⟩,⟨(R u113 Z2720 113),(R Z7656 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4900 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1390,(R (R Z5865 u56 56) u120 120),Z1390,Z1390⟩,⟨Z2088,(R (R (R Z7059 u16 16) u80 80) u94 94),Z2088,Z2088⟩,(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3147 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z774 u80 80),Z4951,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1419,Z6016,Z1419,Z1419⟩,⟨Z2200,(R (R Z7184 u16 16) u80 80),Z2200,Z2200⟩⟩,⟨⟨Z183,Z3434,Z183,Z183⟩,⟨Z1029,Z5257,Z1029,Z1029⟩,⟨Z1573,Z6312,Z1573,Z1573⟩,⟨(R u109 Z2325 109),(R (R Z7351 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z351 u87 87),Z3652,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1153 23),(R (R Z5439 u56 56) u120 120),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z1780 u97 97),(R Z6722 u94 94),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u113 Z2553 113),Z7479,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4747 u56 56) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1314,(R (R Z5744 u60 60) u124 124),Z1314,Z1314⟩,⟨Z1987,(R (R Z6926 u16 16) u80 80),Z1987,Z1987⟩,⟨(R Z2786 u120 120),(R Z7771 u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3209 u94 94),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z931 u81 81),Z5001,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1453,Z6072,Z1453,Z1453⟩,⟨(R u43 Z2224 43),(R Z7263 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z218,Z3491,Z218,Z218⟩,⟨Z1077,Z5305,Z1077,Z1077⟩,⟨(R u23 Z1589 23),Z6384,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2357 109),(R (R Z7371 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z382,Z3735,Z382,Z382⟩,⟨Z1201,(R (R Z5506 u60 60) u124 124),Z1201,Z1201⟩,⟨Z1853,Z6779,Z1853,Z1853⟩,⟨(R u113 Z2613 113),(R Z7537 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z565,(R (R Z4796 u60 60) u124 124),Z565,Z565⟩,⟨Z1335,Z5788,Z1335,Z1335⟩,⟨Z2032,Z6959,Z2032,Z2032⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 Z3294 128),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,(R (R Z5052 u56 56) u120 120),Z989,Z989⟩,⟨Z1491,Z6156,Z1491,Z1491⟩,⟨(R u107 Z2241 107),(R (R Z7310 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z263,Z3561,Z263,Z263⟩,⟨Z1104,Z5356,Z1104,Z1104⟩,⟨(R Z1623 u87 87),Z6464,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R Z2457 u16 16),Z7399,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z414 1),Z3810,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z5644 u60 60) u124 124),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1886,Z6808,Z1886,Z1886⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7600 u94 94),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4872 u56 56) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1360,(R (R Z5835 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2060,(R Z7001 u94 94),Z2060,Z2060⟩,Z2982⟩⟩,⟨⟨⟨Z163,Z3351,Z163,Z163⟩,⟨Z1005,Z5210,Z1005,Z1005⟩,⟨Z1521,(R (R Z6264 u16 16) u80 80),Z1521,Z1521⟩,⟨(R u45 Z2301 45),(R (R Z7329 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z300,Z3602,Z300,Z300⟩,⟨Z1128,(R (R Z5394 u60 60) u124 124),Z1128,Z1128⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z6584 u94 94),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7430,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u14 Z478 14),Z3874,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1290,(R (R Z5690 u60 60) u124 124),Z1290,Z1290⟩,⟨Z1959,Z6874,Z1959,Z1959⟩,⟨Z2754,Z7673,Z2754,Z2754⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4922,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1397,(R (R (R (R Z5870 u56 56) u60 60) u120 120) u124 124),Z1397,Z1397⟩,⟨(R Z2098 u120 120),(R (R Z7065 u16 16) u80 80),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3158,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z894,(R (R Z4962 u56 56) u120 120),Z894,Z894⟩,⟨Z1427,(R (R Z6038 u16 16) u80 80),Z1427,Z1427⟩,⟨Z2204,(R Z7193 u94 94),Z2204,Z2204⟩⟩,⟨⟨Z187,Z3454,Z187,Z187⟩,⟨Z1033,(R (R Z5265 u60 60) u124 124),Z1033,Z1033⟩,⟨(R u23 Z1577 23),Z6332,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨Z2329,(R (R Z7356 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z356,Z3679,Z356,Z356⟩,⟨(R u23 Z1157 23),Z5453,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u43 Z1789 43),(R (R Z6764 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),Z7496,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4768,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1318,(R (R Z5748 u56 56) u120 120),Z1318,Z1318⟩,⟨Z1991,(R (R Z6930 u16 16) u80 80),Z1991,Z1991⟩,⟨(R u23 Z2807 23),(R Z7777 u94 94),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3235 u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z941 23),Z5011,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R Z1462 u124 124),Z6092,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2228 107),(R (R Z7295 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3498,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z5309 u56 56) u120 120),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1599,(R Z6416 u94 94),Z1599,Z1599⟩,⟨(R u109 Z2363 109),(R (R Z7375 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z389,Z3759,Z389,Z389⟩,⟨(R u23 Z1206 23),Z5603,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1867,(R Z6784 u94 94),Z1867,Z1867⟩,⟨Z2626,Z7557,Z2626,Z2626⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4809 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1342,(R (R Z5807 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2043,Z6965,Z2043,Z2043⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,Z5056,Z993,Z993⟩,⟨Z1505,Z6220,Z1505,Z1505⟩,⟨(R u43 Z2246 43),(R (R Z7315 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z277,Z3575,Z277,Z277⟩,⟨Z1108,Z5362,Z1108,Z1108⟩,⟨Z1627,Z6496,Z1627,Z1627⟩,⟨(R u128 Z2475 128),Z7406,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u65 Z434 65),Z3823,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,(R (R Z5650 u60 60) u124 124),Z1254,Z1254⟩,⟨Z1890,Z6824,Z1890,Z1890⟩,⟨(R u49 Z2688 49),(R Z7634 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z618,Z4881,Z618,Z618⟩,⟨Z1371,(R (R Z5848 u56 56) u120 120),Z1371,Z1371⟩,⟨(R Z2072 u56 56),(R Z7005 u94 94),(R Z2072 u56 56),(R Z2072 u56 56)⟩,Z2992⟩⟩,⟨⟨⟨Z167,Z3363,Z167,Z167⟩,⟨Z1009,(R (R Z5219 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1526,(R (R Z6274 u16 16) u80 80),Z1526,Z1526⟩,⟨(R u45 Z2311 45),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u23 Z310 23),Z3616,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1137,(R (R Z5409 u60 60) u124 124),Z1137,Z1137⟩,⟨(R Z1755 u33 33),Z6616,(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u49 Z2525 49),(R Z7444 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z495,Z3879,Z495,Z495⟩,⟨(R Z1301 u81 81),(R (R Z5705 u60 60) u124 124),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z1970,Z6904,Z1970,Z1970⟩,⟨Z2759,Z7695,Z2759,Z2759⟩⟩,⟨⟨(R (R u14 Z697 14) u16 16),Z4928,(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,⟨Z1404,Z5960,Z1404,Z1404⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7109 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3181 u64 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z908 u17 17),Z4986,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1440,Z6048,Z1440,Z1440⟩,⟨(R u43 Z2211 43),(R Z7229 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨Z191,Z3460,Z191,Z191⟩,⟨Z1038,Z5275,Z1038,Z1038⟩,⟨(R u23 Z1581 23),Z6352,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z365,Z3707,Z365,Z365⟩,⟨(R u23 Z1161 23),(R (R Z5470 u60 60) u124 124),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z1819 107),(R (R Z6768 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),Z7506,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4780 u56 56) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1322,Z5772,Z1322,Z1322⟩,⟨Z1995,Z6936,Z1995,Z1995⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7792 u94 94),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 Z3239 128),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R (R Z5032 u56 56) u120 120),Z971,Z971⟩,⟨Z1466,Z6116,Z1466,Z1466⟩,⟨(R u107 Z2233 107),(R (R Z7299 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3510,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1096,(R (R Z5324 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1605,Z6436,Z1605,Z1605⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7384 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z398,Z3763,Z398,Z398⟩,⟨Z1213,(R (R Z5614 u60 60) u124 124),Z1213,Z1213⟩,⟨Z1876,Z6794,Z1876,Z1876⟩,⟨(R (R Z2653 u56 56) u60 60),Z7573,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z594,(R (R Z4835 u60 60) u124 124),Z594,Z594⟩,⟨Z1349,(R (R Z5814 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2048,(R Z6973 u94 94),Z2048,Z2048⟩,Z2963⟩⟩,⟨⟨⟨Z139,Z3317,Z139,Z139⟩,⟨Z997,Z5199,Z997,Z997⟩,⟨Z1510,(R (R Z6242 u16 16) u80 80),Z1510,Z1510⟩,⟨(R u107 Z2269 107),(R (R Z7321 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z289,Z3582,Z289,Z289⟩,⟨Z1112,(R (R Z5370 u60 60) u124 124),Z1112,Z1112⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6536 u94 94),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),(R Z7414 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3845,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1276 u17 17),Z5661,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u109 Z1924 109),Z6843,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2713 113),(R Z7652 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4894 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1385,(R (R Z5854 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2080,(R (R Z7037 u16 16) u80 80),Z2080,Z2080⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨Z175,Z3395,Z175,Z175⟩,⟨Z1019,(R (R Z5243 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1532,(R (R Z6282 u16 16) u80 80),Z1532,Z1532⟩,⟨(R u109 Z2315 109),(R (R Z7338 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z331,Z3620,Z331,Z331⟩,⟨Z1144,(R (R Z5413 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1771,Z6676,Z1771,Z1771⟩,⟨(R u49 Z2529 49),(R Z7453 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z505,Z3883,Z505,Z505⟩,⟨(R Z1306 u81 81),Z5715,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z1979,(R (R Z6918 u16 16) u80 80),Z1979,Z1979⟩,⟨Z2778,(R Z7734 u94 94),Z2778,Z2778⟩⟩,⟨⟨(R Z748 u16 16),Z4936,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1410,Z5976,Z1410,Z1410⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7174 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3141 109),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z767,(R (R Z4948 u56 56) u120 120),Z767,Z767⟩,⟨Z1415,Z6000,Z1415,Z1415⟩,⟨Z2180,(R (R (R Z7179 u16 16) u80 80) u94 94),Z2180,Z2180⟩⟩,⟨⟨Z180,Z3418,Z180,Z180⟩,⟨Z1026,Z5248,Z1026,Z1026⟩,⟨(R u14 Z1539 14),Z6302,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u109 Z2321 109),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z347 u87 87),Z3639,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1150 23),Z5431,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1776,Z6717,Z1776,Z1776⟩,⟨(R u113 Z2550 113),(R Z7459 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4738,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1311,(R (R Z5735 u60 60) u124 124),Z1311,Z1311⟩,⟨Z1984,(R (R (R Z6923 u16 16) u80 80) u94 94),Z1984,Z1984⟩,⟨(R Z2783 u120 120),Z7743,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 Z3195 128),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,Z4997,Z926,Z926⟩,⟨Z1447,(R Z6066 u94 94),Z1447,Z1447⟩,⟨(R u43 Z2221 43),Z7255,(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨(R u1 Z201 1),Z3467,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1044 23),(R (R Z5295 u60 60) u124 124),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u23 Z1586 23),(R Z6366 u94 94),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3716,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1166 23),(R (R Z5500 u60 60) u124 124),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1837,(R (R Z6774 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z7531 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4788,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1327,(R (R (R (R Z5783 u56 56) u60 60) u120 120) u124 124),Z1327,Z1327⟩,⟨Z2022,Z6947,Z2022,Z2022⟩,⟨Z2893,Z7819,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3252,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z985 u81 81) u87 87),(R (R Z5048 u60 60) u124 124),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1477,Z6140,Z1477,Z1477⟩,⟨(R u107 Z2238 107),(R (R Z7305 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u14 Z258 14),Z3555,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1101,Z5350,Z1101,Z1101⟩,⟨Z1617,Z6456,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7392 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z404 u80 80),Z3794,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1239,(R (R Z5635 u60 60) u124 124),Z1239,Z1239⟩,⟨Z1882,Z6800,Z1882,Z1882⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7597 u94 94),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z611,(R (R Z4855 u56 56) u120 120),Z611,Z611⟩,⟨Z1357,(R (R (R (R Z5832 u56 56) u60 60) u120 120) u124 124),Z1357,Z1357⟩,⟨Z2054,(R Z6992 u94 94),Z2054,Z2054⟩,(R Z2972 u60 60)⟩⟩,⟨⟨⟨Z159,Z3326,Z159,Z159⟩,⟨Z1002,Z5206,Z1002,Z1002⟩,⟨(R Z1517 u94 94),(R (R (R Z6258 u16 16) u80 80) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2277 107),(R (R Z7326 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R Z297 u78 78),Z3595,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1124,(R (R Z5386 u56 56) u120 120),Z1124,Z1124⟩,⟨(R u128 Z1658 128),Z6560,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2511 113),(R Z7425 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u14 Z472 14),Z3866,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1284,(R (R Z5677 u60 60) u124 124),Z1284,Z1284⟩,⟨Z1950,(R Z6854 u94 94),Z1950,Z1950⟩,⟨(R u113 Z2725 113),(R Z7657 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4901 u60 60) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1391,(R (R Z5866 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2090,(R (R Z7060 u16 16) u80 80),Z2090,Z2090⟩,(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3150 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z775 u80 80),Z4953,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1421,Z6020,Z1421,Z1421⟩,⟨Z2201,(R (R Z7186 u16 16) u80 80),Z2201,Z2201⟩⟩,⟨⟨Z184,Z3439,Z184,Z184⟩,⟨Z1030,Z5258,Z1030,Z1030⟩,⟨(R u23 Z1574 23),(R Z6314 u94 94),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2326 109),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z352 u87 87),Z3670,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1154 23),(R (R Z5440 u60 60) u124 124),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z1781 u97 97),Z6726,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u113 Z2554 113),Z7480,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4748 u60 60) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1315,Z5745,Z1315,Z1315⟩,⟨Z1988,(R (R Z6927 u16 16) u80 80),Z1988,Z1988⟩,⟨Z2787,(R Z7772 u94 94),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3211,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z932 u81 81),Z5007,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1456,Z6076,Z1456,Z1456⟩,⟨(R u43 Z2225 43),Z7279,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3493,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1088,Z5306,Z1088,Z1088⟩,⟨(R u23 Z1590 23),Z6392,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2358 109),(R (R Z7372 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z383,Z3737,Z383,Z383⟩,⟨(R u23 Z1202 23),(R (R Z5507 u60 60) u124 124),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1856,Z6780,Z1856,Z1856⟩,⟨(R u113 Z2614 113),Z7543,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z579,Z4797,Z579,Z579⟩,⟨Z1336,(R (R Z5792 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2035,(R Z6962 u94 94),Z2035,Z2035⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 Z3300 128),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,(R (R Z5053 u56 56) u120 120),Z990,Z990⟩,⟨Z1492,Z6160,Z1492,Z1492⟩,⟨Z2242,(R (R (R Z7311 u16 16) u80 80) u94 94),Z2242,Z2242⟩⟩,⟨⟨(R u14 Z267 14),Z3566,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1105,Z5358,Z1105,Z1105⟩,⟨(R Z1624 u87 87),Z6476,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7401,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),Z3811,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5645,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z1887,Z6813,Z1887,Z1887⟩,⟨Z2681,(R Z7601 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z615,(R (R Z4873 u60 60) u124 124),Z615,Z615⟩,⟨Z1361,(R (R Z5836 u60 60) u124 124),Z1361,Z1361⟩,⟨Z2062,(R Z7002 u94 94),Z2062,Z2062⟩,Z2989⟩⟩,⟨⟨⟨Z164,Z3352,Z164,Z164⟩,⟨Z1006,Z5211,Z1006,Z1006⟩,⟨(R u14 Z1522 14),(R (R Z6266 u16 16) u80 80),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u45 Z2307 45),(R (R Z7330 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u23 Z303 23),Z3613,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1131,(R (R Z5399 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1731,(R Z6588 u94 94),Z1731,Z1731⟩,⟨Z2522,Z7434,Z2522,Z2522⟩⟩,⟨⟨Z483,Z3875,Z483,Z483⟩,⟨Z1292,(R (R Z5695 u60 60) u124 124),Z1292,Z1292⟩,⟨Z1962,(R (R Z6885 u16 16) u80 80),Z1962,Z1962⟩,⟨(R Z2755 u56 56),Z7678,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R u14 Z694 14) u16 16),Z4924,(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨Z1398,(R (R Z5871 u56 56) u120 120),Z1398,Z1398⟩,⟨(R Z2099 u120 120),Z7077,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3165,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z904 u17 17),(R (R Z4963 u60 60) u124 124),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1430,(R (R Z6040 u16 16) u80 80),Z1430,Z1430⟩,⟨Z2205,Z7200,Z2205,Z2205⟩⟩,⟨⟨Z188,Z3455,Z188,Z188⟩,⟨Z1034,Z5266,Z1034,Z1034⟩,⟨Z1578,Z6336,Z1578,Z1578⟩,⟨(R u45 Z2330 45),(R (R Z7357 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z359,Z3680,Z359,Z359⟩,⟨(R u23 Z1158 23),(R (R Z5460 u56 56) u120 120),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R Z1807 u33 33),(R (R Z6765 u16 16) u80 80),(R Z1807 u33 33),(R Z1807 u33 33)⟩,⟨(R u113 Z2558 113),Z7502,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z532 43),Z4769,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1319,(R (R Z5749 u56 56) u120 120),Z1319,Z1319⟩,⟨Z1992,Z6932,Z1992,Z1992⟩,⟨Z2827,(R Z7778 u94 94),Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3236 u64 64),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z953 23),(R (R Z5018 u60 60) u124 124),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R Z1463 u124 124),Z6096,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u107 Z2229 107),(R (R Z7296 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3500,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1093 u81 81),(R (R Z5310 u60 60) u124 124),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1601,Z6420,Z1601,Z1601⟩,⟨(R Z2381 u78 78),(R (R Z7377 u16 16) u80 80),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z391,Z3760,Z391,Z391⟩,⟨(R u23 Z1207 23),(R (R Z5604 u56 56) u120 120),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1869,Z6785,Z1869,Z1869⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7569 u94 94),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4810 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1343,(R (R (R (R Z5811 u56 56) u60 60) u120 120) u124 124),Z1343,Z1343⟩,⟨Z2044,Z6967,Z2044,Z2044⟩,Z2942⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u128 (R Z3313 u124 124) 128),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z994,Z5195,Z994,Z994⟩,⟨Z1506,(R (R Z6234 u16 16) u80 80),Z1506,Z1506⟩,⟨(R u43 Z2247 43),(R (R Z7316 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z283,Z3578,Z283,Z283⟩,⟨Z1109,Z5364,Z1109,Z1109⟩,⟨Z1630,Z6516,Z1630,Z1630⟩,⟨(R u128 Z2478 128),Z7407,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u65 Z437 65),Z3830,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1255,(R (R Z5651 u60 60) u124 124),Z1255,Z1255⟩,⟨(R u45 Z1892 45),Z6829,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2693 49),(R Z7643 u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4885 u56 56) u120 120),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1381,(R (R Z5849 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2076,(R Z7007 u94 94),Z2076,Z2076⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨Z172,Z3375,Z172,Z172⟩,⟨Z1010,Z5221,Z1010,Z1010⟩,⟨(R u14 Z1527 14),(R (R Z6276 u16 16) u80 80),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u45 Z2312 45),(R (R Z7335 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u23 Z320 23),Z3617,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1140,Z5410,Z1140,Z1140⟩,⟨(R Z1756 u33 33),Z6620,(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u49 Z2526 49),Z7448,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z499,Z3880,Z499,Z499⟩,⟨(R Z1302 u81 81),(R (R Z5706 u60 60) u124 124),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z1972,Z6905,Z1972,Z1972⟩,⟨Z2768,(R Z7697 u94 94),Z2768,Z2768⟩⟩,⟨⟨Z724,(R (R Z4933 u56 56) u120 120),Z724,Z724⟩,⟨Z1407,(R (R Z5966 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7128 u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3182 u64 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,(R (R Z4987 u56 56) u120 120),Z920,Z920⟩,⟨Z1441,Z6052,Z1441,Z1441⟩,⟨(R u43 Z2212 43),Z7234,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z192,Z3462,Z192,Z192⟩,⟨Z1039,Z5276,Z1039,Z1039⟩,⟨Z1582,Z6354,Z1582,Z1582⟩,⟨(R u45 Z2334 45),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z366,Z3708,Z366,Z366⟩,⟨(R u23 Z1162 23),(R (R Z5477 u56 56) u120 120),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z1827 107),(R (R Z6769 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),Z7507,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4781 u60 60) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1323,(R (R Z5776 u60 60) u124 124),Z1323,Z1323⟩,⟨Z1996,(R Z6937 u94 94),Z1996,Z1996⟩,⟨(R (R Z2836 u87 87) u120 120),Z7797,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 Z3241 128),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z972,(R (R Z5033 u60 60) u124 124),Z972,Z972⟩,⟨Z1467,Z6120,Z1467,Z1467⟩,⟨(R u107 Z2234 107),(R (R Z7300 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3517,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1097,Z5340,Z1097,Z1097⟩,⟨Z1608,Z6440,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7385 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z400 u80 80),Z3764,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1215,(R (R Z5621 u56 56) u120 120),Z1215,Z1215⟩,⟨Z1877,Z6795,Z1877,Z1877⟩,⟨(R (R Z2654 u56 56) u60 60),Z7574,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z599,Z4836,Z599,Z599⟩,⟨Z1353,(R (R Z5815 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2049,Z6975,Z2049,Z2049⟩,Z2964⟩⟩,⟨⟨⟨Z141,Z3321,Z141,Z141⟩,⟨Z998,Z5200,Z998,Z998⟩,⟨(R Z1513 u94 94),(R (R Z6244 u16 16) u80 80),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2270 107),(R (R Z7322 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z292,Z3585,Z292,Z292⟩,⟨Z1113,Z5371,Z1113,Z1113⟩,⟨(R (R Z1649 u16 16) u64 64),Z6540,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7417,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z455,Z3847,Z455,Z455⟩,⟨(R Z1278 u17 17),Z5662,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u109 Z1925 109),Z6844,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2714 113),(R Z7653 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4895 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1386,(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),Z1386,Z1386⟩,⟨Z2082,(R (R Z7054 u16 16) u80 80),Z2082,Z2082⟩,Z2997⟩⟩,⟨⟨⟨Z176,Z3399,Z176,Z176⟩,⟨Z1020,(R (R Z5244 u60 60) u124 124),Z1020,Z1020⟩,⟨(R u14 Z1533 14),(R (R Z6284 u16 16) u80 80),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u109 Z2316 109),(R (R Z7339 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z333,Z3632,Z333,Z333⟩,⟨(R Z1145 u94 94),(R (R Z5414 u56 56) u120 120),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1772,Z6680,Z1772,Z1772⟩,⟨(R u49 Z2530 49),(R Z7454 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3884,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1307,Z5716,Z1307,Z1307⟩,⟨Z1980,(R (R Z6919 u16 16) u80 80),Z1980,Z1980⟩,⟨Z2779,(R Z7736 u94 94),Z2779,Z2779⟩⟩,⟨⟨(R Z749 u16 16),Z4939,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1411,Z5980,Z1411,Z1411⟩,⟨Z2155,(R (R Z7175 u16 16) u80 80),Z2155,Z2155⟩,(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u109 Z3143 109),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z772 u80 80),(R (R Z4949 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1416,Z6008,Z1416,Z1416⟩,⟨Z2195,(R (R Z7180 u16 16) u80 80),Z2195,Z2195⟩⟩,⟨⟨Z181,Z3432,Z181,Z181⟩,⟨Z1027,Z5253,Z1027,Z1027⟩,⟨Z1541,Z6304,Z1541,Z1541⟩,⟨(R u109 Z2323 109),(R (R Z7345 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z349 u87 87),Z3641,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1151 23),Z5432,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1777,Z6719,Z1777,Z1777⟩,⟨(R u113 Z2551 113),Z7463,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z512,Z4739,Z512,Z512⟩,⟨Z1312,(R (R Z5740 u60 60) u124 124),Z1312,Z1312⟩,⟨Z1985,(R (R Z6924 u16 16) u80 80),Z1985,Z1985⟩,⟨(R Z2784 u120 120),Z7759,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 Z3196 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,(R (R Z4999 u60 60) u124 124),Z927,Z927⟩,⟨Z1450,(R Z6068 u94 94),Z1450,Z1450⟩,⟨(R u43 Z2222 43),(R Z7257 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3488,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1067 u17 17),(R (R Z5300 u60 60) u124 124),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨(R u23 Z1587 23),(R Z6368 u94 94),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3719,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1167 23),(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1849,(R (R Z6775 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R Z7534 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4794,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1328,(R (R Z5786 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2026,Z6949,Z2026,Z2026⟩,⟨(R u49 Z2898 49),Z7838,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3263,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z986 u81 81),Z5049,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1489,Z6148,Z1489,Z1489⟩,⟨(R u107 Z2239 107),(R (R Z7307 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u14 Z261 14),Z3557,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1102,Z5351,Z1102,Z1102⟩,⟨(R Z1620 u87 87),(R Z6458 u94 94),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨Z2435,(R (R Z7393 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R Z405 u80 80),Z3799,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1241,(R (R Z5640 u60 60) u124 124),Z1241,Z1241⟩,⟨Z1884,Z6801,Z1884,Z1884⟩,⟨(R Z2677 u120 120),(R Z7598 u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4856 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1358 u94 94),(R (R Z5833 u56 56) u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2056,Z6996,Z2056,Z2056⟩,Z2978⟩⟩,⟨⟨⟨Z160,Z3328,Z160,Z160⟩,⟨Z1003,Z5207,Z1003,Z1003⟩,⟨Z1518,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1518,Z1518⟩,⟨(R Z2294 u124 124),(R (R Z7327 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R Z298 u78 78),Z3598,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1125,(R (R Z5387 u60 60) u124 124),Z1125,Z1125⟩,⟨(R u128 Z1660 128),(R Z6570 u94 94),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2512 113),Z7428,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z475,Z3868,Z475,Z475⟩,⟨Z1286,(R (R Z5684 u60 60) u124 124),Z1286,Z1286⟩,⟨Z1955,Z6857,Z1955,Z1955⟩,⟨(R u113 Z2726 113),(R Z7658 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u14 Z688 14),(R (R Z4902 u60 60) u124 124),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1394,(R (R Z5867 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2093,(R (R Z7062 u16 16) u80 80),Z2093,Z2093⟩,(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3151 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z776,Z4954,Z776,Z776⟩,⟨Z1424,Z6032,Z1424,Z1424⟩,⟨Z2202,Z7191,Z2202,Z2202⟩⟩,⟨⟨Z185,Z3451,Z185,Z185⟩,⟨Z1031,Z5263,Z1031,Z1031⟩,⟨Z1575,(R Z6316 u94 94),Z1575,Z1575⟩,⟨(R u109 Z2327 109),(R (R Z7354 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z353,Z3672,Z353,Z353⟩,⟨(R u23 Z1155 23),Z5442,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z1782 u97 97),(R (R Z6732 u16 16) u80 80),(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u113 Z2555 113),Z7489,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u43 Z528 43),Z4749,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1316,Z5746,Z1316,Z1316⟩,⟨Z1989,(R (R Z6928 u16 16) u80 80),Z1989,Z1989⟩,⟨(R u23 Z2802 23),(R Z7773 u94 94),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3232 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z933 u81 81),(R (R Z5008 u56 56) u120 120),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1460,Z6084,Z1460,Z1460⟩,⟨(R u107 Z2226 107),(R (R Z7293 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3495,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1089 u81 81) u87 87),(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1591,Z6404,Z1591,Z1591⟩,⟨(R u109 Z2360 109),(R (R Z7373 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z385,Z3756,Z385,Z385⟩,⟨(R u23 Z1203 23),Z5587,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1859,Z6781,Z1859,Z1859⟩,⟨(R u113 Z2616 113),Z7544,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4800,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1337,Z5794,Z1337,Z1337⟩,⟨Z2038,Z6963,Z2038,Z2038⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 Z3306 128),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z991,(R (R Z5054 u60 60) u124 124),Z991,Z991⟩,⟨Z1503,(R (R Z6170 u16 16) u80 80),Z1503,Z1503⟩,⟨(R u43 Z2243 43),(R (R Z7312 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z270,Z3572,Z270,Z270⟩,⟨Z1106,(R (R Z5360 u60 60) u124 124),Z1106,Z1106⟩,⟨Z1625,Z6480,Z1625,Z1625⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7402 u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z423 1),Z3813,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1888,Z6819,Z1888,Z1888⟩,⟨(R u49 Z2682 49),(R Z7603 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4879 u56 56) u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1362,(R (R Z5843 u56 56) u120 120),Z1362,Z1362⟩,⟨Z2064,(R Z7003 u94 94),Z2064,Z2064⟩,Z2990⟩⟩,⟨⟨⟨Z165,Z3357,Z165,Z165⟩,⟨Z1007,Z5215,Z1007,Z1007⟩,⟨Z1523,(R (R Z6270 u16 16) u80 80),Z1523,Z1523⟩,⟨(R u45 Z2309 45),(R (R Z7332 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u23 Z308 23),Z3614,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1133,(R (R Z5400 u60 60) u124 124),Z1133,Z1133⟩,⟨Z1742,(R Z6594 u94 94),Z1742,Z1742⟩,⟨(R u49 Z2523 49),(R Z7435 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z488,Z3876,Z488,Z488⟩,⟨Z1293,(R (R Z5699 u60 60) u124 124),Z1293,Z1293⟩,⟨Z1965,(R Z6892 u94 94),Z1965,Z1965⟩,⟨(R Z2756 u56 56),Z7683,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R (R u14 Z695 14) u16 16),Z4925,(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨Z1399,(R (R Z5872 u60 60) u124 124),Z1399,Z1399⟩,⟨(R Z2100 u120 120),(R Z7086 u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3176,Z35,Z35⟩,⟨(R Z905 u17 17),Z4979,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1434,Z6042,Z1434,Z1434⟩,⟨Z2206,Z7215,Z2206,Z2206⟩⟩,⟨⟨Z189,Z3456,Z189,Z189⟩,⟨Z1036,Z5267,Z1036,Z1036⟩,⟨Z1579,Z6340,Z1579,Z1579⟩,⟨(R u45 Z2331 45),(R (R Z7358 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z360,Z3684,Z360,Z360⟩,⟨(R u23 Z1159 23),(R (R Z5461 u60 60) u124 124),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z1815 107),(R (R Z6766 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2574,(R Z7503 u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u107 Z542 107),Z4771,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1320,(R (R Z5750 u60 60) u124 124),Z1320,Z1320⟩,⟨Z1993,Z6933,Z1993,Z1993⟩,⟨Z2830,(R Z7787 u94 94),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3237,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z960 u17 17),(R (R Z5025 u56 56) u120 120),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R Z1464 u124 124),(R (R Z6108 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2230 107),(R (R Z7297 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3505,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1094 u81 81) u87 87),(R (R Z5311 u60 60) u124 124),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1602,Z6424,Z1602,Z1602⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7379 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z392,Z3761,Z392,Z392⟩,⟨(R u23 Z1209 23),(R (R Z5605 u60 60) u124 124),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1873,Z6788,Z1873,Z1873⟩,⟨(R Z2651 u56 56),Z7571,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z591 u16 16),Z4826,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1347,(R (R Z5812 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2046,Z6969,Z2046,Z2046⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z995,Z5196,Z995,Z995⟩,⟨Z1507,(R (R Z6236 u16 16) u80 80),Z1507,Z1507⟩,⟨(R u43 Z2249 43),(R (R Z7317 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z285,Z3579,Z285,Z285⟩,⟨Z1110,Z5368,Z1110,Z1110⟩,⟨Z1636,Z6524,Z1636,Z1636⟩,⟨(R Z2483 u80 80),Z7411,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z440 65),Z3842,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1258,Z5658,Z1258,Z1258⟩,⟨(R Z1913 u33 33),(R Z6839 u94 94),(R Z1913 u33 33),(R Z1913 u33 33)⟩,⟨(R u113 Z2708 113),Z7647,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4887,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1382,(R (R Z5850 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2077,Z7012,Z2077,Z2077⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨Z173,Z3392,Z173,Z173⟩,⟨Z1016,Z5236,Z1016,Z1016⟩,⟨(R u14 Z1529 14),(R (R Z6278 u16 16) u80 80),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u109 Z2313 109),(R (R Z7336 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z328,Z3618,Z328,Z328⟩,⟨(R Z1142 u94 94),Z5411,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1768,Z6640,Z1768,Z1768⟩,⟨(R u49 Z2527 49),Z7449,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z500,Z3881,Z500,Z500⟩,⟨(R Z1304 u81 81),Z5707,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1973,(R Z6908 u94 94),Z1973,Z1973⟩,⟨Z2769,(R Z7703 u94 94),Z2769,Z2769⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4934 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1408,(R (R Z5968 u16 16) u80 80),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7137 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3184 u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,(R (R Z4988 u60 60) u124 124),Z921,Z921⟩,⟨Z1442,Z6054,Z1442,Z1442⟩,⟨(R u43 Z2213 43),(R Z7239 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z193,Z3463,Z193,Z193⟩,⟨Z1040,(R (R Z5282 u60 60) u124 124),Z1040,Z1040⟩,⟨(R u23 Z1583 23),Z6356,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2335 45),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z372,Z3710,Z372,Z372⟩,⟨(R u23 Z1163 23),(R (R Z5478 u60 60) u124 124),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u107 Z1828 107),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2591 49),(R Z7522 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u107 Z551 107),Z4782,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1324,Z5777,Z1324,Z1324⟩,⟨Z2017,Z6940,Z2017,Z2017⟩,⟨(R (R Z2837 u87 87) u120 120),Z7803,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3242 128),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,(R (R Z5038 u56 56) u120 120),Z982,Z982⟩,⟨Z1468,Z6124,Z1468,Z1468⟩,⟨(R u107 Z2235 107),(R (R Z7301 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z244,Z3546,Z244,Z244⟩,⟨Z1098,Z5347,Z1098,Z1098⟩,⟨Z1610,Z6444,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7386 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z401 u80 80),Z3765,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1218,(R (R Z5622 u60 60) u124 124),Z1218,Z1218⟩,⟨Z1879,Z6796,Z1879,Z1879⟩,⟨Z2664,Z7576,Z2664,Z2664⟩⟩,⟨⟨Z605,(R (R Z4846 u60 60) u124 124),Z605,Z605⟩,⟨(R Z1354 u94 94),(R (R Z5819 u56 56) u120 120),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2050,Z6977,Z2050,Z2050⟩,Z2965⟩⟩,⟨⟨⟨Z146,Z3322,Z146,Z146⟩,⟨Z999,Z5201,Z999,Z999⟩,⟨(R Z1514 u94 94),(R (R Z6246 u16 16) u80 80),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2272 107),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R Z294 u78 78),Z3589,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1114,Z5372,Z1114,Z1114⟩,⟨(R (R Z1650 u16 16) u64 64),Z6548,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z7418,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z459,Z3848,Z459,Z459⟩,⟨(R Z1279 u17 17),(R (R Z5669 u60 60) u124 124),(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨(R u109 Z1931 109),(R Z6848 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R Z7654 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R (R Z4898 u56 56) u60 60) u120 120) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1388,(R (R Z5860 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2084,(R (R Z7056 u16 16) u80 80),Z2084,Z2084⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨Z177,Z3401,Z177,Z177⟩,⟨Z1021,Z5245,Z1021,Z1021⟩,⟨(R u14 Z1535 14),(R (R Z6286 u16 16) u80 80),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u109 Z2317 109),(R (R Z7340 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z335,Z3633,Z335,Z335⟩,⟨(R Z1146 u94 94),(R (R Z5415 u60 60) u124 124),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1773,Z6696,Z1773,Z1773⟩,⟨(R u49 Z2531 49),(R Z7455 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3885,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1308,(R (R Z5722 u60 60) u124 124),Z1308,Z1308⟩,⟨Z1981,(R (R Z6920 u16 16) u80 80),Z1981,Z1981⟩,⟨Z2780,(R Z7737 u94 94),Z2780,Z2780⟩⟩,⟨⟨Z750,Z4940,Z750,Z750⟩,⟨Z1412,Z5984,Z1412,Z1412⟩,⟨Z2175,(R (R Z7176 u16 16) u80 80),Z2175,Z2175⟩,(R u109 Z3134 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34323 ok34323)
