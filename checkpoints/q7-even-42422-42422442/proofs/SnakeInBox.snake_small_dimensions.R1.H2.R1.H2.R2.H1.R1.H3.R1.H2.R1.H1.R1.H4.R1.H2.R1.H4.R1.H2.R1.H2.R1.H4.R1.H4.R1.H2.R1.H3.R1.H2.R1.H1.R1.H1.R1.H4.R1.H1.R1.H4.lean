import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s38227 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523817025) (lf 8707628896098669903892) (lf 57349)) (node (lf 2080612379) (lf 6198817656675055681552) (lf 2080612379) (lf 2080612379)) (node (lf 11437512781245968597014) (lf 12885426222) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 2023647) (lf 950367285326413872) (lf 2023647) (lf 2023647))) (node (node (lf 79790579942186610048679940) (lf 3309861) (lf 1098976176351641650) (lf 79790579942186610048679940)) (node (lf 6641602578041397330052) (lf 7822176175558769311768) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 2089119) (lf 116561655005256) (lf 2089119) (lf 2089119)) (node (lf 778271) (lf 7674485120582419595272) (lf 778271) (lf 778271))) (node (node (lf 25840603766799) (lf 3490127) (lf 7674638259462424887334) (lf 25840603766799)) (node (lf 59926672416805) (lf 376860) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 116007872430092) (lf 1663051) (lf 1663051)) (node (lf 1892519) (lf 792721504743063564) (lf 1892519) (lf 1892519))) (node (node (lf 10403094675) (lf 116561319460892) (lf 936852081955274808) (lf 10403094675)) (node (lf 3288670225) (lf 864783491727212584) (lf 3288670225) (lf 3288670225)) (node (lf 6510223439) (lf 14966587448) (lf 6510223439) (lf 6510223439)) (node (lf 7449747505) (lf 87970460139534) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 1335435) (lf 3350935) (lf 1062930883168108564) (lf 1335435)) (node (lf 1288081172555055126) (lf 1008885487811018768) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 35737953542185) (lf 7822284277342989189172) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564368585) (lf 1062965522482430002) (lf 14564368585) (lf 14564368585))) (node (node (lf 110512261177481) (lf 3522863) (lf 1071986464424575084) (lf 110512261177481)) (node (lf 1035920284480454790) (lf 7084369463003828371480) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630403) (lf 136353669906516) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 6567779555349635563528) (lf 942181) (lf 942181))) (node (node (lf 927828394321764490) (lf 3440993) (lf 7674638261661448142890) (lf 927828394321764490)) (node (lf 130304812884139) (lf 954868679756480540) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827885064449117683724) (lf 950349690858405902) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136354744303784) (lf 8707601870102859120652) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 117108257235091) (lf 878307492533633076) (lf 8707800059272789360708) (lf 117108257235091)) (node (lf 11289920813158069854242) (lf 7822284270745919422504) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 123709085556937) (lf 950357388916310052) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724918087124272316468) (lf 6936741461720796839950) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 9463472261) (lf 3375377) (lf 846766900637040676) (lf 9463472261)) (node (lf 123708011454623) (lf 7527172381168909221904) (lf 123708011454623) (lf 123708011454623)) (node (lf 1548443) (lf 109963377180726) (lf 1548443) (lf 1548443)) (node (lf 614427) (lf 1062965523153518652) (lf 614427) (lf 614427))) (node (node (lf 11476770955) (lf 3178813) (lf 792723698129174564) (lf 11476770955)) (node (lf 11342766245) (lf 113259898847256) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 1004393985495842824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 7674647250169005228040) (lf 1990887) (lf 1990887))) (node (node (lf 10035389090457605750792) (lf 3228021) (lf 8707800044979138199594) (lf 10035389090457605750792)) (node (lf 8707709974640019669132) (lf 7084306415907579953182) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629901) (lf 1071972719321268238) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315693645) (lf 6567833600744187363340) (lf 7315693645) (lf 7315693645))) (node (node (lf 10268893331) (lf 954873085252239432) (lf 10268893331) (lf 10268893331)) (node (lf 29140480991253) (lf 139649252048936) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 950357389050527782) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 8781496933888400261134) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 10134560903) (lf 3522841) (lf 882798996190953514) (lf 10134560903)) (node (lf 1400995) (lf 774702701744455704) (lf 1400995) (lf 1400995)) (node (lf 11658630518499183001628) (lf 7822347334334842257472) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 2056347) (lf 1099008065611399276) (lf 2056347) (lf 2056347))) (node (node (lf 81000834017453136196747268) (lf 3293509) (lf 1098968476816965668) (lf 81000834017453136196747268)) (node (lf 15772000427) (lf 864783491727163420) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 1071979315988381704) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 6272532573176966791180) (lf 6778560549) (lf 6778560549))) (node (node (lf 114909770817677) (lf 878307490117713936) (lf 8707746005082144538672) (lf 114909770817677)) (node (lf 26941189365801) (lf 7084369466302363254814) (lf 26941189365801) (lf 26941189365801)) (node (lf 131405666967751) (lf 950373880517230612) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449731119) (lf 7674692288364302270476) (lf 7449731119) (lf 7449731119))) (node (node (lf 84628054252196339615170568) (lf 17047249022) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 99517816152213) (lf 7600977387255553949740) (lf 99517816152213) (lf 99517816152213)) (node (lf 729159) (lf 122606955462698) (lf 729159) (lf 729159)) (node (lf 8523833451) (lf 6493992585651732906004) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 155659) (lf 991329) (lf 6936768486617095995412) (lf 155659)) (node (lf 1269907) (lf 9150296708473952649232) (lf 1269907) (lf 1269907)) (node (lf 12282290327) (lf 13825065006) (lf 12282290327) (lf 12282290327)) (node (lf 2023575) (lf 1062965522348212272) (lf 2023575) (lf 2023575))) (node (node (lf 79791760605869320014209030) (lf 3227943) (lf 129753110380600) (lf 79791760605869320014209030)) (node (lf 8412526040113556504708) (lf 6641602569237720039448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738222010417) (lf 8265069198701746569292) (lf 35738222010417) (lf 35738222010417)) (node (lf 1826975) (lf 7674512142180183867400) (lf 1826975) (lf 1826975))) (node (node (lf 81605370651179753903570950) (lf 3424597) (lf 7674692302657953431590) (lf 81605370651179753903570950)) (node (lf 33538124849165) (lf 954862082686615580) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 950367282910494732) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 882793497290637324) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944596496403) (lf 13087522846) (lf 1062963868517138488) (lf 15944596496403)) (node (lf 97318390276241) (lf 1144006672784932904) (lf 97318390276241) (lf 97318390276241)) (node (lf 6510223437) (lf 116012436684880) (lf 6510223437) (lf 6510223437)) (node (lf 663601) (lf 6125057700878335901710) (lf 663601) (lf 663601)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 8781496937186935144468) (lf 7158066364012550996100)) (node (lf 10805829787) (lf 7084360451406527102992) (lf 10805829787) (lf 10805829787)) (node (lf 66524279119897) (lf 112162266251316) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711950553) (lf 122608163455032) (lf 16711950553) (lf 16711950553))) (node (node (lf 7379454313395251101828) (lf 3309873) (lf 6936723459416915230756) (lf 7379454313395251101828)) (node (lf 26940786663461) (lf 9150404799263056248856) (lf 26940786663461) (lf 26940786663461)) (node (lf 55530505183301) (lf 139654620758136) (lf 55530505183301) (lf 55530505183301)) (node (lf 942183) (lf 747672308692598792) (lf 942183) (lf 942183))) (node (node (lf 9346855575561) (lf 3228003) (lf 801734195918815274) (lf 9346855575561)) (node (lf 130304007577765) (lf 1144019866924613660) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 1004396184921784334) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960491) (lf 6936723446222775697420) (lf 7449960491) (lf 7449960491))) (node (node (lf 117110136316053) (lf 13087719478) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 9371810772940340330536) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229322191048) (lf 1004406082002976804) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905641320661) (lf 792711603501269006) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 10000375941) (lf 3522833) (lf 1098968479770247204) (lf 10000375941)) (node (lf 123708011454609) (lf 7600977371862391160848) (lf 123708011454609) (lf 123708011454609)) (node (lf 16845873323) (lf 123157516910646) (lf 16845873323) (lf 16845873323)) (node (lf 1810635) (lf 1098994320172548156) (lf 1810635) (lf 1810635))) (node (node (lf 13624270987) (lf 3309885) (lf 9002803831672416895012) (lf 13624270987)) (node (lf 97318121808009) (lf 9372062965723380514840) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302198343) (lf 1004399483054063624) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 7231970428395444469768) (lf 1925315) (lf 1925315))) (node (node (lf 97316511015053) (lf 3252619) (lf 8707664940288851722288) (lf 97316511015053)) (node (lf 61026184060971) (lf 9150341752166807830558) (lf 61026184060971) (lf 61026184060971)) (node (lf 8707854109071898132620) (lf 116009215361044) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 7674638245168773726220) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671546515) (lf 13691543628) (lf 10671546515) (lf 10671546515)) (node (lf 33538930286613) (lf 1008900880973807660) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762089264516544363790356) (lf 1004406082137194534) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130791) (lf 8781713106670514438158) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 11208351879) (lf 3473693) (lf 1098971778305130538) (lf 11208351879)) (node (lf 88253503491431971867082756) (lf 918817891967795224) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559213) (lf 8265096213702441074752) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 720652915320127496) (lf 6510321693) (lf 6510321693))) (node (node (lf 112711552835723) (lf 3424585) (lf 8781496945983028166692) (lf 112711552835723)) (node (lf 26941055131685) (lf 1116985074618007580) (lf 26941055131685) (lf 26941055131685)) (node (lf 12101460473106039078920) (lf 1004384090159480844) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1876133) (lf 8781289767206029213708) (lf 1876133) (lf 1876133))) (node (node (lf 114910844559497) (lf 13087408144) (lf 9003074054247129382960) (lf 114910844559497)) (node (lf 26941189333009) (lf 8265006123018195828766) (lf 26941189333009) (lf 26941189333009)) (node (lf 131405532684431) (lf 1071972719723921428) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452495) (lf 8707745985290935238668) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 84122774184073) (lf 7084234350616960499728) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702859460773) (lf 113261241024556) (lf 134702859460773) (lf 134702859460773)) (node (lf 581655) (lf 950373881993625642) (lf 581655) (lf 581655)) (node (lf 2056435) (lf 7674584206371291693076) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 9002803822876323872788) (lf 1204357)) (node (lf 10478020865789331144716) (lf 7379454313390888255504) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 31339772813337) (lf 15033172014) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120901717) (lf 1098994319367241776) (lf 8120901717) (lf 8120901717))) (node (node (lf 92919001325703) (lf 3162411) (lf 1062952876890751036) (lf 92919001325703)) (node (lf 56628540203047) (lf 94568200896536) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187618913452080) (lf 136353133035596) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 123709622460577) (lf 765699906710355976) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 87420906365063) (lf 3408215) (lf 8781532975879558823974) (lf 87420906365063)) (node (lf 97318390292645) (lf 918834384642424860) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 1062972117002059788) (lf 1679437) (lf 1679437)) (node (lf 16711983305) (lf 1098966279404814348) (lf 16711983305) (lf 16711983305))) (node (node (lf 46732801155093) (lf 11275624488) (lf 7674728343549600366652) (lf 46732801155093)) (node (lf 105564995944616) (lf 7084369471799921393704) (lf 105564995944616) (lf 105564995944616)) (node (lf 5436416017) (lf 130856850292846) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 8707601871202370748430) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 8781587009179482718228) (lf 2483101701)) (node (lf 10671579279) (lf 7379517363785671557136) (lf 10671579279) (lf 10671579279)) (node (lf 66524279021593) (lf 123157382692916) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711884953) (lf 129757338239032) (lf 16711884953) (lf 16711884953))) (node (node (lf 1138699) (lf 3309875) (lf 6567806592340562624548) (lf 1138699)) (node (lf 26940786663433) (lf 7822284261949826400280) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747322053) (lf 1004379691844468744) (lf 117111747322053) (lf 117111747322053)) (node (lf 942147) (lf 6494019600652427411464) (lf 942147) (lf 942147))) (node (node (lf 44531361898505) (lf 3244397) (lf 1062942977796014122) (lf 44531361898505)) (node (lf 103915460010125) (lf 1144026463994478620) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 116008006647822) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 6567806579146423091212) (lf 15906726059) (lf 15906726059))) (node (node (lf 954862087250813074) (lf 954870336271843392) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1482805) (lf 112161460944936) (lf 1482805) (lf 1482805)) (node (lf 1008921229187940496) (lf 1062972118612672548) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905641074869) (lf 8781442890692871716878) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 13221666949) (lf 3227925) (lf 91270202982438) (lf 13221666949)) (node (lf 1008911880453079184) (lf 113259361976336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1400987) (lf 7600959383852160712768) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 1071972722945146948) (lf 1827019) (lf 1827019))) (node (node (lf 15944059559947) (lf 3440961) (lf 7674647265562168016932) (lf 15944059559947)) (node (lf 792726454291169416) (lf 900806791724777500) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15503794375) (lf 950362884595482632) (lf 15503794375) (lf 15503794375)) (node (lf 1597603) (lf 7674728314962298044424) (lf 1597603) (lf 1597603))) (node (node (lf 114908697059465) (lf 3416479) (lf 1071953475719856176) (lf 114908697059465)) (node (lf 25841409253391) (lf 9150359766565317345310) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806735) (lf 950352989795991572) (lf 61028331806735) (lf 61028331806735)) (node (lf 1067481769849749676) (lf 801717703244398604) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12282159239) (lf 14228414548) (lf 12282159239) (lf 12282159239)) (node (lf 64325255864341) (lf 98967589650476) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 1062972118746890278) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783927) (lf 801728704534691860) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 7305658333200028598407) (lf 3440927) (lf 882802294725836848) (lf 7305658333200028598407)) (node (lf 88255274414894044026257412) (lf 1143997876691763224) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581239) (lf 9371954901322555981888) (lf 1581239) (lf 1581239)) (node (lf 15101305045) (lf 6936606350433440595976) (lf 15101305045) (lf 15101305045))) (node (node (lf 112711552835717) (lf 3391821) (lf 8781587017975575740452) (lf 112711552835717)) (node (lf 33538124898341) (lf 918828887084204060) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027399365) (lf 1004392886252634124) (lf 14027399365) (lf 14027399365)) (node (lf 16443547845) (lf 6567707499954620760076) (lf 16443547845) (lf 16443547845))) (node (node (lf 7674638247921714299016) (lf 954870333587488792) (lf 1071954575231483954) (lf 7674638247921714299016)) (node (lf 3288719377) (lf 112160789856286) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125265038) (lf 116009618112550) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139654017663182) (lf 8781713105571002810380) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 119307817394313) (lf 819734300642738192) (lf 119307817394313) (lf 119307817394313)) (node (lf 1098981675319574692) (lf 136350985551916) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827033) (lf 1071979318270083114) (lf 1827033) (lf 1827033)) (node (lf 8523833455) (lf 6494001592850987663380) (lf 8523833455) (lf 8523833455))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 8707664924895688933396) (lf 1204359)) (node (lf 85837127663780156267462668) (lf 9371702673355143708688) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 66524816023607) (lf 9150404814656219037748) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901705) (lf 950362887414054962) (lf 8120901705) (lf 8120901705))) (node (node (lf 110510650499205) (lf 3309867) (lf 1062957274937262148) (lf 110510650499205)) (node (lf 88859811120682653817520134) (lf 7084360455804573614104) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115557105825) (lf 123159127523406) (lf 106115557105825) (lf 106115557105825)) (node (lf 1013431976714698912) (lf 936836692550746120) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 113810124955783) (lf 3359067) (lf 6567833617236861780010) (lf 113810124955783)) (node (lf 103915460059301) (lf 12214255644) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162573) (lf 1099000914021089292) (lf 59928820162573) (lf 59928820162573)) (node (lf 136354878750920) (lf 6567779557548658819084) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 83418980840614172431630340) (lf 13087637548) (lf 8781587031169715273788) (lf 83418980840614172431630340)) (node (lf 864788446778294416) (lf 9150404808059149271080) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912858316945) (lf 950352990869733412) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007157) (lf 7231871352502177021966) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630618117) (lf 3293453) (lf 765702107344224292) (lf 4630618117)) (node (lf 106113677910169) (lf 7600923328666862616592) (lf 106113677910169) (lf 106113677910169)) (node (lf 94300641436780481776779288) (lf 139650057355316) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 680011) (lf 950367286131720252) (lf 680011) (lf 680011))) (node (node (lf 5033271307) (lf 3506487) (lf 8707628904894762926116) (lf 5033271307)) (node (lf 31338833158153) (lf 9371810764144247308312) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377247941) (lf 116009215262728) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 792708304966385672) (lf 1990885) (lf 1990885))) (node (node (lf 44533509398541) (lf 3441009) (lf 8707709972986590625834) (lf 44533509398541)) (node (lf 6936768500368374268044) (lf 15033171996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 950367283044712462) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846250155) (lf 7674611223571009454092) (lf 16846250155) (lf 16846250155))) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (node (lf 64325255864371) (lf 116559507521576) (lf 64325255864371) (lf 64325255864371)) (node (lf 1745107) (lf 950352991003951142) (lf 1745107) (lf 1745107)) (node (lf 9150688575524852891828) (lf 936826793187803150) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 792727003643379754) (lf 1006706695)) (node (lf 352291) (lf 9371954874934276915216) (lf 352291) (lf 352291)) (node (lf 35738221977645) (lf 7600977398250670227520) (lf 35738221977645) (lf 35738221977645)) (node (lf 2056403) (lf 1071979320820219984) (lf 2056403) (lf 2056403))) (node (node (lf 42334217707533) (lf 3178821) (lf 846766893926121508) (lf 42334217707533)) (node (lf 90068884478223274941366282) (lf 10603446300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 1004417075240370184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 9002947931467330224136) (lf 7315693637) (lf 7315693637))) (node (node (lf 88520417976457) (lf 3539327) (lf 8707709976285125509168) (lf 88520417976457)) (node (lf 11142049619144025096206) (lf 1144001175226794014) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 100949364644900102929432590) (lf 116008409301012) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 846753699786588172) (lf 1957999) (lf 1957999))) (node (node (lf 31337759285257) (lf 15033172035) (lf 31337759285257) (lf 31337759285257)) (node (lf 64324987297813) (lf 105564659515436) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 950356289807319082) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130805) (lf 1062937482922655764) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 22541666230281) (lf 3178789) (lf 97867272749106) (lf 22541666230281)) (node (lf 99517145063557) (lf 6641584554839210524696) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114341559) (lf 8265060189303468556360) (lf 17114341559) (lf 17114341559)) (node (lf 1826911) (lf 720654014831771656) (lf 1826911) (lf 1826911))) (node (node (lf 918828891648401546) (lf 3359055) (lf 765703199876530214) (lf 918828891648401546)) (node (lf 59927477723179) (lf 109955994992668) (lf 59927477723179) (lf 59927477723179)) (node (lf 14564335817) (lf 1004396184787566604) (lf 14564335817) (lf 14564335817)) (node (lf 7449927719) (lf 8781316788803793485836) (lf 7449927719) (lf 7449927719))) (node (node (lf 3422724115) (lf 1144021517937393688) (lf 9002893911361545863218) (lf 3422724115)) (node (lf 4362477613) (lf 123155906297886) (lf 4362477613) (lf 4362477613)) (node (lf 5436465229) (lf 122607358967856) (lf 5436465229) (lf 5436465229)) (node (lf 7449976913) (lf 738678309348737038) (lf 7449976913) (lf 7449976913))) (node (node (lf 972861642219094152) (lf 927820693310242832) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1499191) (lf 918839882200645678) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 116010288349232) (lf 1728711) (lf 1728711)) (node (lf 17114783983) (lf 6494019607249497178132) (lf 17114783983) (lf 17114783983)))))) (node (node (node (node (node (lf 90117) (lf 1040481) (lf 9002776801278559600660) (lf 90117)) (node (lf 10671579283) (lf 7084261372214724771856) (lf 10671579283) (lf 10671579283)) (node (lf 11437512780695877238806) (lf 13422362670) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826967) (lf 1004410480854859824) (lf 1826967) (lf 1826967))) (node (node (lf 79791760533807327459983364) (lf 3326245) (lf 103364830920760) (lf 79791760533807327459983364)) (node (lf 8412526040113757855906) (lf 9150341748868272947224) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114259615) (lf 123158724870216) (lf 17114259615) (lf 17114259615)) (node (lf 1843423) (lf 8781289765007005958152) (lf 1843423) (lf 1843423))) (node (node (lf 43432789811215) (lf 3539279) (lf 8707655927592038826022) (lf 43432789811215)) (node (lf 33538393350157) (lf 139646432821276) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 122604942196748) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 801728703997820940) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 1335324) (lf 1062952873400696888) (lf 12013707411)) (node (lf 4362477585) (lf 927833887449923624) (lf 4362477585) (lf 4362477585)) (node (lf 5436465169) (lf 116011094507580) (lf 5436465169) (lf 5436465169)) (node (lf 893009) (lf 846764700405825550) (lf 893009) (lf 893009)))) (node (node (node (lf 1597579) (lf 3514795) (lf 1098959680723943444) (lf 1597579)) (node (lf 1288081172555055118) (lf 1116971880478523408) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 35737953542169) (lf 9150449850652492824628) (lf 35737953542169) (lf 35737953542169)) (node (lf 16711885013) (lf 1071972721737187378) (lf 16711885013) (lf 16711885013))) (node (node (lf 110512261243017) (lf 3178801) (lf 1099008062188847212) (lf 110512261243017)) (node (lf 8486322021408760414342) (lf 7379517368183718068248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 139652204838996) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 738665109437841416) (lf 827459) (lf 827459))) (node (node (lf 927828394321764486) (lf 3473761) (lf 8707655929791062081578) (lf 927828394321764486)) (node (lf 130303739125901) (lf 1008911876090232860) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 1004392886386851854) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 8781388846397831544844) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283283) (lf 12080930868) (lf 8781713142954398154832) (lf 117110136283283)) (node (lf 92487031301390908245950482) (lf 8265006128515753967656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724066449) (lf 116009483042852) (lf 114912724066449) (lf 114912724066449)) (node (lf 112434528969722038816768052) (lf 8707628892800135020558) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 10000343173) (lf 3408145) (lf 882795697656070180) (lf 10000343173)) (node (lf 106113677861009) (lf 7600959357463881646096) (lf 106113677861009) (lf 106113677861009)) (node (lf 2056381) (lf 112162400469046) (lf 2056381) (lf 2056381)) (node (lf 1007643) (lf 1062972120223285308) (lf 1007643) (lf 1007643))) (node (node (lf 13624254603) (lf 3195197) (lf 6936768495413189017636) (lf 13624254603)) (node (lf 97318121824393) (lf 116558433779736) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670170696942895236) (lf 950352988990685192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 846751500763332616) (lf 1892547) (lf 1892547))) (node (node (lf 10035389090457605734408) (lf 3277173) (lf 9003074050948594499626) (lf 10035389090457605734408)) (node (lf 8707709976289488437388) (lf 7379454321087469649950) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 1071979316391034894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 792710503989641228) (lf 7315693613) (lf 7315693613))) (node (node (lf 10671562903) (lf 13423370312) (lf 10671562903) (lf 10671562903)) (node (lf 64324987412517) (lf 819749693805674540) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045637) (lf 116009617260582) (lf 64327672045637) (lf 64327672045637)) (node (lf 8523800631) (lf 8781532962685419290638) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11208302727) (lf 3375389) (lf 936842191719497770) (lf 11208302727)) (node (lf 1466531) (lf 810731499300290584) (lf 1466531) (lf 1466531)) (node (lf 1423172670715232300) (lf 8265069192104676802624) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 9224371956932425629850) (lf 1099008066416705644) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 81000834017453136398098436) (lf 3342661) (lf 7231970443788607258660) (lf 81000834017453136398098436)) (node (lf 15771984011) (lf 900812289282998300) (lf 15771984011) (lf 15771984011)) (node (lf 12101460473106039095364) (lf 1098994316682887176) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1941733) (lf 6493893502061884063756) (lf 1941733) (lf 1941733))) (node (node (lf 114910844559501) (lf 900827137522073616) (lf 8781532981377116962864) (lf 114910844559501)) (node (lf 26941189365777) (lf 100066161770526) (lf 26941189365777) (lf 26941189365777)) (node (lf 131405666967695) (lf 1004417076045676564) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438324271) (lf 8707709956493916209164) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10330573028832560988168) (lf 684626310076760080) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 134702322573477) (lf 7822338316140471222316) (lf 134702322573477) (lf 134702322573477)) (node (lf 974937) (lf 950362886877184042) (lf 974937) (lf 974937)) (node (lf 17114816755) (lf 6567779561946705330196) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 991297) (lf 7674638249566820237332) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 86871082516496) (lf 1269899) (lf 1269899)) (node (lf 1107986125593821334) (lf 1144027563506122798) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002143725928598) (lf 1062972119417978928) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 79791760605869320014209028) (lf 3260711) (lf 134151156957240) (lf 79791760605869320014209028)) (node (lf 1368103) (lf 6715389545532692463640) (lf 1368103) (lf 1368103)) (node (lf 4362575929) (lf 113263388508236) (lf 4362575929) (lf 4362575929)) (node (lf 1843297) (lf 8707529810309797806088) (lf 1843297) (lf 1843297))) (node (node (lf 81605370723237347941498886) (lf 3473749) (lf 8707709970787567370278) (lf 81605370723237347941498886)) (node (lf 59927477723173) (lf 12080021532) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772278987) (lf 1004410478438940684) (lf 15772278987) (lf 15772278987)) (node (lf 16711999689) (lf 936836692819181580) (lf 16711999689) (lf 16711999689))) (node (node (lf 46731190509587) (lf 107213658374184) (lf 1071971067906097208) (lf 46731190509587)) (node (lf 106114751766673) (lf 7084360464600666636328) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448785) (lf 129756533358700) (lf 5436448785) (lf 5436448785)) (node (lf 1657385143260282928) (lf 6272631653468280750094) (lf 1657385143260282928) (lf 1657385143260282928)))) (node (node (node (lf 1089541) (lf 3227913) (lf 9002857866071852417044) (lf 1089541)) (node (lf 88521357582479) (lf 7379508356586416799760) (lf 88521357582479) (lf 88521357582479)) (node (lf 35737953443865) (lf 113261777895476) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272217) (lf 116011630624824) (lf 15101272217) (lf 15101272217))) (node (node (lf 7379454317793297612932) (lf 3162419) (lf 7674593222366639472676) (lf 7379454317793297612932)) (node (lf 31338833174565) (lf 100065759117336) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 116009886015530) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 6936723444023752441864) (lf 843843) (lf 843843))) (node (node (lf 26939175854093) (lf 3309923) (lf 8707664936990316838954) (lf 26939175854093)) (node (lf 103915728511117) (lf 13422362652) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871749) (lf 950356287928270862) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 7674593209172499939340) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283269) (lf 900827140743299136) (lf 117110136283269) (lf 117110136283269)) (node (lf 16308936883) (lf 9150485872852442087464) (lf 16308936883) (lf 16308936883)) (node (lf 941365585509941392) (lf 1004410480049553444) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136905641320629) (lf 6936768483318561112078) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 11074117765) (lf 3391763) (lf 765703206855852070) (lf 11074117765)) (node (lf 864779649745617040) (lf 8265060158517142978576) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1466539) (lf 136351656640566) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 950373883738456132) (lf 2056413) (lf 2056413))) (node (node (lf 13624500363) (lf 3350935) (lf 801730897383931940) (lf 13624500363)) (node (lf 11879653541) (lf 139648178307096) (lf 11879653541) (lf 11879653541)) (node (lf 6912811079) (lf 950357387037261832) (lf 6912811079) (lf 6912811079)) (node (lf 1925283) (lf 7674692286165279014920) (lf 1925283) (lf 1925283))) (node (node (lf 114908697059469) (lf 3449251) (lf 9002812845468741419056) (lf 114908697059469)) (node (lf 26941189316623) (lf 92369580261406) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 950349691261059092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 8707655913298387664908) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12282159251) (lf 13691805772) (lf 12282159251) (lf 12282159251)) (node (lf 64325524332597) (lf 11543101484) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400632852) (lf 950367284655325222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130743) (lf 738678309751390228) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 13355835527) (lf 3522845) (lf 801737501433020464) (lf 13355835527)) (node (lf 88255274414894044227608610) (lf 954846689523630104) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12685058221) (lf 116561118134336) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 6051162634893771505672) (lf 6241820749) (lf 6241820749))) (node (node (lf 95117487743109) (lf 3457353) (lf 9002857874867945439268) (lf 95117487743109)) (node (lf 33538393350187) (lf 11274616860) (lf 33538393350187) (lf 33538393350187)) (node (lf 13490512069) (lf 116009215295500) (lf 13490512069) (lf 13490512069)) (node (lf 16443613413) (lf 720657313635139596) (lf 16443613413) (lf 16443613413))) (node (node (lf 114910844690577) (lf 878294296514854936) (lf 846774590507515954) (lf 114910844690577)) (node (lf 3288719401) (lf 9150449838557864919070) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125297862) (lf 1098994317488193556) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712696983758) (lf 8781532961585907662860) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 88520954929289) (lf 7526956208386795044880) (lf 88520954929289) (lf 88520954929289)) (node (lf 134702859460757) (lf 9150539918246993887276) (lf 134702859460757) (lf 134702859460757)) (node (lf 974871) (lf 1062965521945559082) (lf 974871) (lf 974871)) (node (lf 2056427) (lf 8707601874500905631764) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 801722101290909716) (lf 1335429)) (node (lf 10478164980977407000588) (lf 7600815242275805528080) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 66524279136309) (lf 16643981358) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973385241) (lf 1099000916437008432) (lf 5973385241) (lf 5973385241))) (node (node (lf 110511187370119) (lf 3195179) (lf 1071960076145508412) (lf 110511187370119)) (node (lf 88858040197222780681601030) (lf 864774695634190360) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559217) (lf 139651667968076) (lf 12953559217) (lf 12953559217)) (node (lf 1013431976714764496) (lf 792721504474628104) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 113809185431687) (lf 3424599) (lf 8707800042780114944038) (lf 113809185431687)) (node (lf 103915728511147) (lf 927841584031383580) (lf 103915728511147) (lf 103915728511147)) (node (lf 42336231399437) (lf 1071972719187050508) (lf 42336231399437) (lf 42336231399437)) (node (lf 16711983273) (lf 6125057699778824273932) (lf 16711983273) (lf 16711983273))) (node (node (lf 46731190509573) (lf 1144021519011135528) (lf 8707746011679214305340) (lf 46731190509573)) (node (lf 97318323159184) (lf 7527091329569755938856) (lf 97318323159184) (lf 97318323159184)) (node (lf 6510223377) (lf 134154579869812) (lf 6510223377) (lf 6510223377)) (node (lf 16846332147) (lf 8781388847497343172622) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 4630585349) (lf 3195149) (lf 9002947938064399990804) (lf 4630585349)) (node (lf 10671546511) (lf 100065222246416) (lf 10671546511) (lf 10671546511)) (node (lf 94298575369917379513745432) (lf 9371954894725486215220) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 761931) (lf 130856044576824) (lf 761931) (lf 761931))) (node (node (lf 1006739467) (lf 3326259) (lf 765702100364902436) (lf 1006739467)) (node (lf 31338833174537) (lf 8265006119719660945432) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713432342661) (lf 950337595827666952) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 6936741458422261956616) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44533509398543) (lf 3309933) (lf 1098971775351849002) (lf 44533509398543)) (node (lf 130304812884133) (lf 13825064988) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 122605076414478) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 765688906225369100) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230218758660702340) (lf 1116998271643877440) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538930286643) (lf 8265069178910537269288) (lf 33538930286643) (lf 33538930286643)) (node (lf 1728595) (lf 1071972720797663268) (lf 1728595) (lf 1728595)) (node (lf 1117027414004498644) (lf 6936777490517815869454) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 13221798021) (lf 3277077) (lf 846768000148668454) (lf 13221798021)) (node (lf 1008911880453030032) (lf 9371873810140984098832) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 2056363) (lf 8265042170506912530496) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 1098994320709419076) (lf 2056415) (lf 2056415))) (node (node (lf 15944059559941) (lf 3473729) (lf 8707664933691781955620) (lf 15944059559941)) (node (lf 1400875) (lf 918821190502694940) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 1004406080123928584) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 8781532959386884407304) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 97317584773263) (lf 3383707) (lf 1098975073886732336) (lf 97317584773263)) (node (lf 61026049810471) (lf 94568603549726) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465414) (lf 950356288330924052) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307833036972) (lf 6936777489418304241676) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 6715326495144419672198) (lf 14228676692) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33538661720085) (lf 7527091331768779194412) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206549) (lf 1071972720931880998) (lf 134705007206549) (lf 134705007206549)) (node (lf 2039929) (lf 87970862792724) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1122313) (lf 3473695) (lf 1062946279820984368) (lf 1122313)) (node (lf 99517413531813) (lf 6198817661073102192664) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581215) (lf 136352327729216) (lf 1581215) (lf 1581215)) (node (lf 15101305037) (lf 7674476113383164837896) (lf 15101305037) (lf 15101305037))) (node (node (lf 774698310208405636) (lf 3440973) (lf 9003074047650059616292) (lf 774698310208405636)) (node (lf 24741897609229) (lf 11543085084) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 950350790235832332) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 666609714423037964) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674638256168252850316) (lf 10939990040) (lf 1098976173398360114) (lf 7674638256168252850316)) (node (lf 26941055115281) (lf 113260301500446) (lf 26941055115281) (lf 26941055115281)) (node (lf 8781650092016033906830) (lf 122606687879206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139654017630414) (lf 9003074034455920082956) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 720660063086346376) (lf 864770297587531792) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1098981675319574676) (lf 139649520484396) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777863) (lf 1098994318964588586) (lf 1777863) (lf 1777863)) (node (lf 14093884496544902529118) (lf 747678905762365460) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 9002812830075578630164) (lf 1335431)) (node (lf 10478164998020038557708) (lf 774698303832293392) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 31339772715033) (lf 100067638165556) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973286937) (lf 1004406082942500914) (lf 5973286937) (lf 5973286937))) (node (node (lf 92919001325701) (lf 3326251) (lf 1071964474192019524) (lf 92919001325701)) (node (lf 127005875314855) (lf 7822230218754297856024) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115489988768) (lf 136353267253326) (lf 106115489988768) (lf 106115489988768)) (node (lf 1013431976446263456) (lf 1062937482117349384) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 711647915559436422) (lf 3391835) (lf 792726996664057898) (lf 711647915559436422)) (node (lf 95119232770189) (lf 900825483422728220) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 950340894765252622) (lf 59928551661581) (lf 59928551661581)) (node (lf 136354878750888) (lf 738667308461096972) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 83418980840616371454885892) (lf 1335342) (lf 8781713131959281877052) (lf 83418980840616371454885892)) (node (lf 1466419) (lf 100066832859176) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 1004396186398179364) (lf 123709085573321) (lf 123709085573321)) (node (lf 66528306159701) (lf 8707610878401625505806) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 2483200005) (lf 3326221) (lf 792723705108496420) (lf 2483200005)) (node (lf 123705863954585) (lf 8265006115321614434320) (lf 123705863954585) (lf 123705863954585)) (node (lf 94300641436780481642561560) (lf 7527136373262611120182) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1007699) (lf 1004410481660166204) (lf 1007699) (lf 1007699))) (node (node (lf 2885804043) (lf 3178809) (lf 8781415881189735350308) (lf 2885804043)) (node (lf 31339370061833) (lf 109961363914776) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111747289221) (lf 122606285029384) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 6936768480020026228744) (lf 1876163) (lf 1876163))) (node (node (lf 44533509398537) (lf 3457393) (lf 8781496949281563050026) (lf 44533509398537)) (node (lf 8707709976289488486564) (lf 16643981340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 1004417075643023374) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 8707628891700623392780) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080579607) (lf 1144021520621748288) (lf 2080579607) (lf 2080579607)) (node (lf 33538661834789) (lf 9150593959243499175976) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728707) (lf 1004396186532397094) (lf 1728707) (lf 1728707)) (node (lf 1103514964915290292) (lf 1071934784022183950) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2617319431) (lf 3408153) (lf 801734202898137130) (lf 2617319431)) (node (lf 417827) (lf 136349106503696) (lf 417827) (lf 417827)) (node (lf 35738221977629) (lf 7822338327135587500096) (lf 35738221977629) (lf 35738221977629)) (node (lf 1728667) (lf 1098994321514725456) (lf 1728667) (lf 1728667))) (node (node (lf 42334217805837) (lf 3195205) (lf 936838887815708708) (lf 42334217805837)) (node (lf 10994736873683535806474) (lf 92362064068636) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1646665) (lf 1062965519663857672) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 8781713103371979554824) (lf 7315693605) (lf 7315693605))) (node (node (lf 97316510998665) (lf 107212047613968) (lf 8781496952580097933360) (lf 97316510998665)) (node (lf 11142328842871013457934) (lf 7084360459103108497438) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 100949364644899552838074382) (lf 122605479067668) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927727) (lf 1062926485121597452) (lf 7449927727) (lf 7449927727))) (node (node (lf 10330428896601853558792) (lf 15033983072) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103915996995749) (lf 7527172396562072010796) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406036) (lf 1004399485335765034) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114393) (lf 1071944682177413140) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 40133852274697) (lf 3195173) (lf 846774597218435122) (lf 40133852274697)) (node (lf 125906229469349) (lf 6715371531134182948888) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114341535) (lf 112163608428616) (lf 17114341535) (lf 17114341535)) (node (lf 794719) (lf 6124958618387998687240) (lf 794719) (lf 794719))) (node (node (lf 918828891447050372) (lf 3408207) (lf 6936741474914936373286) (lf 918828891447050372)) (node (lf 59926403964941) (lf 112155286683676) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027399305) (lf 950356287794053132) (lf 14027399305) (lf 14027399305)) (node (lf 1958119) (lf 9002677717688710758412) (lf 1958119) (lf 1958119))) (node (node (lf 3422773267) (lf 107213658325020) (lf 9003074055346641010738) (lf 3422773267)) (node (lf 3288702993) (lf 136350046027806) (lf 3288702993) (lf 3288702993)) (node (lf 44535523155985) (lf 116010423418930) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449976881) (lf 765699907113009166) (lf 7449976881) (lf 7449976881))) (node (node (lf 972865490711134344) (lf 1116971880478375952) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 31339772796967) (lf 927847081589604398) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023635) (lf 122607358115888) (lf 2023635) (lf 2023635)) (node (lf 1148555360443678942) (lf 6567806583544469602324) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 90119) (lf 1040449) (lf 6567833605142233874452) (lf 90119)) (node (lf 10671579275) (lf 7379409277394614468624) (lf 10671579275) (lf 10671579275)) (node (lf 12282388647) (lf 13690830894) (lf 12282388647) (lf 12282388647)) (node (lf 2023623) (lf 950373882396278832) (lf 2023623) (lf 2023623))) (node (node (lf 79791760605864921497911300) (lf 3162407) (lf 107762877497400) (lf 79791760605864921497911300)) (node (lf 8412490009117514285188) (lf 92369177608216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139650863120542) (lf 136352864600136) (lf 139650863120542) (lf 139650863120542)) (node (lf 1827023) (lf 6493920521460625080328) (lf 1827023) (lf 1827023))) (node (node (lf 43433863553039) (lf 3375445) (lf 846767993437749286) (lf 43433863553039)) (node (lf 59927477755949) (lf 819754091852234780) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893214411) (lf 950362884863918092) (lf 13893214411) (lf 13893214411)) (node (lf 16040911015) (lf 87970325921804) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 1597468) (lf 1071960072789655608) (lf 7748434236364146507923)) (node (lf 91880723694654925561987088) (lf 1008898681950552104) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5436448841) (lf 122608164274236) (lf 5436448841) (lf 5436448841)) (node (lf 892977) (lf 936836692953399310) (lf 892977) (lf 892977)))) (node (node (node (lf 1335443) (lf 3547567) (lf 7231970434992514236436) (lf 1335443)) (node (lf 1288081172555022350) (lf 9664053264) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 66524816023605) (lf 105565196386356) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564368537) (lf 1098994319501459506) (lf 14564368537) (lf 14564368537))) (node (node (lf 6198790635083801870468) (lf 3211569) (lf 6272640672762163413028) (lf 6198790635083801870468)) (node (lf 1035927981061849222) (lf 7527091320773662916632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 136354475212896) (lf 1613893) (lf 1613893)) (node (lf 827427) (lf 6936714436824497684488) (lf 827427) (lf 827427))) (node (node (lf 927828394254614662) (lf 3514795) (lf 8781442906086034505770) (lf 927828394254614662)) (node (lf 103915728511141) (lf 1116998268757737500) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114897932) (lf 1004393985898496014) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 9002749775282748817420) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190661) (lf 13087703092) (lf 9003083079038570184784) (lf 99516071190661)) (node (lf 11289920812058490978322) (lf 9150449844055423057960) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 123709085556881) (lf 122606552809508) (lf 123709085556881) (lf 123709085556881)) (node (lf 13724904574675183108148) (lf 8781415869095107444750) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11074084997) (lf 3440913) (lf 936838893184614436) (lf 11074084997)) (node (lf 123705863905425) (lf 8265042144118633463824) (lf 123705863905425) (lf 123705863905425)) (node (lf 12685041835) (lf 113261912113206) (lf 12685041835) (lf 12685041835)) (node (lf 104576584825608356753915930) (lf 1071972722408276028) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 10403045515) (lf 3244349) (lf 7674638258362913259556) (lf 10403045515)) (node (lf 11879653543) (lf 123155503644696) (lf 11879653543) (lf 11879653543)) (node (lf 8412670172895966150788) (lf 1004396184519131144) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 936823494652919816) (lf 1892515) (lf 1892515))) (node (node (lf 79724190736521) (lf 3309941) (lf 801737494453698608) (lf 79724190736521)) (node (lf 26941189349415) (lf 7600815249972386922526) (lf 26941189349415) (lf 26941189349415)) (node (lf 8117504253868195217548) (lf 1098994317085540366) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 6936768482219049484300) (lf 7315497005) (lf 7315497005))) (node (node (lf 10268893319) (lf 1144024269602144328) (lf 10268893319) (lf 10268893319)) (node (lf 64324987412501) (lf 864785690750468140) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 122606687027238) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 8781587005880947834894) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 13355786375) (lf 3391773) (lf 1062942981286101034) (lf 13355786375)) (node (lf 1351717) (lf 819738698689249304) (lf 1351717) (lf 1351717)) (node (lf 11658630518499183001628) (lf 9150512907644345892928) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1810525) (lf 1099009165123027054) (lf 1810525) (lf 1810525))) (node (node (lf 95117487743115) (lf 3375433) (lf 7674692301558441803812) (lf 95117487743115)) (node (lf 1053936882281627786) (lf 918826688060915740) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135164195684672269221896) (lf 1004380791624548364) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2007269) (lf 6936615359831718608908) (lf 2007269) (lf 2007269))) (node (node (lf 97317584773257) (lf 918841536031588368) (lf 8707800048277673082928) (lf 97317584773257)) (node (lf 3288719405) (lf 7379562407478526738462) (lf 3288719405) (lf 3288719405)) (node (lf 113813078204559) (lf 1062965520469164052) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826438094895) (lf 8781496932788888633356) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10330573028832560971784) (lf 6346364587667236257808) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 134702322573461) (lf 112161729380396) (lf 134702322573461) (lf 134702322573461)) (node (lf 729111) (lf 1004406082405629994) (lf 729111) (lf 729111)) (node (lf 17114816747) (lf 738671706507608084) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1106053) (lf 8120967233) (lf 8707655917696434176020) (lf 1106053)) (node (lf 15944730714125) (lf 756683905322778640) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953558581) (lf 14227767342) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288981) (lf 1071972721602969648) (lf 6510288981) (lf 6510288981))) (node (node (lf 84122371432583) (lf 3309863) (lf 882808891795603516) (lf 84122371432583)) (node (lf 30239724216359) (lf 7527046284777389129752) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575921) (lf 116561923440716) (lf 4362575921) (lf 4362575921)) (node (lf 12986944728738600517712) (lf 8781316786604770230280) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 87420906365067) (lf 3539285) (lf 8781496947082539794470) (lf 87420906365067)) (node (lf 59926403915789) (lf 864791188308672540) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893197963) (lf 950373879980359692) (lf 13893197963) (lf 13893197963)) (node (lf 16711999657) (lf 1062937482385784844) (lf 16711999657) (lf 16711999657))) (node (node (lf 29139004497941) (lf 878307491728326696) (lf 1099008059235991608) (lf 29139004497941)) (node (lf 106114751733905) (lf 7822230227550390878248) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510223433) (lf 129757338665068) (lf 6510223433) (lf 6510223433)) (node (lf 7852679219) (lf 6567779558648170446862) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 872488965) (lf 3293449) (lf 7674728321559367811092) (lf 872488965)) (node (lf 10805829783) (lf 98965710602256) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023593) (lf 116560312827956) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885001) (lf 122609505796152) (lf 16711885001) (lf 16711885001))) (node (node (lf 7379454317793767399558) (lf 3227955) (lf 8707610890496253411364) (lf 7379454317793767399558)) (node (lf 22542605918217) (lf 7527136356769936703512) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 122608163643452) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 7674593206973476683784) (lf 942187) (lf 942187))) (node (node (lf 44531361898509) (lf 3342691) (lf 9002812842170206535722) (lf 44531361898509)) (node (lf 130304812916909) (lf 1144024264971190300) (lf 130304812916909) (lf 130304812916909)) (node (lf 112713566560397) (lf 1004399483456716814) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 8781397853597086302220) (lf 16846266603) (lf 16846266603))) (node (node (lf 810731505810817156) (lf 918841539252813888) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16308953267) (lf 109962437656616) (lf 16308953267) (lf 16308953267)) (node (lf 1008921229322190992) (lf 1004417077119418404) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905641205973) (lf 7674638246268285353998) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 13221601413) (lf 3424531) (lf 792724804620124198) (lf 13221601413)) (node (lf 1008894837821472912) (lf 112159850332176) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1466523) (lf 139650191573046) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 1062965523690389572) (lf 1810587) (lf 1810587))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 6936777502612443775012) (lf 7453250302387237781643)) (node (lf 11342749833) (lf 86864505847836) (lf 11342749833) (lf 11342749833)) (node (lf 4899528711) (lf 116007603994632) (lf 4899528711) (lf 4899528711)) (node (lf 1990851) (lf 8707709954294892953608) (lf 1990851) (lf 1990851))) (node (node (lf 88520417992841) (lf 3187075) (lf 846773490995888176) (lf 88520417992841)) (node (lf 61026184060967) (lf 9371702681051725103134) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898083468) (lf 1004392886789505044) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307833233612) (lf 8781442889593360089100) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10671546503) (lf 1144026468625399884) (lf 10671546503) (lf 10671546503)) (node (lf 31339638464533) (lf 1144008871808188460) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 950373881725190182) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783987) (lf 765699907515662356) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11208417415) (lf 3359007) (lf 96767761121328) (lf 11208417415)) (node (lf 88255274378863047984037892) (lf 1116976278524887064) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557138605) (lf 9150593972437638709312) (lf 106115557138605) (lf 106115557138605)) (node (lf 6241820701) (lf 6272523563778688778248) (lf 6241820701) (lf 6241820701))) (node (node (lf 112709673787525) (lf 3539273) (lf 7674728330355460833316) (lf 112709673787525)) (node (lf 26941055131661) (lf 1144006672784883740) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399367) (lf 122606285062156) (lf 14027399367) (lf 14027399367)) (node (lf 15906676933) (lf 6272559594774731063308) (lf 15906676933) (lf 15906676933))) (node (node (lf 6493974569610265067656) (lf 878301993096364056) (lf 936846584397103154) (lf 6493974569610265067656)) (node (lf 35737416622097) (lf 105563719991326) (lf 35737416622097) (lf 35737416622097)) (node (lf 8191291231262545068174) (lf 116009483894820) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139654017663206) (lf 8707800028486463782924) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 88520954912905) (lf 83572547584016) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702322458773) (lf 116559775957036) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038938879508502) (lf 1062972119015325738) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2089087) (lf 8781388850795878055956) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 6936777493816350752788) (lf 1597573)) (node (lf 10478164998020038606868) (lf 8264898028930557345808) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35737953558569) (lf 17046683694) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288969) (lf 116010422566962) (lf 6510288969) (lf 6510288969))) (node (node (lf 84122371432581) (lf 3244331) (lf 1098981673909780540) (lf 84122371432581)) (node (lf 88859811120685952419553314) (lf 10200924184) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953559201) (lf 116562057658446) (lf 12953559201) (lf 12953559201)) (node (lf 8302034753247350751392) (lf 87970057486344) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 113810124972175) (lf 3473751) (lf 8781587019075087368230) (lf 113810124972175)) (node (lf 97318390292621) (lf 954863182198259740) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 1071979316256817164) (lf 59928820162629) (lf 59928820162629)) (node (lf 15369576617) (lf 6272631652368769122316) (lf 15369576617) (lf 15369576617))) (node (node (lf 46732801187861) (lf 918828892922937388) (lf 8781532987974186729532) (lf 46732801187861)) (node (lf 105564995944592) (lf 7822239234749645635624) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912858317001) (lf 950350791846445092) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443662515) (lf 747675607227482126) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 9003074038853966594068) (lf 1409392645)) (node (lf 8191075032088930599054) (lf 7379562399781945344016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 94300641436780481776877608) (lf 136351522422836) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1007709) (lf 130856849883192) (lf 1007709) (lf 1007709))) (node (node (lf 1812045835) (lf 3359031) (lf 6936741473815424745508) (lf 1812045835)) (node (lf 31339370061861) (lf 9150449835259330035736) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111478853765) (lf 1004380791356112904) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 7674611221371986198536) (lf 1892581) (lf 1892581))) (node (node (lf 26939175837705) (lf 3342701) (lf 7231970447087142141994) (lf 26939175837705)) (node (lf 130303739076749) (lf 1144027563506122780) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960662733) (lf 950362884998135822) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 6936741460621285212172) (lf 16040943819) (lf 16040943819))) (node (node (lf 954862087049461892) (lf 1116999922857476160) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339638579237) (lf 113260972589096) (lf 31339638579237) (lf 31339638579237)) (node (lf 696403) (lf 1071979317867429924) (lf 696403) (lf 696403)) (node (lf 1117027414004498612) (lf 8781451897892126474254) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 7231862348606289805445) (lf 3293461) (lf 1062940782262845478) (lf 7231862348606289805445)) (node (lf 303139) (lf 116557896908816) (lf 303139) (lf 303139)) (node (lf 1126003272882405530) (lf 9150485886046581620800) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1826971) (lf 1062965524495695952) (lf 1826971) (lf 1826971))) (node (node (lf 24740957921293) (lf 3506497) (lf 8781451909986754379812) (lf 24740957921293)) (node (lf 10994466657705893576714) (lf 927828389891653660) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15503843527) (lf 950367282642059272) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 8707800026287440527368) (lf 1876069) (lf 1876069))) (node (node (lf 114909770817679) (lf 3473791) (lf 7231970450385677025328) (lf 114909770817679)) (node (lf 61026049810447) (lf 864777994169073694) (lf 61026049810447) (lf 61026049810447)) (node (lf 100948774286038799349235726) (lf 1004399483859370004) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1067481769849749676) (lf 8707664920497642422284) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1253401) (lf 15033172003) (lf 1253401) (lf 1253401)) (node (lf 64325524299813) (lf 100067101294636) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470204565) (lf 1071979318001647654) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440393785) (lf 846764700808478740) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 22541666164743) (lf 3490079) (lf 1071953479075741744) (lf 22541666164743)) (node (lf 95119098552453) (lf 7379409281792660979736) (lf 95119098552453) (lf 95119098552453)) (node (lf 2089153) (lf 139650862661696) (lf 2089153) (lf 2089153)) (node (lf 14832804045) (lf 8707493781512778776584) (lf 14832804045) (lf 14832804045))) (node (node (lf 918813498284261508) (lf 3457357) (lf 9003083054849314373668) (lf 918813498284261508)) (node (lf 59926403964965) (lf 98959536537628) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564270277) (lf 1004393985764278284) (lf 14564270277) (lf 14564270277)) (node (lf 15369543845) (lf 6936642381429482881036) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674638256168252833928) (lf 10201096216) (lf 8707709977384637136946) (lf 7674638256168252833928)) (node (lf 3288703017) (lf 116558836432926) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 116009886548010) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983758) (lf 6936642382528994508814) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7969714099905612644488) (lf 900799095143366672) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1098977826827436180) (lf 12080021550) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023641) (lf 950357389721616432) (lf 2023641) (lf 2023641)) (node (lf 17114816759) (lf 6936723450620822208532) (lf 17114816759) (lf 17114816759))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 846758097833099284) (lf 1597575)) (node (lf 1302559) (lf 94567664025616) (lf 1302559) (lf 1302559)) (node (lf 66524279136297) (lf 7379562419573154644020) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901657) (lf 950367285460631602) (lf 8120901657) (lf 8120901657))) (node (node (lf 92919001391241) (lf 3457327) (lf 1062963872007028816) (lf 92919001391241)) (node (lf 819747502366670982) (lf 9150395792063801491480) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 565315) (lf 139651802185806) (lf 565315) (lf 565315)) (node (lf 843877) (lf 1071944681372106760) (lf 843877) (lf 843877))) (node (node (lf 7600770206283894702214) (lf 3318163) (lf 6936768498711723900970) (lf 7600770206283894702214)) (node (lf 130303739125925) (lf 918839882200645660) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 1004384090293698574) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 126459139653800) (lf 6936714439023520940044) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 83418980840616371656237060) (lf 1597486) (lf 9003074060844199149628) (lf 83418980840616371656237060)) (node (lf 30240126951443) (lf 7527136365566029725736) (lf 30240126951443) (lf 30240126951443)) (node (lf 114912858284177) (lf 950356289404665892) (lf 114912858284177) (lf 114912858284177)) (node (lf 66528306045013) (lf 8781397854696597929998) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 4630683653) (lf 3162383) (lf 801730904363253796) (lf 4630683653)) (node (lf 106113677910161) (lf 9150449830861283524624) (lf 106113677910161) (lf 106113677910161)) (node (lf 1548467) (lf 9150449851752004452406) (lf 1548467) (lf 1548467)) (node (lf 679963) (lf 950373883201585212) (lf 679963) (lf 679963))) (node (node (lf 9597722763) (lf 3211577) (lf 9002776810074652622884) (lf 9597722763)) (node (lf 97318121824421) (lf 7822338305145354944536) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172896167502018) (lf 1004392885984198664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 7674638242969750470664) (lf 1876131) (lf 1876131))) (node (node (lf 82209907429028706310520840) (lf 3482023) (lf 9002857878166480322602) (lf 82209907429028706310520840)) (node (lf 8707655931444491223180) (lf 17046683676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 1062965520066510862) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 8781415867995595816972) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691192343) (lf 918844286085726280) (lf 3691192343) (lf 3691192343)) (node (lf 33538661834773) (lf 123156577386536) (lf 33538661834773) (lf 33538661834773)) (node (lf 1990867) (lf 950356289538883622) (lf 1990867) (lf 1990867)) (node (lf 1117027413064843444) (lf 7674692289463813898254) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 2617368583) (lf 3424537) (lf 93469226237994) (lf 2617368583)) (node (lf 1351843) (lf 139647641436176) (lf 1351843) (lf 1351843)) (node (lf 35738221912093) (lf 9150503900445091135552) (lf 35738221912093) (lf 35738221912093)) (node (lf 2056395) (lf 1071986467847127148) (lf 2056395) (lf 2056395))) (node (node (lf 80999653353768227677749252) (lf 3227973) (lf 1062939679261130788) (lf 80999653353768227677749252)) (node (lf 10994736874783047434250) (lf 810740295393411100) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 40136939708425) (lf 1062972116733624328) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 720654015100207116) (lf 7852564549) (lf 7852564549))) (node (node (lf 114908697043081) (lf 878294295977984016) (lf 9002857881465015205936) (lf 114908697043081)) (node (lf 11142328842871013425166) (lf 8264952079822667284510) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 131405666967755) (lf 950362885400789012) (lf 131405666967755) (lf 131405666967755)) (node (lf 8523735119) (lf 1098955282677432332) (lf 8523735119) (lf 8523735119))) (node (node (lf 10330573011789929414664) (lf 16644595832) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103915996995733) (lf 7822320301741961707564) (lf 103915996995733) (lf 103915996995733)) (node (lf 9002984002601856041108) (lf 950357389318963242) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905708437720) (lf 1098966279941685268) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 40134926016521) (lf 3227941) (lf 936846589766008882) (lf 40134926016521)) (node (lf 99517413499013) (lf 7084306412609045069848) (lf 99517413499013) (lf 99517413499013)) (node (lf 1499295) (lf 8265069196502723313736) (lf 1499295) (lf 1499295)) (node (lf 778319) (lf 6493893499862860808200) (lf 778319) (lf 778319))) (node (node (lf 918828891648401540) (lf 3440975) (lf 792724797640802342) (lf 918828891648401540)) (node (lf 33538393350181) (lf 113254932529180) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270217) (lf 1004399483322499084) (lf 14564270217) (lf 14564270217)) (node (lf 2023655) (lf 738678309214519308) (lf 2023655) (lf 2023655))) (node (node (lf 82814444134824463330082835) (lf 100060054863900) (lf 9003083062545895768114) (lf 82814444134824463330082835)) (node (lf 35737416572945) (lf 139648580960286) (lf 35737416572945) (lf 35737416572945)) (node (lf 5436465225) (lf 122607493185586) (lf 5436465225) (lf 5436465225)) (node (lf 909393) (lf 792721504877281294) (lf 909393) (lf 909393))) (node (node (lf 972865490711117960) (lf 9663905808) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 65424767508531) (lf 954868679756480558) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728663) (lf 950362887279837232) (lf 1728663) (lf 1728663)) (node (lf 1040505) (lf 765693304271880212) (lf 1040505) (lf 1040505)))))) (node (node (node (node (node (lf 155655) (lf 8523620417) (lf 792714902036152340) (lf 155655)) (node (lf 1302683) (lf 7526983229984559317008) (lf 1302683) (lf 1302683)) (node (lf 135801968418983) (lf 1008919572671741998) (lf 135801968418983) (lf 135801968418983)) (node (lf 1630359) (lf 1004417077924724784) (lf 1630359) (lf 1630359))) (node (node (lf 79791760605869319544422404) (lf 3211559) (lf 114359947362360) (lf 79791760605869319544422404)) (node (lf 8412526037914533249156) (lf 9371702677753190219800) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 139651399532616) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 7231790284410349322248) (lf 2089183) (lf 2089183))) (node (node (lf 43433863667727) (lf 3391829) (lf 1062940778772758566) (lf 43433863667727)) (node (lf 59926672416781) (lf 864790088797028380) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 1004406080392364044) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 846764700271607820) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 10940039198) (lf 1098981670956531768) (lf 1220629)) (node (lf 106114751766697) (lf 11274666024) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535388905489) (lf 116011631378500) (lf 44535388905489) (lf 44535388905489)) (node (lf 7315529777) (lf 1071944681774759950) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 1597587) (lf 3178761) (lf 8707709960891962720276) (lf 1597587)) (node (lf 88521357615247) (lf 1143993478645399568) (lf 88521357615247) (lf 88521357615247)) (node (lf 31339638497305) (lf 109963242962996) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101272265) (lf 116011093688376) (lf 15101272265) (lf 15101272265))) (node (node (lf 7379382255801213173892) (lf 3244337) (lf 6494001601647080685604) (lf 7379382255801213173892)) (node (lf 1384489) (lf 7822239225953552613400) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 139653010145376) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 8707601867903835865096) (lf 876647) (lf 876647))) (node (node (lf 1187857) (lf 3162467) (lf 9002803834970951778346) (lf 1187857)) (node (lf 97318390243469) (lf 12885426204) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 950352989393338382) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742763) (lf 6494001588452941152268) (lf 7315742763) (lf 7315742763))) (node (node (lf 117108257235077) (lf 12215148598) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282405043) (lf 105564391079976) (lf 12282405043) (lf 12282405043)) (node (lf 123709085524113) (lf 950362886474530852) (lf 123709085524113) (lf 123709085524113)) (node (lf 13724918087123332661300) (lf 6567833601843698991118) (lf 13724918087123332661300) (lf 13724918087123332661300)))) (node (node (node (lf 13221568645) (lf 3457297) (lf 1062939682751217700) (lf 13221568645)) (node (lf 123708011454617) (lf 109960827043856) (lf 123708011454617) (lf 123708011454617)) (node (lf 12684976283) (lf 116560447045686) (lf 12684976283) (lf 12684976283)) (node (lf 1810643) (lf 1071979319478042684) (lf 1810643) (lf 1810643))) (node (node (lf 11476787339) (lf 3277117) (lf 8707655926492527198244) (lf 11476787339)) (node (lf 11342766217) (lf 136349643374616) (lf 11342766217) (lf 11342766217)) (node (lf 1630279) (lf 950356287525617672) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1062924286098341896) (lf 1990891) (lf 1990891))) (node (node (lf 88520417992845) (lf 3342709) (lf 6936777509209513541680) (lf 88520417992845)) (node (lf 26941189349391) (lf 8264898036627138740254) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707800064226900869260) (lf 1099000914155307022) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429720636300764741676) (lf 7231916387398939181068) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12282175639) (lf 954875284275494988) (lf 12282175639) (lf 12282175639)) (node (lf 33538930286629) (lf 918828887084220460) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632900) (lf 950362886608748582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114800375) (lf 9002947934765865107470) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 10134610055) (lf 3440925) (lf 1071950180540858410) (lf 10134610055)) (node (lf 29140078370853) (lf 864774695634042904) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559221) (lf 113262583201856) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 5239505895649074839560) (lf 6510321749) (lf 6510321749))) (node (node (lf 112709673787531) (lf 3408201) (lf 8707709969688055742500) (lf 112709673787531)) (node (lf 1417261) (lf 954855485616750620) (lf 1417261) (lf 1417261)) (node (lf 12101460473106039095304) (lf 950340894631034892) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1876165) (lf 7674485122781442850828) (lf 1876165) (lf 1876165))) (node (node (lf 114909770817673) (lf 10939924496) (lf 8781713125362212110384) (lf 114909770817673)) (node (lf 35737416622121) (lf 7600923336363444011038) (lf 35737416622121) (lf 35737416622121)) (node (lf 131405532717199) (lf 1062972117538930708) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485263) (lf 9002857861673805905932) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 88520954929301) (lf 684626311284719632) (lf 88520954929301) (lf 88520954929301)) (node (lf 103915996881045) (lf 9371864818334892130348) (lf 103915996881045) (lf 103915996881045)) (node (lf 680007) (lf 950367284923760682) (lf 680007) (lf 680007)) (node (lf 2089211) (lf 6936714443421567451156) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1138821) (lf 794689) (lf 8781442893991406600212) (lf 1138821)) (node (lf 33537050976269) (lf 7084306408210998558736) (lf 33537050976269) (lf 33537050976269)) (node (lf 31339772813353) (lf 1144030862041055278) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973385289) (lf 1071979318672736304) (lf 5973385289) (lf 5973385289))) (node (node (lf 110510650499207) (lf 3326247) (lf 936852087324147772) (lf 110510650499207)) (node (lf 30239724199943) (lf 7822194189957278826520) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362543153) (lf 123158993305676) (lf 4362543153) (lf 4362543153)) (node (lf 123709890896033) (lf 738678308946083848) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 113809185431691) (lf 3359063) (lf 7674728331454972461094) (lf 113809185431691)) (node (lf 59927477723149) (lf 900819985864507420) (lf 59927477723149) (lf 59927477723149)) (node (lf 8634004080183119200394) (lf 1062965519932293132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503794345) (lf 1071944681640542220) (lf 15503794345) (lf 15503794345))) (node (node (lf 46731190542357) (lf 900827139132686376) (lf 1099009158747635768) (lf 46731190542357)) (node (lf 864788446778294416) (lf 98967321215016) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 53331750363153) (lf 130856044986478) (lf 53331750363153) (lf 53331750363153)) (node (lf 8255332403) (lf 6936714440123032567822) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 8707800032884510294036) (lf 1409359877)) (node (lf 10805829775) (lf 9371756716550672252944) (lf 10805829775) (lf 10805829775)) (node (lf 66524816023577) (lf 9150593965840568942644) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564270233) (lf 129756532932664) (lf 14564270233) (lf 14564270233))) (node (node (lf 7379454317793767399556) (lf 3277107) (lf 6494019616045590200356) (lf 7379454317793767399556)) (node (lf 31339370061863) (lf 7600923333064909127704) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115943859833552900) (lf 950336496316022792) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876611) (lf 8707610875103090622472) (lf 876611) (lf 876611))) (node (node (lf 26939175854089) (lf 3178861) (lf 846770192461004842) (lf 26939175854089)) (node (lf 130304007577741) (lf 13690830876) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 950357387439915022) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 6494019602851450667020) (lf 15906726091) (lf 15906726091))) (node (node (lf 954846693886673028) (lf 954868685058244672) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8929043885775664726162) (lf 7822338313941447966760) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1008921229322158224) (lf 1062965521542905892) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905641205941) (lf 8707655914397899292686) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 11074183301) (lf 3178773) (lf 801732003874881574) (lf 11074183301)) (node (lf 1008911880453079192) (lf 9371864802941729341456) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 2056371) (lf 7527172407557188288576) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 1062972120760156228) (lf 1827027) (lf 1827027))) (node (node (lf 1155085) (lf 3408193) (lf 7231925407792333471780) (lf 1155085)) (node (lf 11879653513) (lf 864777994168942620) (lf 11879653513) (lf 11879653513)) (node (lf 13893181639) (lf 122604673761288) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 8781496930589865377800) (lf 1990819) (lf 1990819))) (node (node (lf 97316511015049) (lf 3219847) (lf 1062946276330897456) (lf 97316511015049)) (node (lf 61026184060943) (lf 7527046288075924013086) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695823) (lf 950350790772703252) (lf 1695823) (lf 1695823)) (node (lf 130307833233580) (lf 9002803818478277361676) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12282224791) (lf 13826023502) (lf 12282224791) (lf 12282224791)) (node (lf 64325255864357) (lf 7527082324569524437036) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206597) (lf 1062965521677123622) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783975) (lf 792721505279934484) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13356032135) (lf 3408159) (lf 846773497706807344) (lf 13356032135)) (node (lf 88255274414891845003001860) (lf 10200776728) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105565801316524) (lf 123158187999296) (lf 105565801316524) (lf 105565801316524)) (node (lf 6241755165) (lf 6493884492663606050824) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552868493) (lf 3375437) (lf 8707800041680603316260) (lf 112711552868493)) (node (lf 59926672416811) (lf 94561087356956) (lf 59926672416811) (lf 59926672416811)) (node (lf 13490512009) (lf 950349690724188172) (lf 13490512009) (lf 13490512009)) (node (lf 15906676901) (lf 6493920523659648335884) (lf 15906676901) (lf 15906676901))) (node (node (lf 7674566190327676371080) (lf 900827138058944536) (lf 1062947375842525234) (lf 7674566190327676371080)) (node (lf 4362477615) (lf 109961766567966) (lf 4362477615) (lf 4362477615)) (node (lf 8781650092566125297806) (lf 122606553661476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407344877774) (lf 8781587004781436207116) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 119307280490633) (lf 79167924437008) (lf 119307280490633) (lf 119307280490633)) (node (lf 846776247694688404) (lf 123156845821996) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777875) (lf 1071972721200316458) (lf 1777875) (lf 1777875)) (node (lf 8523833463) (lf 9002749779680795328532) (lf 8523833463) (lf 8523833463))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 7674647256766074994708) (lf 1138823)) (node (lf 10478164998020038606860) (lf 92368640737296) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35737953558553) (lf 7084369478396991160372) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288921) (lf 122607492333618) (lf 6510288921) (lf 6510288921))) (node (node (lf 92918464454789) (lf 3260715) (lf 936856485370658884) (lf 92918464454789)) (node (lf 88859811084653856798556166) (lf 6715425574329711493144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953460897) (lf 9371900865823608832078) (lf 12953460897) (lf 12953460897)) (node (lf 1013431976714764448) (lf 846764700003172360) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 113810124955787) (lf 3539287) (lf 8781713119864653971494) (lf 113810124955787)) (node (lf 130304007577771) (lf 1116992771199516700) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 1098994316951322636) (lf 44535388872717) (lf 44535388872717)) (node (lf 16711753897) (lf 6493992581253686394892) (lf 16711753897) (lf 16711753897))) (node (node (lf 83417800140907063963435012) (lf 11544059948) (lf 8707800054874742849596) (lf 83417800140907063963435012)) (node (lf 105564995911824) (lf 8264961092519480180776) (lf 105564995911824) (lf 105564995911824)) (node (lf 123709085573325) (lf 1004393987374891044) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224480056519836713138) (lf 6936723447322287325198) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483134469) (lf 3260685) (lf 747687708834709540) (lf 2483134469)) (node (lf 88521357598865) (lf 7527136352371890192400) (lf 88521357598865) (lf 88521357598865)) (node (lf 94300641405253634983526424) (lf 9372062981116543303732) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 761883) (lf 134154579509304) (lf 761883) (lf 761883))) (node (node (lf 2885787659) (lf 3424567) (lf 7674611236765148987428) (lf 2885787659)) (node (lf 26940786647049) (lf 105563317338136) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907571875973) (lf 950340894362599432) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 8707628889501600137224) (lf 1925349) (lf 1925349))) (node (node (lf 44531361882121) (lf 3285391) (lf 7674692304856976687146) (lf 44531361882121)) (node (lf 130304812884109) (lf 14227767324) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301325) (lf 1004406080526581774) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 7231889365801174908940) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087250813060) (lf 12886237248) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339638579221) (lf 9371873823335123632168) (lf 31339638579221) (lf 31339638579221)) (node (lf 679955) (lf 1098994318561935396) (lf 679955) (lf 679955)) (node (lf 1117027414004367540) (lf 846754799298215950) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 1105927) (lf 3326229) (lf 1071947981517602854) (lf 1105927)) (node (lf 319523) (lf 123154966773776) (lf 319523) (lf 319523)) (node (lf 1548349) (lf 109964048269376) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 1071972723750453328) (lf 1728715) (lf 1728715))) (node (node (lf 42333143965709) (lf 3547567) (lf 9002812838871671652388) (lf 42333143965709)) (node (lf 10994736874783114616866) (lf 954849988058529820) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 13893165191) (lf 950373879711924232) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 8781587002582412951560) (lf 7852630117) (lf 7852630117))) (node (node (lf 114910844559503) (lf 3506559) (lf 7674692308155511570480) (lf 114910844559503)) (node (lf 61026049777679) (lf 10603577374) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 950357387842568212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307430383788) (lf 9002812825677532119052) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 31337759301641) (lf 15033720928) (lf 31337759301641) (lf 31337759301641)) (node (lf 64325524299797) (lf 7527136367765052981292) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002018649834406084) (lf 1098994318696153126) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121131065) (lf 936836693356052500) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 40134925950983) (lf 3522847) (lf 1098975076840013872) (lf 40134925950983)) (node (lf 125905692598437) (lf 86871619387416) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953510047) (lf 7600977402648716738632) (lf 12953510047) (lf 12953510047)) (node (lf 123160135106764) (lf 8781280757807751200776) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 7527046280383705464964) (lf 3539277) (lf 6494019617145101828134) (lf 7527046280383705464964)) (node (lf 33538124898317) (lf 105557411610652) (lf 33538124898317) (lf 33538124898317)) (node (lf 13490495625) (lf 950352989259120652) (lf 13490495625) (lf 13490495625)) (node (lf 1892455) (lf 8707529812508821061644) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 13087473688) (lf 9002857882564526833714) (lf 1204243)) (node (lf 35737416605713) (lf 9371900839435329765406) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523156041) (lf 122606956314666) (lf 44535523156041) (lf 44535523156041)) (node (lf 909421) (lf 8781316789903305113614) (lf 909421) (lf 909421))) (node (node (lf 972865490711134356) (lf 918813493921284112) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1098981675319459988) (lf 12214255662) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777815) (lf 1004400585250062384) (lf 1777815) (lf 1777815)) (node (lf 17114816751) (lf 7674593213570546450452) (lf 17114816751) (lf 17114816751))))) (node (node (node (node (lf 1204363) (lf 3326211) (lf 936830091722686484) (lf 1204363)) (node (lf 10551960965571011592206) (lf 864770297587679248) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 66524279136281) (lf 7527136372163099492404) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272277) (lf 950373882530496562) (lf 15101272277) (lf 15101272277))) (node (node (lf 110511187435657) (lf 3506479) (lf 1071971071261786192) (lf 110511187435657)) (node (lf 1035927981128999074) (lf 98966247473176) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1614019) (lf 123159530176596) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 6272631650169745866760) (lf 876645) (lf 876645))) (node (node (lf 927820697673220230) (lf 3375457) (lf 7231916403891613597738) (lf 927820697673220230)) (node (lf 103915460059277) (lf 927847081589604380) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344237589254090412032012) (lf 122606285078542) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136354878521512) (lf 7674584201973245181964) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 99516071190675) (lf 819754099167117364) (lf 9003083068043453907004) (lf 99516071190675)) (node (lf 11289650596080848748562) (lf 7600923341861002149928) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 123709085573265) (lf 1004399484933111844) (lf 123709085573265) (lf 123709085573265)) (node (lf 66528305913909) (lf 6494019603950962294798) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 4630814725) (lf 3293455) (lf 90170691354660) (lf 4630814725)) (node (lf 123705863954577) (lf 105562780467216) (lf 123705863954577) (lf 123705863954577)) (node (lf 1548459) (lf 105565330604086) (lf 1548459) (lf 1548459)) (node (lf 1007691) (lf 1004417078730031164) (lf 1007691) (lf 1007691))) (node (node (lf 10403029131) (lf 3277113) (lf 6567833613938326896676) (lf 10403029131)) (node (lf 92919941079177) (lf 112160387203096) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 950350789967396872) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 8707655911099364409352) (lf 1925351) (lf 1925351))) (node (node (lf 10035389090457605750796) (lf 3178869) (lf 7674728333653995716650) (lf 10035389090457605750796)) (node (lf 8707709976289488486540) (lf 756691601904173086) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 1062972117136277518) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 9002776796880513089548) (lf 1941613) (lf 1941613))) (node (node (lf 3691241495) (lf 918844288233209928) (lf 3691241495) (lf 3691241495)) (node (lf 64325524299827) (lf 136350717116456) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728659) (lf 1004399485067329574) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 8707709957593427836942) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9597689991) (lf 3473689) (lf 846770199171924010) (lf 9597689991)) (node (lf 1368227) (lf 756688302966538264) (lf 1368227) (lf 1368227)) (node (lf 33538661785629) (lf 112163071557696) (lf 33538661785629) (lf 33538661785629)) (node (lf 1663131) (lf 1071986468652433516) (lf 1663131) (lf 1663131))) (node (node (lf 81000834017446539126980612) (lf 3260741) (lf 1071946878650089508) (lf 81000834017446539126980612)) (node (lf 11611234443) (lf 819747494782369820) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 1071972718918615048) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 6124958620587021942796) (lf 7852564517) (lf 7852564517))) (node (node (lf 97317584773261) (lf 864780748316999696) (lf 7674728336952530599984) (lf 97317584773261)) (node (lf 1450033) (lf 98966650126366) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 950367283447365652) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735087) (lf 7231970430594467725324) (lf 8523735087) (lf 8523735087))) (node (node (lf 10330573028832560988180) (lf 17046986878) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 134702859460787) (lf 109962706092076) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002017000365523092) (lf 116009885696042) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523833459) (lf 6272631656766815633428) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 40134926082057) (lf 3260709) (lf 1062947379332612146) (lf 40134926082057)) (node (lf 125906229502117) (lf 7527028270378879615000) (lf 125906229502117) (lf 125906229502117)) (node (lf 2089143) (lf 113263120072776) (lf 2089143) (lf 2089143)) (node (lf 1040479) (lf 6936615357632695353352) (lf 1040479) (lf 1040479))) (node (node (lf 1171471) (lf 3457359) (lf 6936768496512700645414) (lf 1171471)) (node (lf 26941055082509) (lf 116553870065692) (lf 26941055082509) (lf 26941055082509)) (node (lf 7969930299079227113608) (lf 950357387305697292) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892551) (lf 765699906978791436) (lf 1892551) (lf 1892551))) (node (node (lf 10134659219) (lf 107215269134364) (lf 882808885621522488) (lf 10134659219)) (node (lf 4362477609) (lf 94569274638376) (lf 4362477609) (lf 4362477609)) (node (lf 44535523123217) (lf 14161281080) (lf 44535523123217) (lf 44535523123217)) (node (lf 909361) (lf 801728704132038670) (lf 909361) (lf 909361))) (node (node (lf 1269787) (lf 1143993478645252112) (lf 1269787) (lf 1269787)) (node (lf 11437512781245968695318) (lf 1116998268757737518) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1827015) (lf 1004406082808283184) (lf 1827015) (lf 1827015)) (node (lf 8523817057) (lf 6936741465019331723284) (lf 8523817057) (lf 8523817057)))))))
set_option maxRecDepth 524288 in
private def p38227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc1444439894201ac2b4870309b10eb61d8825d24563a24027920f1d8a48ac74483b104ba0eb48d587951db20f2c91443ad88963ad413b922b1d12060c02782a70762215475e83f9075a48dc9028891102622ec91683331d960f2c2448ed90f6a1f4c21c81d5035948ee3a692398e5a1cbc331522d9daa2154916520585ce21549028ebca46f10148f1523587923b12919c04b1ce6215475e8303088a3b2a918c25d0de61e541448011075d481690282d71ce61c9c19a8ed4a45f3b54916c7851d7948ae76283c92451481605b82ed05a9215676292051d1221541db83c91d8248a621e8ecaa44f221c5f3c94f112521565f3825d10aa0af43748285001a1c04150454d857a097490482850d6a1adc2a65209801a003c15086bf05c947f6380871a9d3305e41cf48af903222ba5ebc20f016e0bdc23082d5132b488446048559d323b647568257240a3a245f38ec510aa3b549138ecb132a3ad417c8bd70056012c0298e731da2151c10780b70db2146c5e7920901c23b04418817907f6204c455839e97af3a6476c8855244e3b2c76a89951d6a0be439386f31d5a095c9028e8917ce3b1412e828907c63b040bc83fb073e22b440b889517ae0b6a4cace991db221549138ecb0de63ab45f3825d23fa3b5412e800f0096014c1728e731da2151c39b851b061e265476b52279daa1bcc5f3825d07d20a2402580531ce63b442a3851b179e0bec8f6c43f1d69215674c8ed90de62f9c12e88551d960fa4165828290ab3a6476c86f317ce097442a8bd31d6a0bdc739804b23f921565f384571d323b648f686f310aa489675a8bd38e621d3a42acbd31d5a2f9c42a8e8106a22f12911d2211061487e24f80530dea130290dc6c70e9d485e24f80530dea130a74ccead0596486a42ad2171d31207640e8854a43748147448be717c23b442e2803d24363b0412e86e9050a0a0c02583db1ce63b2c107921ea4432534448521f9d961b7424e8ec523da1f5c3d389411286205c40c88c511be1194257830f05ee144476a8eb5243b1cc43a8521b84ae48147448be71d8a05e43c683fb074622ac409893f05962f8476886dd0b8a48663eb87a2a42f054c1ca52158dd20a12909c25b000e015c1d183f90545483e3748288a40b013c902520d85962f82902cbe704ba1ba48fec2cb05091536150801705c9151e2a686490a8d2f9e12e8329064a0c9c1888ed51d9639cc75a91fd240a3b4437a8be705960a1a905c9330e8d2f9e9028ed10dea0ca476a83251d960c9c73983111d6a47f405b872705ce0ec49058e89241a3b041f18ed90dae3b647628e89016e1c9c12c82e717ce483a41cc91d107148462458b26a41f00d4107849f1062213c460893f01c2119428884c50b82067421787a6a41b00d4107849f016e09640bc82db1122204c418884f01c2066c28885c10989482e1d8872704b20f841f68ec51d823b6436b878d05b6224444a8813102e230449f88ad08c61e8420c83a0a41300e424e83e107c63a2476c820f0b8a03842579207906a23764a488dca40b0c9c73983291daa146c36c83111d6a02dc393825905ce1d1c5f3892ea40724bc3a351fd816e1c9c12c82e70056014c0278ed11d12146c10780e110622f9e409889105b52f8612e80530dea0a125ebc0b71ce60c9c05d8e8102920e545e9c4971d312d3e2e28a8e932b2f1c1a98eb50e6e3b5c39d8cd905c62f1c5a789951d5a47f475e844b1d82480c5e9847f17ae2f9c03587650ad62f82901c3fb1d8921f64a4887c97af11f4901811a932b1cdc39d8bc7169e0b8c35f899500d20a94034843f08e211f47658ec517ae046c2448ebd2407054c74c4b4f9dae3364740856f17c21d940838be709022d3a900c6db007609c28ffc83111b203840ca84ae9253205c49486b2a3fb3ab44ca835f178e478c1a5834d1d023b5c06391fb8e6e0b928fcc6710c3e1a523a9c7530d6e1d5a8fbc25900ba0d4414b51f5908247ce4a9886c94931bec38c41238dce1c62090c121002e048a521ca430b2216145244a43a3e629242bc8a42a3e7162c2c18c76a3e310b420c842f14f547be20e8431154147b6765848b1d892926524857d148147ae38c82cb0dc60d028f4c7950dca1eca8f3c70523cb1cac3ba46918d061a443fd865d0ad523ae49e88eaa3c73ab475e83451d691c8634186270b4e1a5238fc7210d6a1c7a8f0c6830b72187c30551df8d0618a434b51dd81ea19cc12844f581820c5407944eb89ea13ac30551db8e6e1dba8ecce031c02182a8ebc687090947568e5876aa3a711548e8c7eb0fd21b4a8e7c489076610ca8e6c49f0baa1bc426251cb8e6a1ccc33151c98a16198c3998572a38f18bc0fc51c58c5e07ea8e1c951120d470633685c9042646fe484894b10cd2406281851e8feb1a1c30587f50cc5208e4118900a37b189c341859b2372192434951bb8d0a133c28285950ad946e626786830b3615b23b9c6830b4219cc34947718ee61afc3b851b783c6255e436895310b1112631881fa888f21d4492895683fb111c224866283e707f42fb81f2a36b0e34142800f05c946ce372871898330e0c2c580d7027d2aa6340820123612a7654e8c19187a10446114a9d956a2aa42068a9c9833108c20b8c18a36306fc11051af817e030c33151ad8d961adc0278288a357060c1d751a984aa09b28d3c04901e9) (ReplayFast.packedGroup 6 0x9ac34f92428d2317cc2fa8690918f24dc46352538df61db245ec87b129e22f2921c0bb06a20b6291ac4850ece0482919c6710bb548be06382e4a45b127428d84aea457488443c5225801a046a470c91d11c1482691b8878a40b14bc2a08662a3db060c8f1c0490359473639387469da3134c0144ec5893a17142564ead868e02ec7564ebd84aa1b7c1ea826a9d6b02cc09580dc9d5b095417482d49d0318843054a1b8dca1c724a3c0510baa06d242ac06f054520ce02891cc904320844a343ad8e561d3a0cdced10335082e1058209005107f64a788328337215450d91e303fa066c13983ad17e939ce44a888923ed2f1623c876c97871b1c3b641fd90aa286c8f181fd17952046408800a9437215475e8ec51436122421f8eca9437286c7688eac94373b1450d83fb2455286e75a81fd10aa3af45e180c1018e39cc0b88e8102560d2c50d4bc39d6a07f442a8ebd04ba0b9439b8ed7069a2f142388bc29db31cc41724ed18582066a760c12b07093ad642a922e99af095c1fd83a0978f22144a688ab91460e123abc6ef0e9d14b6119811a83fb215475e81fd0dde3b541828ecb05de47b20fec2e703fa3b2c42a8ebd060a3b54175922483fb0b9c42a8ebd11823a24296802b006a00f47398ed10eae3b5417781fd1d691d5e29f875683fb335c66c80c103fa03ea296c2e711823a2442a8ebd04ba22ac76a830705de39cc75a804b01820a2407d83db1d820fa476c8ec519ae33645e385c50a592f1e2888ed50dae0eb466b8cd9248e2514296ced103fb14f429681fc91570b9c4608e89075a09744558e7300960a241f483db1db23b047628bc70eae144429f8ed10dba491c4a24bc78b82171476884c5893e14fc2624945893a1b742e284ae9183097402783e7051122ae17388551d7a0bb4912452b8a7614ac331489185ce1274448419b875a215475e825d03360b9c5f08ed1093a22ac14282830056012c0278e731d120bb418383031d6a3b5476592330e620fa47608ed91d8a22463aa86dd0b8a2242455c19b05ce2f84768849d075a215475e86d50dde1bcc76a8ed9060e0bbc1828e731d6a3b2c025924301820f9c1ed8e891d823b1407d85c5007a22462889247095d21864a688aa904b078c40ec82510c1066e0cd8ec4902f19742a44813903a2512352c8ad129222520cdc19b1d96482476c88551d7a12249028e73245a205c34f86a50dba3b445f0920f063a3ad491a80b705b2224440988c124a63a241f08bc6a4a739cc76583ad249f083c232481980d6182a40bd22d0dde481473988551d7a066c765848924123b641d6825d178e493c49f8287063a0f8475a92351d12096405b820f006a119446088c5118e204c40b88191122250441b82d901c21ab428887a50b8217147689251893e1312927d2051ce6215475e819b1d9612249048ed9075a014c0278ed11d12083c2e28465118a205c4a087d70f4d2f1e91686ef0336482412e8ec1178e24fc141804f07e52f1e12d922d10aa3af40cd8ecb09120eb418e8eb5246a2f1a926c06f0c15492e37d871ca48b1f5c3d0523d8df61c6a90ac8df128724dc4a1520590aa3af40cd8ecb09120eb4025893f06363ad491a8259178f48144cac99508c524fe12e9214833709740cd804b066248520cdd23d1d8a0f6c76083e71d12482476c83ad1ce600d49228be11da2127436e85c5248e12bc288819b0a363b54377921c833739cc9228be11da2482476c86dd247a0f9c7448035093a17141d683db1d823b1492384af02f21e3442a8ebd04ba3ad491a8bc70dde0a14006924b1026213c451893f0332066c3d180d7086210bc1c2524b816e48f41f38e8907b63b040bc92091db21e3412d8ec5075a097444888ab05b20e8c39483fb1dae3ab438282a0a48f05e43c6825b11b2237c40988191156214c4a192470745492620f87a2978f3b447398ed50a8e146c5e35245a47a0f9c744803507b63b040bc92091db21e3412d8ec5075a215418c833304fa09fc2368eb5246a3b5439380b70dae0b6444888951026205c418884f127e22b41d192450a22146c768849f098a1704923c7a3083e0662922cebd01be0e0c1c08b80a47b1ba491e524384ba012c1988280a47b482476c920f1da21b7424e825d05060a1c18c8331066600ac0278eb5246a39cc76a8e8904b202dc393851b0b8a0b642578891129a2362904c25d0de648f49048ecb07d20c641415209a47a2154904922f863a48ba920c069054148fe4a788a4a41348f437983ad10aa3af412e8283050a0fb41f1804b1d123b147608e73041e122412d84611182204c90488ab1d5a0fec74c523d8de60eb442a8ebd04ba3ad412c9235247a0a0c14283ed07d2012c7448ec51d9648fc739523d90aa48bc19a8e7306663b2c91a8eb504b20eb442a8ebd247a0fb47448ec5247f12245eb52359d6a215475e91e3068e48d40348e80a47b0cd473983331d963ad412c86f3075a215475e825d050e00340278e89246a12345eb52359d6a215475e825d23c60d2415087051dad0eb691a83ac926b208449a5237929a221291ac25904b63ad4915c44b1d810eb61d883ad04ba48b43778283050e0ccc0278ecb246a3a22907c25d00a61bd414343ad875a3b0476283b3241e3b2c199922c9113205c4445229913624b635988211259483e1d8825d076e0ee47448ed9009e)) (q (ReplayFast.packedGroup 6 0xe8e12d83a28743096c1d043a584b60e921cfc25b073d0a5e12b8296852b095c14a42d984b20b6216ac25905a90b6e12c82da85af096416b42dd84b20b72255c49d095512b624e84ac895f1274257426b84aa09aa138c25504e1155633e85548b9716d42e545c78b6a171a10fc681043d089634082248fe719fc3f9455b8cfa156a2acc67d0ab1154e33e85528aaf19f42ab426f84aa09ba134c25504d120564a4881490a32524428482b929220aa46dc94f11b5230e4a788c290f7253c43d48f5927a23d2423c93d108d21364a5884c82fb252c0be48f192a2244a40fc951103d238e4a888f08c8b254c32248cb9196238a41fc91d107d20b648e882c917f24dc45f4853926e214a359c94d0d6520464a68810907b253441e46b3924e1aca48ac92b0d65191648c86449227246c32245ed922a17b2488c9170bd9213648985ec909724442f6417d909a05f240fc84b02f9002e40f800a902b2054005429984ae0a62110c68104414d4630b868d8cf61a322ebc6210cea175a3e7c6870f9d4b1634192c4928b00f44a240fd84be03f2449c259112548be130922ea483097c920470984c21c22918c3e324614d3e38291da85130974144428784ba0a1a25ec49f0979130e24f84c28f2f16f43cb41858b7e0612141c25d05050a1612e82848503097414042a384be0a8a152c25f05491a6634186988d2f1a0c34b46958d061a52349c6830d250a8612f82a0853f097c14f429d84be0a722efc5b90bbd17662dc85d88bbb16e42ee450f8946143a25fc49f097d130624f84c08adb1a142b6469b8d061a6a26cc4a109b10b9613082e48adf1a142b7456b8d0a15aa2b8c6850ae115ce34285728ff71a1c3fd43af84c60eba8d5c26323554d360e38448846b1a2411a53398c4e4ce295ec7cd2579221612f88848a9b0c442a647738c4e1dca268c4d10c154d2e10f86410aa94d262828548a68f0104052534582ce02b2945c5a309fd1f3e3e7928aa6871a14267860aa6830f441ec90d8a67f07dc0fd81a125d54a7e344929ea67b13bc305533b8b8a384299cc6830ce6168434a5297a52e23c299bc6e90e394cd60e381f8a6671e643ee5331920e138a997c505265b19cc2cb8542a597169412549258d0206ec11048e984ba4b2a46bc94b11d121d643a8925092121ae46b886a90db21b41b38953119a1242456c94911594cae433885d03b54ca647c88e4a64f03b401445c98b6a1722992c0d7042d4c8e0c6866d0f3e4a52990c865119d4c7e26484e6913b24f444e835ca63b23e442052f58cde4bd298dc6310fb94c6637f860aa62f1f1c3ee5315894e138a989c19504294c2e1f8930b07e5100643888b70801206e005891d10354c4637186d2a61f06ec0ef530d8b6a061c2e5530b809e0a128d8c68123614c2643288429093235c424530783b6217442248f992a623e276cc04101e507961308ed883b707942f281daa5cf1a0c11d92e6a60b217446853038b6a18440ca879f0cda172a2ebc5b90bad4c0606b857b027d47ee2dc91fa927724f449d52ff8bee18243ee52db8c264b6a97ed10b0a323ca2086c1c30d1208dc11a81fb03ee04340cf92ea9143235c45052fb851a100297cc93d11394bde0c782148bb716e42ed41a38356068c01452f581ae084a979c5050cc54bc634192e6a5df158c09052ed813e4712975c095011a00a2974c5b5094e171a45ac95311694b9e3158696a5cb1324487c953121e17b2971c7cd0f9e1b4a970c3bb207d4b7e4aa88ff927a23fa96ec07b03c54b6e0c781dea5b3035c78645db8352176a96bc3a708154b562de8662a5a71c0438e52d1a35e00a2967c7cb0fb94b3603d81dca5971ba414152c98c2a163c34652338b7248ca43bc8d710ed4b1e8419095079e4102962c6730b4a1a5245bc94b116d21764a5885ca5871f243e286d2928325244a052a3a54621b2960c7e50fc61b4a95fc049035a007c07d52bd8b7a1f8c3cb52bb86aa456a95cc5b90cea176a95bc5b90bb5175e25885d6a56b1b8c3a752b38b72175a958c215255f219442d52ad840206ec93e8220815f255c0ef40ad815a003405752ab8df64aa6371871ca54f1eac3d786d2a51f063c2da928ea54b18c40fb52a392a6247a950c63125114a6e341929aa53f08140868234a52b184c2da9294924b249446a529d8252084a94dc6230ce21a5a94cc4e9120f241c94bc95111cd4a36318928c9213252c48452958b96077c949c90712a2216a948c90712a221ba947c5cb1212252c4338214a51b08e40e181f6a5171bec3fd5289838e07da943c10302814a162dc87ad23961b4a941c92510e921964a88864a50321b44a988cca4ff0804554927d842a49ee436895310c547e634191f8a4f31f1c93bc7b124eb188c3ee426d807e09b28fdc67509621762384c0c123f51c1e38487070c1549ce39b876c90ab097c3848854a4e31b2c35f8063054149be02480faa4db0304079526b90c221e2934c6e30e35499e372871aa4cb0c5c5e9526385ce1d3a930c6eb0e9d49660a480f2a47f48fc43d40fd8e02496207cc0f9001e03f292fc6bf0e9d4976316860aa4b718c40fc525980d20a9290dc6b92435495e3718701058a1c6a92ac72b0681224e394835501760b62442c701058a490234ec05d06a2095444282970d3a1a9c135922b2485221612a8885110e25344a788791126) (q (ReplayFast.packedGroup 6 0x4edc437549990de035c33793b6a927187c33892b329264adaa4bc37b1e015256103824ca92701440d65491801a03d2a47c50d005147ee31091faa91b012402685d8a91723fc2f654538096514aa44c0bd023d521e32e8542a90b135c089856ca807500c255536384064d8aa1bc0d3286d520e02080f4a903140c2ab41cd8ffa29620e4c1cd03914a162c2850309924a12a38c67328e151fe06b8eea815f063c3098201015d51f62cf8698a8f706fca34c4c928d151e63fe8a70a8ef1ff452e52e58cfa4b92a3ac8d709c551ce31385a70d3523ae33e84c911d551c62d28698a8df187403d937ea8db1b1c3a8546b8a1e198a45cd283117151a60839425a84a087a9fbc66b094e4fda057c1bf015e46c29d6c4c92759519e43e8834a8c35184a349467223a0c24797546985d20bfc17e8f34a8cf0bc41798f44a8c351848618f1705ee42baa30d4611e2a0c0c85a546585d20c0417e9138a8c70bc417a9158a8c30bb41758f1ca8bf05fc0e9545da2ba3d3c17b9126a8b7013ca2cc6f30511515e0dd80af124951560289250a75b01ec9d644ed89f213b430554518dfe1bf430546678cce172a61bc585253130ce335852326e2172a617cc2f28a2200c61b4c2f98661ff461754538dde0cd4144545190121ff461941df837a077aa27c4a70b9151363cf8a2ca89702ec1a382d483cb0c8c0f25449870e0d0aa23c2e10da551163cf8ac29dbb2f9c4524e799dba39e409a8f7ca83f0634a0f544390ca085aa20d2a3282d06de2818107273106c60db8011036150ae38082a4a6db2fb45488bd915e650ac9b6824128822d4c3fe936d049228745f8929d0f324d5e31492cea53b06ec1008613031e19b49ab85cb120a24348f9886b253a087aa20cbd908f22fcaa1fc2010c26063c33686290f961f743cc85cb120a47cc49253738c1e4dcaa1ec2212522172a9b6ca9104820924a1c8613031e19b450e8b5317aa08040dd87c3155221bc438886510ba084c0ee80d726da2f943b98bdea877219410a543988ea2fca4abc957155150de06b80d10956002e465800aa86b012c07946458a261912a19c0c7005150c61b88140a85f1c5c2d847578e621d5aa16c16b0a8950ae5ec847528532fcca13c80317dd50969cb8558a847192434954218f2a1ee2a0fc41103bd507606082e4916b22d442c534780c64d1aa0dc107043d506626481050ab1505e333868c8cf747cc48f867aa82b17cc2b5541386e204040a054118df61b94369540f82020892a06d2c10ff5502e0258288a8131c3c38a86d2a80f1bac39586d2a773040c9dc8556a80b040c10f54039196220aa00c7690ece1b4a9ffc4a7032a252a9fec19526614fd63fd875927ea1562102c029022f081408b8234a7f7080411053f989b2182a9fbc5c726e214929fac90310ee088a9f9c86323e623e49ddd3bb043d4fc6980877b0a454db62da8681037e46c4437936d10e1231649488c4a7df1b948d986c10f694fb60e280a8a7d702f407953e98dfe46ca9f3c1c703f54f96267856aa7c74a7c74c53e1840208529efc091038a496a9eec7c50f2d4f6e30481f6a7b3197c2a453d78de2130a9eac4c926954f4e0898028a7a3130c3768548a79f01a415251b5899246d29e6d2a30d194f2e04e81f2a7931f1c3fd53c7813a07ea9e2c5f30c0e07e29e1c7130da54f0637a9250a3d30fbc8f483f6a77f18240fd53bd838607ea9ddc5e90aa94ee6320821ea45b187c91653b790ca084a9dac67323bd4ece0de841f25b54ec6252851ea533129c33592990b914ebe02684c0a75b06ec08181dd10ba4e1a9d5c4c902064ea49c35357a6ae172a9d4c8d709cd4e9e3138696a74b19742a553a3819e152a9d0c8f510d14e7e38b8713098146d608191b4a73b029c9cdc01903594e663fd8759044a155c9cbc8ff10e54e560c89294a61b1e649865393808e01042a353918a860134261538f809203ca475c5ed11d6139a9c6c043014d4e2e00f81ac920f241c2e3538991f215629c3c87111fa46d29c2c5e909c9159e8e585670a1d4e0e267856ca70314242a2537f837a107c0f1537d899215529bdc047097d4de6283866283a302f407d41cb83a2072a9bbc6290d254dd60dd8201043d4dce25385c90a3a4dc647a890aa6df157433153318cd6129c99885c8a52f138c94b851c83930724014536da386213426e85c8a6d71bc426053698a0a15aa3dec7610ab11ede3de86b90f6d4d9e314869aa6cb19042aa5363839206129b0c70505494d7e8e5876ea6bb177c90f83f6a59319bc0c792db094e4b2248ac81b12294d6e3138692a6b31b9c2605357a52607729aac6710c3e1a4a9a9c0530dea0a229a5c5030aa54d0695992b70356130299fc5050ad94b2694985c8a55b0804492528f8ce61a4a942c75d0aa5491e37384bca487205441a522d8ce21a5a909c043008e1762900c0650c1547fe25c92b2a3df133c27f41cb839600a28f5c51d0aa623e44774891877222428ebc7a9250947268f5871ea38312748ff51b58cfa4d2a74cc625267d2f5e34092ac92a719b494749518772491a4a7c25f2425253612c8bd6929716d48e04949871646d249ec7c325f524de34291c892571a248eb492787ae4d0233dc67b259109b6370826c923b095c921491b8db248b248cc42d23dd245e12d8e989227095490042238d02088a149c2570525) (ReplayFast.packedGroup 6 0xfb422a831105be12141fc840b2a025484a6986550c06061434186890be2356c6c28dff1a6e093c128834f03f2262c9754d5b8d061a246ad8df71af235546968179073e094401a820f016622c4093883901b9356e2448d331ab60d3c1078adaa9a7391ca978e0e975309cc23586850caa194c30086870c061a245a08ba9173e534c1f1845517021214083876508165404a908d42a9a709cc3418ba30be21a1c5d486010ffe1f745d24a878d06201c5de49938d0e180c2f88a19150e264c97581f89d7b016ca944ead80c61c141504cf58d0a1a240a7812085af11ac16b4ce9901e201465342d78d0a1a1c67495070d0a1a1c3b882d699cb016c14c48018d0e1a0c34ec801101a329a16bc2e719ca33a434e83b129a600c41348879246e545c91082d706461e1472f42d786be0b9c19d83391d7a542c67a91e51baa016c14b86a705ad33d6342868919ea543c7568d42aa1747946f84ebd8d0a1a248f380bd024a048403481471ae60d146bb469d99d233941af94d32a2e0ec475e869d0671479e34286871a32479ca858d29068a3492a85c347069636ea68ccdf1068e350a34ecc0b1be23384a8582e71a32350c34e8dd50082018c16380a909f63964099951a9a331a1434480bd1a31543e39586850d0e543a75ecce91d7a0c8c8f28d149d7b33a4672835f2a2e3af41a1552f891238d2a96c6850d12017c0924ebd9d7a302c670950b82b2364275ec6850d06302c6708e5f0f0e3964731c4fb0b5d37b639482d89a330514a854d0b8d0a1a241a4834d069e36ec6948cf580d202f40924ce98efe3396a6983b11a1633a443c92371a320c5c18a8d1119ca33d4a9087771a29339618a86850d0e37b467295071c9f01741ab95289bdb0c5434286870d12031c09081250716015c242877107f2345437c82989a33342c1d894d319d221e491086850d0e1a24a95838b092e048468c8d3f8ee2364268cc2e71a32224c672832f0eee34fa68cccf9065e1ddc6f64d0ba9a6545c17383b10d0a1a2467e8dff1a320cec6ed8d0b10f248dc9108c0b1c1e224c69680bd024a01a402b8dbf06a654a268cccfd29a60b9c1918d189acf018c0144d199bfe34641d88e0b0db609ac43f88c708c637fa68cc48b1bf5342e12a85ff0c02180c2f8826d04d23af48ec803b1c2614fc4198d5499d30954173826d04d209ac018803b0dbe1b6c6b3832f1a1632c4674952d1a31359e66e8d671cc6393ca96c5d529d554760a48120a9a7545c678951d29a5479637d86850d0e4792a69d4d308d654aea88892aa9a7366c34286870d12121c23694d307160e1c09087711a4636d41aa8b3f1419534e6cd82e70d0a1a0c3448d9f0676302c6da8729069254ac0908d2301763b7409994d31b5954ae1a4872905ce1a14344812701ca3b741c280050176229c6918889024a01a46cb95298df20a5a605c6850d0e1dc25acc6850d0e1a245ac8c0b0206289aa93c7291db954963a486d2aa4702f408e551daa2e33c418a8d9f064654746d855218d0a1a1c39b950eaa3b54743bac6850d0e1cdc37d8774aa3f0564168551d8ef636d2a8dc6850d06284c2c08a14aa33076454255118caa194ca88551784e6544c40195158d062ef2a89c6871781505e3069416aa230e9c22a4b3f8d0a1a2459f81031705543e3828774aa1b1f4c21d4b9b87f62e6aa85c05f02395426a848ddb064e33e2a84c311063633f2a83c7711a293b7676e8384aa0b1c149205503806e09a2a80c6850d12031c0348124a9ff0f241e690eaa9fb07a4a2f54fb806246a2a7cc06f00d215b2a7bc731062e48ba76ecedd05b153d604294f3919620ba809d4f320260f4c86554f3877a0eec7f252c58c560914962516d8c121fec38284090549407e3ca83ae9fd33fa480f90db078245b2868c041028a529280bc3cd076e42fa7f4cfe9202e0f348684fe9876a0edc7f450d3a9e60f341db90d2a9e743741e0916e98ef162463b54f18af215f463c4c778b02163463b54ef8e561d32a76d02f21de0f348c454eb89ee1b9c02384c2a9d3172c8df92f4a7ef183c9fb52a38bc217a434692a30441539e7a290c3061a4562a72c78d19ad538e02386e709ee1302a70c7310dde0c743a854df8636012c07d54dd82b2059c2a254db802600840795225a44a03d2a62d4db298a3cd417a8f1ca98b0beca6254db9ec6439c1799138a9b3536417b83092171536679d82f11e41535e007801f035d53560068019035d089e11380c50235534e29c85aca9a307b405254cf808a53363778284a8831834a2054cb81ae050aa64c5970d25531e3798282a98b0c3485a5443a88621baa61d1af271d530642d88650421429e88182f5214d52fe04d8091005152f617a8fd8a9770b2414054b9a97252ec17a82f31ea952ee86982fb1e3152e689590b1061a3cc2a5ad4b52972452417490d2a9730bbc17a90bea96f007c0da54b5a256446418090b0a96752cca5a90d707a23f8aa5ac3cf079a406aa59d17320260f6486554b1a9623c641748f40a9630bcc17690bea95f3cc488c82ff216152b63778282a79f01240da46378cde036c10c421b8e0a4f3a108c2110c6e086aa55c5570c661a32a54c0b10051529e02694a5817a03d2a51c0c101e9528602785dea93f013c02985d8a93b1adc3b746398c72154aa4dc87311fe21c434081030992213431c8554a76f)))) (q (q (ReplayFast.packedGroup 6 0x33244ca9509016600b40948c0708c923263ee871a88cb119406e88391191301e3a38ba91c1e37ec0bd8a0d0d0a180434385f1041e35541f68e130fba1f5c6548c130eca326a4cac99511252ea63ba817b054e54843828ba88e8f1d1c3ba4bb5892e35da5d9c75d18111d1e1d8817b0e8e05ec15387011753544414f4883854e220c71a47478d0a1a1c3b8838b054e0b9c1888317062a1d1c71a8db511070ae432a8ce08e8f1c943bb8db08e4b1a143418ba91c62340c39286db006e09c444189350e8e144428c85ad1c592ea615382b90caa1a143418cb119ba00dc39286db04e2220c49a87470a2214642d68cd897070a9c6998d230572195465a4775967e1dd40bd86850d0e1dc45c1838b17522ecc24b8d1e97671a143418b5996b21d744018c069753125c6c84b8397062e146a18dd506a237c25c2cb8506ae0d4c6944b859a4a0d546dd4b8386220c5c5a28b4d969a1ddc6e84b4d86ae34cc1558d22968b375471a82ab1b691dd659f8d2d1b7e2d141ab83511c1e1dd46ed4b458d0a1a1c5a287711c1d2d1659f8d2d02f6283424382e7076226544499509168a35541078b00968b36fc6fd86010c060f846fb840b07f62fda59fc17b0d0a1a2407f812107162cfc6df8dfb05662d12329c6530c022d1e1d58796967f0a9c59f8a871a592d16664814d1af12cfe1538b3f0e020a840318d33057632d259fc2a7150f1c049204a1997f6040c50f4a13808602a2506ca19142637ec15582b9141928661538d9f1b4a0abc15d8d970caa32f2509c2a705520ad415b8dc50caa333a506c2a71b7e19546644a0180c60a82461c0630539229e6858d188cab018c16bc701054105ee16b846b0caa230c453817b141a2d3434286870d060e7c3b88e0f0f0a200c72f8b85063a479a1cfc6850d0e2e0c1cf8b8882f7230c0bd846b09360b5c23586551186229c5008a1702aa286416b86551186229c30085f115d6083c5098d550f12358a50cc46b118637fc3c48e3e94270fb43ee86832a262efc3ff8bbc94031a14344812714020484506cd37141a0fb45d48d1c941b34cc30085f11a8e1f7465648c38caa05ec34286890716125c09088c31a3e28065a28b3e91871a1434387710d12048450c8a0d1402284c5c181071a85229e32a817b090e11ac16b80cf05ce1a14343868906722a1c09080c7024a54b4093844b168e229c1c28771073e36440aa87891cb10e7e3428687073d229e02b8127090e0ec445388a510fa20ac46195031b5232f4230802d0102021410781d51ade35340aa94d507e236b42ea84df1b552d1e02b8127090e0ec46cf8dff199200dca81887f1102231c41684610102021410781d51af235540aa94d507e2381c2ea84df1c052a1e16b865502f60b9c1d886850d0e34ec5a68bb50ee2121c34286830d122a1c4018b47020e2eca5dac2e71a762d345c386850eca2ed25a6c6850d0e1a245a68bb7020e2e225c1c75f0eba2e0a69dc4871a4634b4a81887b114a34ec3428687070a1dc46a1839f8ec20e7a32ac17b08d60b5c06782e7076209cca24838706724794a878655247e350a69dc6850d06049c09a8139196a398c69d523f8efe34b232ad23f2a0622044168839006e1a1434180b30caa5454095834b069e037c6ea85110f12396416385a919c2136ca8bc05901095456059923f2a062204416883910f248dc01b80cf0d0a1a0c3448e0f1c9e36fc1638cc90252016404280df0102136c28881d51af209342d481708cab48fca81887b114a2204416883910f248dc01b8487150e3b047278dbf058e3b04664812900b202040ea86551af148fe6cf8db51a460d3c91f550faa02031ca9682d0a47f36d46cf84870d0a1a0c0598ec10256229c45188a5111220ac41e81fd1c9e365c1638cbd005a016404280df0216136c28885770b5236b2543ca871c1d48260ea80809c7704a470dc0590101111e22387f2968b1a14344810502022d1270bcbc11a7f200c5de4cad8fae2efa5d4c20f15d52a1e6da8d432a0648fc760467987f62b7a32ac6551a5a32d409a83848cab1a0c344824d0166033c3428683024e05c41c280df1992144402c808509b616a2328d2091c9d05ee0bd846b05ae033c328865508d654ac33c8a8713160e244079514950f0c5c4c9c6850d0e34fc3c7c7771b1919e632882d705ce0ec434286870d122e9c33c8389131604843b88d6f1a3e3644a818879246e393c1628d728cf305ec328846b05ae033c32ac44b067105ee0bd868318de05ec3438645900631d20bdc17b12550e7e3af8bb682f705ec2358e1b0916385a0bdc46b2a560fe432a865105ae0b9c1d886790c02180c1f783f10816061ca8095211316049c4c98da9195a34dc01b9503016621e4440886110720e841cf80df01ba1e3c0bd85110cde085441988630c8a38ea4c9c993091612346fd4993862e122c71887771c69262e341868904a1195623589928ca32ea4139825d08d60b5c06786550ca6262c22a83e1075219444c9cd8509163602328c6550ca21a0c30186890be2093c12881d503f2049c0a680cd150e264a4c5c98b2a17112ca6955078d06180c34485f1049e094404681f8a9a7180434386030d12102c242498b8ca6262c170827304fe0974300844b0f2e1c046adc2a1003a1b4a4c5cba904e6097423582d705ce0ec432a86530c021a1c301868907c6) (q (ReplayFast.packedGroup 6 0x224000808a895316143a084a90a394f1e0e393c6a993261c4c48028a977071404981f4a91f16749c154638b3e1a542f985f70ada197c11a544f8cd6513a992c66f2649507e0de941e986f183c61b52998c1e4a62a2dc60f266133d63988cf4a8831604a78543d80865342a18c3b929c9509e1e894fea7c30ba4a3153c3837e503a9bfc61d26fd16de33493e082fb16dc0be481f8b6e207a71fc6871c7d2e0e3788b829b770b0c6dd53478df649a2996c673299145b6036916ca6170184a7e52eb8182537a94fc045297549ae314931684db0954136491b8072246a5c2c61f170948fe1f6945aa3d71c0c3b745718ae215bc26b948ea3cf091c9164e818b723a022b3c6630192159a8bfc50323d53f1e1fb83ef0f2a1eca731c2070469397e03d94309cb308dc0e181fb253e4baa71fc5bb094218c43e3860a9c6b460c7ac851b22fd38c64cc8745139538b60818fc69c53127c251932c9c37187c33892b29bc3128c36484a10d86167c6f04e13893e128436186bb0c4e169c27f80a10e35383e1c58e0b88da126a703c6730d2d380e3ae94249bf7127c36686bb0c4a176495981a90f6937c60f4860a9bc31db42b54dd5a966408c1da8fee9b6b1db42b94db185920a126d6c38b0935369613294c5061653626cfc4510cc5366e6c891310602446a6c8c2e905ea453a688c66d1a2136367a18f5b05de3cca6c2c2cb261534de1658cc099bb337440786d31a6e26e26b9c6230bb1353631885bb09421f2c0e3860a9a6f200c68f4d2d83864a9268fc47513c13456a2082209a230654100943c99db116c6764cf5862e1d42678c18f17ad33b60ca866d24fd3386318931699bb276c3694ccf9012276a662c9ad094e26c265dc46b04e60fc25e6c10f0a1a15b25e4d4ef0e9a1cb43fd4bb58992186c0c79330970b19c42ec4b838baa130a5a2c70d2785254e30989528e671bec39986d29327031c441c73705c905ee0bd888313252cfe083822293271a1c5f98683284d229e4538ddb1c1e0d54696498b825e386a441c1e51a6e220c6fb892b9256262c6f282fd1b35262e1758da4925737fc6cf82f11bb5220e667888305fa0c2c70548839b3e0c146d844c5809a1bb42624801801a003c09241e583ca264c40081e52a56125c441892b1a3d220e4418ced05ee3612441c17b0d0a1a2468f8d8119ea048465d838d16fe0acc4428d729003220c0f2817b1002302c4c5835513272ed4a95498b9be2391c1a882f705e20be46ea8d151b6a397c15e8d969293266c4ce86d2910707940bd86870d06220c5e688031791220e07f8c0b11060d545c28de10e020b143c782a116fe366c03182b91989220e6f883511baa1e3c1628db511062dfa3c7c701057a1ba4142800d05410e7e165828483cb079424b844b29a6079424b844b02f633745ec854d07e2262c0af8e03132507961cf81e50a9a05ec3c78cdd0e620b9400b80c1053a11c46a6439f83ca54842a695010f1e33740bd839f132603046d68471167e2e9c4418db4873f05ec342868916fe2f2c5a98be9020e2e0a0f2c78f02f61a14343868903ca252406394f7245e049435b8737001a0a141cf8993168a2f2c5f9876517d12d360828b72929305ec3c7839303ca542c3c7817b12922d342258e0307e12d3634286870ee20e7c5a28993169a2f2a4c9cce11a0e33c41858d10873f1a14343877116fe33841cf8d149293264c13086ef0e622522495c6850d1254720f2c17b08961e3c66083ef02f603040f28dfb125636323c7c2cb08960fc434286870ee205ec3728bd30f1e3642701c6eb17a535366a68bd89bf7012427a4df7818207926c6cb7f1b0a36341858d6e9ba3098c13084548f2f1e5c3694dc98e7a1b4a6e2d26b074936fe1d384849b77056c9a34dad853e36ae35f82e49b4b0ba46d44ccf9c8637fc1808da8925724ac0ad8dc51b4a0ab46674d97809653326bcc6b70509358e0af825099831ba45acc04b050924ae495815b16b20ae41558cc09ab748aca814d5585a22dfa6a6cced1ade0c246c24d4782a604826a1c701053d34ee3c683a49a6f34dc67e8d0705fa33c269bcd371b3e0c0c6d44d3785fe0c246ff4d3390562252694c09d049d349637482cd1a4701141424d1d858e230a670cce1061a0c247214d19910220b40404d0b905a2202681c6bf0ea133866d4830f1b613376343868319d133663438683199319146374cbd8ffe2cf265ac6850d0613ec0a885ae995b13ec9254c0789f602a25d4c41b015d24ae4958dfb1b3e0aac6df492b9256365c15a8dc492570abc1548da488cb1c9c16c417b88d61194400836b02f5200634386830ca730544018c1088cb1194a95892b0c061804225840b04c20b840bd82a7100209fc18887010542356c32983ed2a0e35e2400c4652a5624ac30186010896102c13082e102f60fc44008701054e1b946ad48018f562002495c46512552d6665e82b31b2d2006343868316b22004403cca9100e32925acc6870d0631d463787ff18e52cfe3428687132b300463a876518cd1dd6382829e8e8f305460887ff18251c966258c490ffe3132232c17b07621a143438683167e119469b8dff07161dc472387251bca0d545ac47258d0a1a1c3b88e471c520b9c1888317062a36a439282ab1b9111963a38ba91c1e05ec5068b3f1a5a1dd424382a705ce0ec438082a100c6) (ReplayFast.packedGroup 6 0x58de388870b258158d647c91f3277158ce00d8021023547fe3d691feab07560c43951ff8c4647faa88c5792a21518e11f94628ccf1834333544f8c1e513a3a0c1450e8152ee31794ba912300e44484e03837e380aa74c66d29d14cc62be9330a38300e48e0549b8afe526a9fec60f27f946d62bf91b4a593184c96453ff8c1e4ffa5dac579176958c61f1962f8f2a1eeaaebc1032bae155ab16c47f187d58ae3f393c8ac530db4080835c913b04041b4828d113a21cab13c2c5072d58964078c6aac47203c63356219006321ab0fc423082230fab0ec6f30f75586e1838f1cac331ba4b0bc04f05113eb637587ba8973516425c82889dcf3b9c09a8facac2b16fc2de83aeac27200c61c493d883624f2b08c80315952b264018ac8ac1f200c65455338a0a54caa55c581020e1d84a558224ac1b2e040838b9e98a3163462841e380f2078ab05c6232571078e20d81e2ac13007401184a1023615b29b2c8f923e6040c11282230bd24d92b03c1bb0449305e60b8a9908262a82acac1012b292f362ce8bccaa6f012ca9b56058b1a164c51a56038a96151c28285aeac03467489e82ef22b9546e131951aabff024c8e355fd8a0a15ba979c68525e512ee25d85d8abf7041c52855f986e204043af835aabef033caa755f58a7214bc2b553b982064ee42f485589cbf040472f55f38a0a16549f255f184460d6c97c8872a5ab1b4c8e892d4abdf140c9ddc103277552ae43991f311fe247ca554c518b023142968c5fd038a4b4231bc45f0c6d57b602884fea77f17d49df53238eba2c7a2e5c18f0b95144e0dd851282db033c0b6451388524c8a07dd1af01f5022e289808a8c434adc2ef8621243d57ae3769250abd30bd482f55e780621b6c13755e58306578e02781b4970701445c14b11894e2c42ad5c6f509854dae2ec936b256d0ea60cf83a882eb18bc0d395aa82db05b40ba80ff0aea1552af0c201031a515aaefc2b11d795776264857709c9564e2819592a5f706fc97d55db8dda1bac9594401837e46c41468400abb301240d755d7920621dc10f55d584e60e241a1533f8b324cfa9d8c5032761574e365874eaba31cfc6c682fb060e446a3dec4c90f7946de0dd91b7043d573e2d184b10a89573602f8028ab9706ec0df8aaaab93035c253894aab8f00c413755c5966e2cac2538b2e875308241d453d1a7a21512ae1c36f07062892ae0c09d071207ec16881c5285518ce3198216ab7f026c0d281f29af3012c060831b1af20b92adecc0902062892abed57d044556ee1b68140897312e42ef55b98a0a16642a455b786fe2b9aadac2df08a956ce1d286a104e12986530827314bd56c61398396ab5f035410b44e38992138aad6d48d01e956ae25a9213291a527c02a53d58aee4f524f3c38306de279aad4c4b10c423b4404784feab4f165c34a55878ac2182a9f9c4a52b0d2a5e081850327e6085a46ac86b1205208e41188d4885f15e45994425883210942178a96ab4b21244864e81838a3a02a9bc31b2a6d568e37684bcab430a34608559f899e1674483559d820e4fd298ac585262923de2c580d911ee55faacdc7451e1955ee313957aab331cec28755978af62402acac36d027d55c6ab885c6a323464428d8f60ab27132494b559180e6562aac7c5fb0ff5563635a876ea467187c919558b8c4e133c2cd84fe9da3128476848f7827e212447b4c178852107c60b5589908204faac3c1871709561630f948d2aad560e08088471cbd56060fe8828aaff162c06c87450a4555f68fa813eaaf7166c34951f98b3e47e2abcc6e30e313f1e1fb86eb1f8d36fe6df8454aaef238425655758af2041ca8855738af2041c10f93972a2155c647f890aaadf05d42b1816caadb461c1e990e0a027404c86c916b07824072aa5c6b52a9555ae07e82d09b6b1b0c25086c9094636d2ab4c0bd2acf017c08d53c180a64f02a45d2850992522aab2c429083e306aab1c6b70d7e1c6aab0c04f050d557e27d871eaabb02f408d555b853a0a7c0368706aab346748b482fd21e5555e30f923326d62e12aaac74506f603647a54e8189a63a02a36c6b928d9149612e82610671148629086330a49554e8a683bd22895546168870123655526aa48431083e2e52a24c27328914d662789358aa9f04041b8813eaa9b1cc43a6554b8d7e1d32aa4ca81083a2a9aaa3c6b70d8e1ed2aa2c05f014954fea9f9088aa871adc36387b2aa831bcc1938b58aa7f3f640ec8e9a8de31bc40269250a1a7434c8108feb076a4062a9ec32f0ea554ee2f88662aa571e54a9555398d721b1c3a65537818203da9e9c10f27a554d63798286aa67135c2b955318d0a133c7405445a88a2a7aa97c10106c604faa96c21f01fe15ca5e6c4cf179954ae37987b4aa3b15bc2b984cf0b614d7695b862126b9546e12e83eeaa2b0404111551386fe0e0c50b55118ec25202a87c00d001e046aa85c5030206087c9cb8554aa1303040145507a18e4f848914fa3984a1e7c6354f919f7e3e441788fa2aa0309cc16854ff894216ec30554fd81ca03ac0145269a4d2340e3718d0287530ea40c254f18bde17f40fa54e59e9e1714777418583820612a6fc5ef0bfa07da9edc5f527b5534e0e28070a9a3098c12f840aa99b45548ae85c52011241e27f86e724a11d0602f80410151022e2da866b11e1022648384e28003))) (q (ReplayFast.packedGroup 6 0x4d62619c64118654cae0c6932b042153a60c7861329d15c163d8960aae0701040539701802e03d2b7fc6730b2e1512b7ec66d031e084ab7dc62d262d4c269848210ab2f19bc06b95968347068c95b56f9a3e64feab7bc24524295bd627d81f2a5334a6498d45db8f62176ab79c1950ccd5bc637294510e395bbea8a91f52b292a5e10080d70af62a5ab76d2df10c556a604e81f88a1f1cd4287417583824a92076c0ed0cbe19342d191fb2b9e05d40c0964701ce56a40d140ed8cbe19342d184b301da1512b30c23d0935529e29994a6a603158c3b851f78de65982353c6a9053117fe91b922123ee1a9c48e44ef8bfe17cc30385f928a20b3c277871c8aab140c9808554add71b8c3a656e98cea12c42a156e78f9618c43ee86e52c5d5b9605191c4adc70da4b2e56e186d61d841ae56df8382067c95256dd901231ca94cd3db277e061c0399298adb702fc07a56cfad9e2d7ab6cc71f2daf0b3c0f956d5947a0dc45ff56d386e23002b68d49b043d5b3e5bd879f16e95b3678081291d255b2e465882f01055b2690380e0a403071490056c5ad8a40eab63c2fb215d497e35a925ead8b41641798f00ad87550c930544d94b6513452a4fa39f4631caae3c6df2b8d47ae30591cb23d54b460e092d0ad83186c0ef56bf8f9649da488c86b12215af63158245278d497638e871b0f9649729f0d6bd28ca4f8488e56bda186439c17790b4ad77184c0dd8201032a592ca2b83cb1a215ae61598e96ad6f0ae415990a8aadb1bec3958cdca03b442415590e4924f4074493956ca1970f5486556b5877e45ca8b5d16b07720f3c866516ba1b20f0c8b556b3859623a2b58c2cb0e395abe23891aaa84b040ca1253138cda4c4a978c6310f8e070c344823b25e2191c325864d0c164f2421c8234ad5b08ec90a4d47845e351a94fc325253d43b6b5690ef0db243b2b56c6e10db64682731c1c30476398aad3c6732b4d5aae0da81f8ad534de436956a78b2e57f2b52c33f07ce0cf2b3dc06f05414a0624892812cf55a8e36087baad43071404991c4ad3f206c44c4875881a21d48d8569d8bfa17bc0fc52138ce2484caab569b84fe1d2c19e80f181d203c4014439fa1060e7c83682eb060a0c0cb4d439f873e40fc18582f106125a6e844905d1bee3c121cfd69b1fa6083c782804b073d5a6e027839f873e1adc377908905f20c3c82e941d1e0939ce739891c9b8b1a7c3568dc504e137262dd85bd0cae19646e45699ad323f5484a83d121055a66b4c8fd307963f72b4cc3c907ae422a3d3c6dd0f4d56ce37384c2aaef145426f84aaa42b18ac34d43d98db600ecabb83d88f4f171476292150f4d31c60b180f8900f225443e88ad2b651a76403869d10121ff463856978e4e0b6a42ac70110a9208641087a290ab2154151806d0c1555de44085c52aed0f661ec8912ad2b08042005693982630444068c008ca319441375691ad221df43c190a0ad23427c3bb909cad1f3bac3d28f02ad1b0df45d85177802e003c05450d7863a349280dd06f0552414a1ddd0d722ee5a341ea83bb2035435eb4790d721d60f1486650d7877a0f5c86b568f9fc63f9c1df8feead1b45dc80a83c3205545de1ec83d3078245da564c809159107360e687ff14b9536600b800f01495316a6294d9061e0be478a568b82f20662b44c78d07455a1e36f83d9007609ba685c0331a160212b42c0bb1126042c41f8898ad07005c150566b87f659aab40c2ab04dd59fea5390d109fd077e20b81deacfb08fca39567b820e59e60df8224a6b7169c9ad5677848a4bc296ec61b25b958d63df884cabdf017ca445589820658d4ac45381848e4bc296fc8f923e60804af74ed18b3e4b7a0bac09f0c5e19d425891fb0b4605d427f81a11da2039c9c053ed83ee4fb40f94813866233023d2c1790b8a1e340cc88130f49065e0bc8196aceb008c00a80f6ace70f948d547b58dca1f643da450b8a1615cab38c019003e047a403c80718e552ee0068019036a52ea5dfc809177d59be12e825f05a1342e685826ca74319bc64742198a464e8410c566d88d2126ab35d23710c2339435483a2a9e753cc2555669808a599e3748286accb4f2c04e88c105a1598e2df85b9036959861f69560acbf016401681290109586e9818195121a21ac10854e7801e047a8c3d4e72c35139e2f285e909cd176e31285daa2e7461c86b9177078e45ca8c3d65f21d60ed48c3565f87660eec870565d851a0d72b2dc56b0ade135c08d56598f7635cc3da5657806a083c06e56558166037ab29c05d06960a5ab28cfe5078a4382a73d65129ce0bf417f8f62a9cf59447a5830929cd5946185830d06023d12b0dd6512c363c5c18794e6ac370c14b0d5651a18e3c8418190e6ac9f41247e585c52085593638393f8884b121c2128a9cac9706345eb53bb91f247cc9dd56498a0615ec082855726034c749805647830206b2a31c5b928c559169a1953128c716f43dd52df822a518c11f86490c9a15b430382348bd7089411185e90bd61904321855b25be1fca9f8c5030af6040c33780d70402087caeb886f10e6238c42393f0ac871f9c3fd51c18db2146c8e05641824e58142c88c52a03b407481183d51fc939660ca845f1de9080e32a840a821b04341018e58ac7f1cec172563d831e515aa96c1b90c0e54b2b1dc1c70f965342b1cc40d0921) (q (ReplayFast.packedGroup 6 0x164408400b80661b6424e8259003e05dc079814902c63de482280bb00b2002cabb47a583ee00cc6dd86d909720bec177873f05ce1ba446087a510863c1477596b303b20ec41f483db2d1e3c423d2c2e70dd2230401986d900963304a05970d05960ec41ed906d1f9e41dc83581d90f4907de25c82fb05de0b9c0fb8d771d2634dc73441f781ee3a3c07b82e709720bbc81d82fb1dfa07dc27d8f7b8f0641120fbc2cf03ed3bfe2ef867501f131c62888c71208936ee25c82ef05f203dc39f973320de0b2c39f80f71ef65cca36bc2e7198112e677f90610db212e426d80f720720b9c6dd90a30dae23a2851c73f01ee40e46dd8f7b85ce3304b904dbb81ee40e46dd8eff20c21b6425c84db01ee40e417386d72d6603dc81c8eff20c21b6425c84db0dae1cfc17393bb1ef6210a762c03d1d891b5e36b83e7007a3f3277fc0f720720b9c77f8d251d213bfe77f905ca133209c0434eff81ee40e41738be1213203dc81c805305ce1bd414483b117c20a9c25c84db00b63bfc7e6802f03b2021c413905920b60f6c6dd505982f259aa77fc0f720720b9c5f086f5118236ee82f83050596416225cc0f7207212e41658dba8daf0f9c1f48fcd20d21b5c7624dbb897236ec74880f720721cfc1738be120c21b6401986e92d66330414297211dfe013c1f4851b1f9a41a44a286d787d241a42e283db20b6254482e44b981ee40e439f93bb20b2210c182905f10260b9c07b903920b20c1482f84b90a7b1ba446044b9854e0b9c07b90390e7e4eec421804b20b20c1482f8dbb1d223f3401786d720c2487cad5853d0b8212e41d883db20b641740bc81d90332213cb3590998582412a7bdc6e928151b5e01782e701ee40e439f93bb1086012c82c830520be5c3483486d70dd20a2482e83b107b607643d2905a9b7703dc81c8d7785ce349207bc30105ea41641868eff1ef63a440ad80410e7e0b9c07b803f213203cc16784f722ed03de85183b104ca5cdc18082f520b20c3477f8f7b1d22056c0208d770db61cfcb9882e701ee3f340798017059e45dca6c84fd1b7607a4a2888e111025a04150904a81ef061c07b5219814e418e00b80f283ef056c020917701e503de36d82f5060241641868eff1ef63a44132973721460ec40fb888111c2056c020873f059e03dc6dd93ed0c625b626ddc2f51ef63a4436d82650e7e136c27b84fb2e72418c28a84aa81ef010417380ad29b2136c27b80f72e72144425541f782b601041379681054e412c68e80631b76071c05484fd03ed428e18082f520b21cfcaf482e72e4d3dee17a830d1dfe0c0482c86db0e7e0994173807300624924b9c97370572428cb9d8fcd00924864831957709be23847bd888101f203cc137801f0a120f3c0da85430ba641a290cc04902c603e407985110a6e007c0da81ad0b82189425781fb256623840e38881203e09bc1da905aa1470994b9b82b90e7e4924b9c803100e60bd41868eff0602416436d95e905ce0ec4af3887910fe220445f894311c255dc8318163297a12ac25784db0b825cf47e6804907d60f7407990a320b6007c90c81af277e5cfc162904b2e830fec219848707295cfe98d871eae7b0ec44a290690dca0f7c82d81792cd6412ca7ac2c525a552f6173851101f13dee093814902c63dec831805929ea55da924c73f05ea5d0cb9e9249297a076482e4d3b82f234ea924c73f2bd20bd41868eff2e865cf4026803100e61b6c132974704de21e443f89432e6e486483483eb2e89486643081d524920f7482d878d243217040d78177074948663c69218a49307540d881ad0b8205dc0c1905b0f1a4924b44573d85ea0c3477f804d006201cc18090590db61cfc17397411f9a5cfcba3826f110220b4b9e8080ae8f0ec4ba290a3079e4172ba2c04d0baa2e0c0da81b103824712ba0c2f5061a3bfc18090590db65d041d8973aae83013401882e72e8209baba1c2b920b95d06440882d2e7a0204b9fc127009a03e49f585331ef604c4831573d80b23dec92cc0bd24b15cee132973703b20f340c3807303e62a7ab9cd09920855cde81f82f520b95cd6465882f010d5c86b908f071dfe0be47865733a072411c17c9040a14741a417a90a2ae6335d417a8d8aa133426417a9060a97b52f47e655e9ae620c2caf45731a0ca0bc4848572f8b821e8ab96c5c50072254448d4db1808a36c2b95d72b20720c2482f572b85ee0bcc82049eb8d8e1eea4f1c9eb01b2036c4f149eb93d6035453457298a36171455e5727892611bab92d5470ea95c8eb918a4d01b627f2b91c0d501b22cbab90d72120ca0bdc8485721861e0bec82f571fae3e3bfc1748efcae3f0bfc1769038ae335c64b8ec2e70ea55c6e17380f8ae330b9c9dd80f910855c361f49458a7774eec18382fb20b14eee83282ed20e5210e7808f0d05de3bfa319c09d08910816420884327762194319419f838656fcb7281fb03ee16ac048819f040952865f085dca60b4c1424854238c4e166ca1193e48c87190c3f94a1ba09a40ec1568e92908b5c34a2744e780a65282057c417015d08962c894130202210442291f311ae139c112490194361f720b6c4c90a0605b448056d1837e1f0cb685717899215fc2ac57158cb24f22b89c8a112055c466fc8df507f636f2b87c18f0b915c3648288f927a95c2e12491deae1319b42e557078356) (ReplayFast.packedGroup 6 0x3ccc17a8f5aa93711b43f8549184ce4302a15c77d0efe1ddc8b25425864a50a2527c0db01aa293aa02c16101f14eae91c92b4a6bb013c1f38280a5eb1bccb18503989360534734c22f2acd2fce1888db097e31e6494c4bef8b2e1a625f6c12b1cd12bee05e949129112be657c8afb094e2bfa57ac20f07ae2bd2472c1b5001a539a425cf431e360ba4799451f91ea147a2f6c3e92a6905b633e8577099216d433584a71096243c2f688e311ca23fc0b64be984ae1be44964be59d4a0ac48544bdfa8560b42319c1c30c652ed6ac193c296a706a42ee4af383525c122f4c7b12465028e05184488aab040c1c193f10bd21552548c8ef0a45287607c8f08932f01ec30c81bb275505b6aee807302d91fc63f887fd20722fca3f8c7f117e2265c23996d88fe32fc45a987f117ca265c3f8880517b22bcc1008bb517de18a43398773265a1a4cb858bdf0aea28745488be917a313243ae9424952306ec548463da936213431e9404976b265c5f78be5100a19cc9c08bd88fe32fbc3f88bd117b22bcc3378a1d2e1609245da867126ce51cc2cf8bef26ce15d44cb8bed17be2fa4253860f25324a143cc9570976b2bcc5f7970b049219c49b394730b3e2a445f68bdf176a2fa25e8c805132d23c62118191261d1fc65799695037608043f8886f27f51fc606b851110ca4c9497a96fd08ae061c0c68bef17da2f4433887b126b9179e33782010cfe140c2bd950b280a575c2f3886f0fe223c2b4ac127132e5a54b65880517b22a445f7859b0aea091cb7a818715e62fa4b76c2012dda4bd2b65c99717de4d549b396cb048e5b664028bd8ad97092c243936cad2b2f7c093851101f22bcc06b8997100a2f64548851117de091c8f3968f1e12129c5f652cd8c364b3281cc7ed132e11d481c8bd8ad1f41ac9bd81f2ac9b06ec96454598bea1feaa21c673270150e62cf96f6a5ef527ca2c4f798cda4bda77fc66f01ae0804a2191b0979741342458cf0932f2bcc5f9899717de18a45f286730ee64cb434985750b4a2fa45ef8a1d09921f1c3f3848117962d4c082820127e92f56117812093334934b2640898c1e129c2bb84c90111265ea1c8bf317de49ac3e386e51332265c77f87ab08fe1204b218bd517962d4ca0081bf040255cc5f44eff97a22fbc5ec847f09022f545e58f79081a3bfab39cf650eee3d8aad2c18f00f6513cad294caa75f080408093aeacd708044a945b7a6aa386c37384f10e39088610085b724f60882b27c4fb0b6158f61638654ab571e54b39542987d2531a5f7cbef28513aa695781dc927b06f449e4ea39d723aa41548ea29b0b36141f84e959d2a230c82854d9a0f24b84841539d80864e725f7cbef08ea2f62a5ec66904024f348d85475a8ea23f2a3ed2af25b54fb6ab985790bd24fd29ddc57d28d14ebe1b880d72af94c7604e8250a60b176497dc7b10359492600e802703a653fa851c07b099204142bf8141263a1562346d6b71d5517962f2868c9ef32f545e88f7916a541de87f8fab06a24472838c6870eea5c54aad506b80a212fa826c2010c2658f20f1c1bd03c522e60de893d1172503a821d2fb11724f0a436c7c32d29088e4368222a0770924a3e4cf18cda33c281cc80b17e12a5e3378a968aa7148c2f087770aa52fbe4078bee9ef70804a2b4f7995e6116c676820117da21d4916836d048a287277fcbd91dfe20145f94eff97a22a445ec8bd506de3bfc5f48af308b64a042408b529dff06f43148eff26aa2fb457992db08b64c1277fd32d17ca06f42ba859b0b3e2f7c50e807b25ba217c42394cb15e53a4e3b2964898e30ee4b4444b98882110c90241f78462031407bd65b0241002e07b84b905f631c477e800b20860bbc81d82e703ee3dea6ddc6e7275d31c600584b905f60bbc1738c7120e234dc7844c7198e212e417782e70dea014c5f088c105120a9c1d883db1b7641b47e7906b02f20b341608e93209a0764017905900b6209c42780870332136c2e095aa9d1f14cc9ac4dbb85ce4832638c00b09720bbc17c82e7211a483483747a583b200bc04341f782c614cc07c400b83ee01cc6dd84b905f60bbc07b82e70f4a40ec77e973700163f2c0f981d918e240dc16288851ef23a3c822816307253a3e02c80330db2137cabb81312d9531c66388fcb03b20bec77e82ef207600cc36c84a5093a016c1598e8f208a137cb9a95769d1f3f2c0ec82e702c63a3c81e90392092593c77f83d1153540e637280f90f2a14dcb2c4e8f856607640bc83b71d1e22ec81c4c719f96076417d8efd05de40ec01986d9093a0b9c1d88c7107be1b9481e81791d1e22ec46c9577208a058c07c85110956136ca7a9037056640e617397409d1f210c7bc8885206e0accb354c7185f63bf4177903b094a0b9cb278c71094a593c1d88fcb03b20bec77e82ef207600cc17388df1196214c4178199000e2b0c7478efe801703dc3d2973709720bbc81d81f71b760b9cb9383dd07d641241d882e705de40ec17d8efd009249647bc8059001635bc6b6903d0f1a40e407c80f3018641dc29b8443235d41de02c80330db2129439f90450a86137c09895770cea232c0d7882f010707540415039809200cc36c812702c6411426f957711be232c4a1882f010602140ea84312e5e06ba747c12702c6020c26f904498e300cc36c957718e212ba421c2590176))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac1cb82cf072a543c6a386850c1651449d094490c921a3c33991dd0ad6241c3fc9273239151269d083952a1e5122a53c11b00d600641ca950f0d0a06d4b3191e10ce251449d094498d261a142af85970b36114c07a91c8a86f19642fd8647092e054c117824b04a218ac3fd9403a5de1a4a9f8c24b04a218ac996825104961a1491d864b0d1e19c42b5965b0c0a4f14007801f179236fc0da53cd8b2e09429e3c6e325de4eb43494ebd86a63af29d6c67329dd489e3948353244d4e863e587c709094dce3948353016e489e75e922705b1114e2298d9ea66300b409b80849d5b0b0c756527b9eca43a4186919aa4270e0c1b78a209e8f53947a3484b9096484c86082ed2165484e17f82f32235482eb8f96c4a3ff56f408095faa3d3129c7b4496386f6258a8d2c0bd0296158c034811e8f4f00f43d3518b86aa5a128b3c66d2d753ed62648fb4999f00fc6674e3b805a38ea734c0c71cd10226335808892d7186c4b551178c265c3a84ec61f2425426e36c9576895f1b842574a1b85de286a3abc31d0ead34ee1e28d3aa12f1cac95a50758296529a833c1452ad13b1630997088f6b1b7476247918f221ed282bc66927413dbe2518f6e9b6b36d41514de19bc20a8a69bc3271a6d365e19a8d968197032cacc504f819658fa825c67523fd38a671482a2a06f4f1cae04fc9893a50da47bc37b11ed3ed630793309f0f19ac9b94f6fac120a8a787c6752b9d3bee3389584895f00fc2574ef3a4f64c92778c2c714013a8e33493cc9d331174ad74e83a30e384e1a187f09c0f07640434dfb8e4e347e470920a999f1b84a01826c95eb1b6c8d44a1b868e02ec23249cf94362bd44e7903695eb0ac41578ea2897719d425d49eb8b56381c2d749cf856a41424e6d0dd060e3c6a4e3c6b713d5271684e851b212d270e7798efb07723bc24e0c6db29f526fe4df9117069e3e6a4dfc34d06963f224ddc30713760d341a58ee893773cb41a78ede935b3c9c7a683571dc52606881916706ae3eba4bcc3c12e61257681b904f076a41422f3c5e720ae0d2482545e7869a0d148334193836a00a40e28e9881a719b4069819304250a8e15185e7101626e22f3c5e712b925c613991e88bcf0a8c3e986cd0d7625c43d997370d9a1aec15187d312e2127c3d98b85030e37ec338861f08ea1a4c36486c30ed6179c00e821d0046047415189cf002a26042d080a728ee040c4bc875d1f6a3a0a4bcc9c512f218644b549818aea26142f382a3139e51dcb7687fd139925c64c285e705461f4c4e789711c2625a423887731352272c0df93f092e3127c70d89d3130a273c15185e708e219f42da8611138613244d487c112db06fc4268871155125ae2bf93ac92cb18ac125496381aa04fa4aecccf0545176695983ed0bb1177e1f083e30bbd0a8e15185e7ae7e5b62151d7150546179cba189ba8bcf347c151d7152ae25cfc4ee89cf002a1b2401380230d8600743f685e70ce219cc4b6896312ca25c408e80f51302091c34781af08e21dac24a896b135a0a8c3ae8015003a029c76b918b222a0acc4ae49ad8d761b243a694490eba38c48d1496b8d9a1aec3dd875d1f8a3dbc8189199234a041c57a495d92d625724c0d5710bce19cc4b8896513ba16ac9b34971aae225b42f386730fda273c36486c30d7609243b5874d0eba4284718838b0f0a41d24b2d57112da25944b7c24928e52596ab885e70d761b2433989dd0e9a1fb4361876b12da5cfc4e780150046007408e80f512de1d7424f8f872142426c78781030a3625924b7c629093e0054250801d048e1a3c4b749638c52127c00a84a1003a15d49b38249048e258c4b7d73d09fd258e4b189ad0afe26fa4b1c57b0aee258a4b6d7151371179eb8a89b913ba55c431489cf2e164e0434992fb0aea25b44c08a5512e208040dd85e70ee62f444e045e79302179c4e3496d930a55c44ee970b12d2080400a957113ba4e0401392fb035e18a43498575003a5cfc011970b023a273c4b689cb25be035c43196fd12ed25b64e7810304021fb4ab889dd0d921b0c3b9876b2e8a25bc5e8860f2da206e4a7f896cae8b040c0c7875d1eed172e309866d10de470cb4a85caae2b5c54ba1c9dd0d921b0c3e3876f2c85111e3e1844715515d060059072ae7f5cfc2409714ae7f11cc4dc573d8e2e0292b9dc6751ae55ce60c781dea83706ec100941aae6f09249165735849251c287bc28d06c243da890d13722420bf485b5651846e070c976498f847e51c24b5c98f12d552ce5c2923f1c35155e08285569f7701ec38b89aa931f01ec03c898e9f6b25dc03d89c29bab3754a5983b9078659427cecfb51f760fec7ce54c58fe236966d294c4ae6718043ee50cba2e65ccc865916aae6745cc1e5916aa79b4f349fd5731879a41e2b97c09d013e1c72b93c9db0cd226124d6c9ad04922592319c2370c655c5640289e0adb300740118015004e5322b65c1c31c7d4c1624f8015004e188c33a930525655a563cc926aa5f7127c00a8027170a4bec70d530f84024ac498754ff8f9653fab34c6230f621772b18c47f09024922af4c7b116a537ee3388dfaa1c311b4a244b538c4a2d4a6ead4b31baa0edc1e090e0a9ff1a0c31494feabbb0b34b3455d78d9a1aec3dd8ce0ab0757a4b9955718d9a542e36886bb0d921b0c66e5499840252649fd54e79e36) (ReplayFast.packedGroup 6 0x267c69346df874616e42df846119ee00dc0da81b1008601440ea8cc31bce0ae4370826f110220b471d8d27142245cc36f8df29423379c1d18cf7008e36e413286570c8e37ac2a5830d0a362f3c4cfc88506791b7e1d185b9036207542fe85ef0b7e06d402181fb19860ae40288de70dc2118467b803704de21fc45f899f110220b441c86df08dd267e24387d708751b7e71d8d270b720b9c1968dd9026a0204000800509be037c6f484a72b8111860249662808f011c1d1c3c7076a378c21e8ddc808f0aac2dc9503110220b402386e10db61b7c6f38deb1be61314a758cf7198600dc02d95bd010a020426d81d917063542023c3a3008e0e3e0358d74808f0aaca818881105a011c6f3803f08c233dc1c783fb1bba098c1d195691986016cae780bd087a378c14582651bb20b4417e8a1116fe35d419d822f0a7248921d1c46119ee0e8c4cf81591ae9267e6ba9503071e0fec6ee843d1bc621fc463899f1bb2122417e8462933f540c1c783fb1bba10f46f1887f118e33921d1d503008e379c01f8d2700ba0e3c1fd8ddd087a378c2308cf7110220b443f88c719860e8c4cf812f1aea3764672c497072a0b9ca9d499f85564f1cad7808087470aac2dc85bf024e4f1c0408d5103aa57621c7c46119ee540c0238de7007e2204416887910c248dc155828b04ca267c6f1838f1986016c67282930df237bc9228d2706963764249832b072a049c0b183a2a48b330c6f395cf29a249146ec54d186be0b4450894d125dd28466618de70bf217bc6f484ff09be04ec50855cf824e052c1d1c08509be37a21c7c38f1bb2573c14a82930d52001c02e83a31a4e37741319568ab9f0d2c693906729a308bc6ba438f89260cac0ad82cf071d4916249832b0729267e6ba845708c233dca81887f117e21e491b82ab091610cc0ea94491aa2267c0ec8cc302b255a4693805d05260d2c6ec84971aab0b3c1cb4461aa0621fc45f887910c20aac6aa924508c237cca6883f909161f5c21a54d19aea3554a81887910c2491422b826508c216fc2de95cf1bba0ebc1fb80430b725342230d50310f221846aa887f248a0c24ae78ddd118e57446a8820f09161182ae8c5b90b7e010c1f281b4ab9f115c32d865907361152ae6c1ed1ae949166f192451ae910de3e98436a48b3e1c6a8843d1bba0fec48b4f878b7216fc02194d09aab540c0238de7007e2204416883910fe250c155828b0b72330c02d95bd278e02040428d5103aa35d46aa81b107d60f746f98ddd0f1a49126aaccc309be37a4ade80cf007e09942dc8de3061235540b5806b14aa349c25396549aab0ce46aa40b99bd216e406e80e3016602e428d8f871a4e57060aa8a54897f195c2dc8647097d381e1a087f0808f22044168e0719ee011c2dc95c129d6330aae0c037055616e42df805b2b7a4f1c0408d5103aa06baadec1292b79011e155804700a2330c6a8805b03b24f1c71d95bd826a349c6ba806b1bb112fe9e884be9c0f220441682ab0b720134a7595b31986136c018805b010e381cad7c1d52b3351246a85585809a3a3aa81d585055616e437086db1bce37ac2628cf72a060b9c3a990970a6237bc3be8de8ab0b5a0401580310076330c6a894ffa9fe35d2abbd4eb1bcd55a602085bb0b7e02f4ae6553b8916118aa7fc5b90b7e53460f681ae933f17ec2fe826304be546ca688ddd1b720fec4cf54e5a94e36bc17c8d98a94f0c2c1788deaa89316e42df95d8a86f35740ec8cd0a84f32fc0ec8d4ea807354c0ec8cc6a7e317bca9d53c7855a00c41e681d91a325a02446c5511c9e223441f810aa75f0bac7b153a185ce0c141778f3511823bb2974d2e927423cbc17c8f44a7430c3c17d911ca5d33d2c89182f722b13636ae88d8d05da44c296bd5d1229d3c8679082ff060e0bb485c4f219e2a3c841748f3a9e2b0bbc1808f14a3bb0bfc1838dae9c9730342b28b748abf146c72541f78ad607dc2af51738dd6518a8b5c6b50d6e1db2865c5191c9940ae3ca840a9a8f0074011811a9463143421e8dd49457183c9744a07900a32a2502ca050b1616245224a059482164c63c49278c0a1fe42b54691982615962c593ae8abf1a142fc85650cc5143649387f5284e3f9c1e7902a8887315c2538c6a8193157c8b5917280d708bc0a982272a1e125c1ca8397059e0b2c064843d088611ac220824b04a218ac035868f0ce219cc0da93c5266a241c2868fe90d22310c2c5858514611a46348858b0b0a27d452a8a0519da28d2348c6910b2231ea348ca0713ee29546768a368a1b14346148b5f145a2c2c9d78bf48a1b30a42c585851455089e00c801f023501ae24b8153045e0944125862b2a1e351c342806b090a4cd4b3182270cc501ae24b8153045e0944125862b1a8e1a14a1b94030cc601ac286811a8abf5ad4865406b80ce01ac348855ea3931db493992549fdf1b943dc4dbfac0616c23fac927284e0f1c1e58fee8abf1fd4113c55f0d25032624b8153072e0b2c16783951a8e08bc12582510c5636fc0fc85fd00ce089c08d80bd018e03241a086e3278e4fc26dfc49702a608bc12582510c560e5c16582cf072a543c6a391c9017a031c06280c906821b8c9e393f10cb250dc6df9662a393125c0a9822f0496079c128862b110a351ca5381a9239217eca1b92d7090947261178153023601ac24b824b04a2)) (q (ReplayFast.packedGroup 6 0x378c17385fd0bde47dc6a881f90792083c0ec8a6314c20f8c1598ddd1b72065c44288531a4e20dc09481d6859309ac66180051b3217f42f783dd247e354421b94292a82378c67b820f1bbe07e40ec82c914bd10de00282cb1b310f760028d991be60f741658436895b0f846ee4437800a36641fec04f127d0f766ef826b1aa200146cc85fd0bde07e4165826b198607640028d990b722f846f385c515020b26159878f1b7109ae135805f000a366402282c9029e02941ee806b29bd0f760028d9904d6017c164814f287a35d2135c0051b3234940028d9905920f748fb8df31bbe011412e865b0cae16ec2dc85bf0c8e0c9c1928329019a378c01483cb00c609ac6dc8deb19ee377c0028d990cae17ec2fe86471bce152c28d8c2907c2102c6ee83fb18850f766938ddf000a366402282c904ba196c32b85bb0b7216fc2fd85fd1aa20e8c1738327064a0ca467b80cd1bc637ac0598035041e00a402b80631b72095c1ee953507c6102c6ee83fb02f225f440a883501c253ac28d8de687bb16e46f98b370b8a55da1d1c0051a4a3662135d3c1242e13cc2a441d78166595a023c34d2bbd00fe37d82548013171428d8be2800b377c13280471b72097c1d180051bc600246ec848905fa0ad4380803f10fe21ec45f88a504d60e141ee8d27069e37bc0eb82558b7a16ec12a43dd8e02378c6ec84890b7203f492083f9058e10cc66181d503b235446ba944906724db2135cdd90586349c0348de3091209aa1c7c77f1bdd0b0e093812b025e04cc67b8cc31bd2010403182c7180d09ae38082a1054a0b1c1fc8cc3086604d40ea81d92b3233da01fc0091bb20ad40028de305fa0e8c134826b007e1b6c6f541d786761fc201fc5b9007e00dc6f384c519ed00ee19c87f08013011c6dc825f0b7a16ec0048def0e0a09540eb8487008e36e40048def1d5a330c15c8031000a378c1d18265294e09a443f88bf1c0e0b1401d8d4283af00146f1848b03ad0956395931083af011c6dc80091bde3ab466182b9058a2e9a05ac72b0edd00ee1fc843303aa0764acc40098eb2011c6dc86570bf2002444285728013002401d80471b7219543ac86590bf61fec66182b9176e1d845c4403b808e0b146dc4009801200146f180471b72122c01d8701058a280466182b917021d945cf403b8eb2195c2fc838f0ae5002624b8d74800b35d400280090656057c24c83948013002466182b919ee00dc00284370746011c6dc85b90e020b144428d2700b202cc01d8e3b03aa07646a894d5054100ee12a8827105221ec13795c70d4637cc40883df07d637740bc8d5080130b0c002cd751bb20ad41d180471b7216e4002800900c63e1c02081591aa200ec0eb82e7060203e46f58511098a379c370826f1102238405a84aa83af05640238db90082018c15a85b903ae0b1ca758b7f0152379c19b84fb199e37ac28a8de883af011c6dc80630082056405ac4db058e02a2004c0051bb20ad41d18cc3001200c42dc82e7060237ac26280b51bce37a437084df04de2204470882d095602e42888d27028e03e2004ccc300620ad41d180471b72097c2dd85bf04d22204470882d001202e46938069017a00a40248d5103ae076450841d78b7616fc12f8069017a00a40248d510e0202d46f586db20ea46946f38dc9095a1b942e28df28173016409780848013330c01883a3056a09a4440882d008e36e42dc84db00123544a24804903aa56cc6f384df1bd202d46f5877b1bde46944c58d268013330c01883a3056a09a4440882d008e36e421b85fd0bde061c0ec81f91706379c26f8de9001204bc69391a51bde02d43bd8dea816b0cdc29c94048013137c6f4816113ca11b44f389e8800b376415a84370746011c6dc85b919ee00dc17f826910f222044308839105a1b7c6618135133e136c0048de70dce56cc25e80510a22354406f81d9000a0202004c0471b721c0401b83a304d2220441688e1107221fc4a1885310f2218421b86e1001207640408005000e037c25381988013137c26d8457195616cc6a880b907d60f746f98ddd0f1a00243d1891b0fa655e46f5400989ba13842e184a701be001400480b501025a2410a81d707fa24424cfc1352cbe00040428d2703b2001c6a883eb07ba37cc6ee968907f203f236fc7011bb233dc17f82650b720b1ca758b7f1bce0cf4371871d09b613ec66785171bd110de1d180471b721b7c6a8899f198610dc53c8dd9056a2a2254dc33d0fe12a262dc82c7171a063c56e4437933e330c36f8d5100760e8c0238db90b7a16e453c8dd9056a0b1ca758d1d171a379c1fc86e10b8a09bc6f9887f0dca22fc21b87b894f3267c66182c3808e36e41618654933f1b7c6a883a3008e36e412f85bd0b7616e42fe85ef00e60ae40ec81f914f22a6c4cf8df32d0e17144408de7105a1c0416286e71bb22e0c3698bcf19ee04d417f80011512136c3a49246979f37641328deb06020cf45444b838b720134ad98e8f09b628466f4813b0001267e1d185ef0dbe17f403981f91aa2076415c8a790076011c6dc91731bd6579c44088e1105a267c67b8a111a4e0164040812f058a3762508cdeb04be196432b85bb0b7e01a405e8029009a379c84d8de9234a1cf42de85bb0b722d147f7499f87460ae48b98deb2bce220441686df1aa207640238db904ca033c1868e3b0fe2) (q (ReplayFast.packedGroup 6 0x2254444889b0e520d2412c875b0d521e3470a8dc11c3e122415784fb1dba0a5c093805701511d6e4948be90dee373427d92a88dbf097401f82cd0bf617bc72b85b38fba557a1c7c25d074600fc692832905ce0b3402286dd000a0e3c2d94679869237b22d9c039016e35a46a983490e520b6444a889911ba20e425580df09b6049c09580a900be346a1c7c255071d0e8e12a8d25059a00141d185b30b87146c17386dd0f3200e42fd85ef1bf612ac26d87dd0e3d16ce32d86591aca10ce1f084548747191c06784a50cae152c2dc85c5074639041078b36874717142dc83678a36323212ac2cd1a4a129406786570b72191c19283e707b60ccc236854b06ce095470a8e211aae37046fa851b0b8a0abc5d742558bf617f41b3840b019e191c25286570a960b3412a85c51ab2354c6b2851b1a9e0abc1fd8b9286cf0b3432a4255819e191c25286570a96349417382cd0072001405b85b904aa2ebc62d81b306fe354a12ac2cd0b7217ec2fe85170a36382472a8e2f09f609542058dcf055e0fec5ca4255859a1ba496941b38dba16e45d7894518b623644a892211bf238bc1b38464800b16e40028d990366095469295dd29d60cc419983e907ce0f6c6f38cf71bd637cc6ef8d511bba1b74b9642559bbe330c0028d99036610cc6a881d90bde17f40fc81d71bb20aec12e86570b7a16ec2dc86470dd2095467b83a305821c0454086d30b660fa46f985c51bce4f0490b8be109e21d242a445b399ee06cc0028d990cae191c474920f0666379c2a58deb0a3629fa219c5b90b7e013c1f381b4874736e402d802d03ae376409a82bb036607640408827087a37741db905884ab00146cc86e91986075c6ec82bb036617ec2fe85ef00960cc4409828911820b041d883db1aa207e46dc840b1bba00bc0ec905900b60fec41388bb151602041bb8432836700146cc81b304aa0e3e1f082c38cb2196c22a4255871e09540d98de303ae37640028d99074637ac1828ddf09122f6413981d71bb200146cc825d0b7616fc5d382af057636e466180632ad253f469382c3147d12b628893c0874709540028d991b2e0e3c0d98de303ae37642fd85fd1bbe12241d183e31bba12b415f8db9081613761fd8c3e895b35441c78de303ae37646ef84890bfa17bc66181f903b22ada1d1cde303ae37646ef848904aa16e42628de7000a366419a838f1aa217f42f78df3095a171455883a303f10e3e6a880051b3209540d985b90bfa17bc1c783e31be612b426e8de70b8a16cc19a83a303f22b0a2d9cd51000a36640d9838f07c637cc25684dd1bce17146f181d71bb216e46f5830515861fc4a6f824304e629541c08bb889bb00146cc825503ae37642dc93c1098a14cc6f587871bd112b66ef85b903b2330cabb8d7504aa0764661815903aa37cc0028d99009606cc6f181d71bb216e42e284ad1bd60c143f88273014a2ee403182af1b7112b60028d9904aa07646618435866a34921c7c38f000a36646a88ddd1bbe10d41fd82c11b7110d60028d99036609cc1538ddf0762378c0eb8dd9122e218445d91cf03b23494661438f9aa2377c0eb8dd90bfa17bc1c7963d198607e415d9518871f37746ef81d71bb217ec2fe8db908160abc5cd425584aa075c6ec8ddf071e0abcb1e8db8871f09542dc94eb1bce377c1c78cf70366378c0028d990bf617f42568d51041e2b9c2e28df307c610d46ee44ad800a366412a804529fd10d6b1e8db9081619e21c7c255000a0b346cc425583ae37646f18cf7060606cc0028d9904aa09fe13987f084ab33dc661802d03ae376409a8255090e378c18181b3000a36641c7833f1bbe16cc1f683e11be637740eb8dd9057600146cc827f0762097426e87d3007e37bc2568db90e0200146cc825d007e37bc0eb8dd9057613743e9878d0b7a16ec2dc86d30e461d2438e93c109b6379c24e86dd0b86209c45d8085086a1a8e02b83f90539170e12d8861129e1acc042882d11521d6c1c245b39986075c6ec8ddf0576378c67b8303036600146cc85fd0bde35440fc820f09c3076453044ad83ae37642569237008d12b602d81d71bb20aec1d880051b32209c45d8081086a07641fd84ad1aa113760eb8dd9268e47f46f78db9008e0d345e3438f83ae37645bf82bb1bbd09560eb8dd91bc633dc18181b3000a366412a827d17b212246ef42558b7216fc12a81af071d10de15783fb17210f760a69544871f09540eb8dd91bc633dc18181b3000a366412e865b0cae16ec2df8d51041e377c2448bd914ce09cc0ec8ae1198635d41578db900c600a4052814d019909566f18cf707ba354410781d71bb20c0c0d980051b3209746ef848917b20cfc1398ae1055e36e43808255071d0f7667b95cd000a36640d981d71bb2378c1818ddf09122f641398cc305762e9a0d9c0051b3216e42df95e31bc616fc2de86590cb611541d78471036633dc0eb8dd91bbe12246a883c9041e2c1a0d9c0051b3257740028d990096075c6ec8ddf091216e42df8cc3059206cc6a881d907922a62164c5b90b7e17f42f796aa84d716e42df95e283af00146cc82cb000a366416483291bd60c9c67b826b1986195c32381d72b7a285c6ba816b1bd2152428c8bb083af00146cc81d71bbe09ac66185fb0bde0acc6dc87010dd223220ebcddf04d6330c0028d9905920c9c67b802d064a) (ReplayFast.packedGroup 6 0x35a47228179052a36cc14988792442218416d86ad07490a5617680b707d2399469d88af112e5a5c16a8d8f1cba0ccc24a836f17b103f617680b705a6033c1d886570b72191c1a48679112a488443e88ad1146123c07e8d5d0526352c1f48d6b00ea50c46af8d4f2782485ca7584f105820a5c2a44293806e0ad413440fd915a21f417680b704b20ec401a81791a76245c1d283f907f61a843588271102a015c07e82a7053a09566e38dd707d2365207ecec104aa348407e8d9484ab0954160827304f2371cb868dd684ab2dfc14e827d1b8e17b46eb40778dd2196c32c825500ea01dc16582c104e60a4c4608432852737e42dc85fb0bfa17bc0fc84651aa6500c1ed85c52e22102c553407780ea09543cc8005016e1ba412c85fb0bde0a541738285009e01dc14986fb119101de2f785fd03f21b7401c849d076216e46638df908ca354c0ec83db0b8a2a046fa817912a25a2c3da884f00ee2042149c5ef0bfa1ba41738285009e07e417b86dd0072129424e80b7019e0ec432b85b90c8e0a4c2e2838f07b6389ca1b8a6b01aa036c6c18a55285a2af21c7c5ef0bfa1ba4142804f03f216e42fd878f08160e3c6e194271b825524b45878d1042215a1c7c259071e33347198e1500b61ca437c878d02f224521c7c259071e0acc66f8ccb0e521be43c6817907f624b44598c70871f16e45408b9503b20fec66542938dd20a140278cb71ab235a46ae872907b6355c3c6878f1a9e016c1fd82b317d20d4c4478292852b01d412a8799094a001437483a3071e0a145bf804f0b66170c2e28cb7052a35622e1c5ef0bfa07e42dc85f9151e170c666807f00f22f746bf8a5502d613fa2e1c5ef0bfa07e42dc8a8f0bf610c43ee8bea8b6717bc2fe81f90b7237e46a99403169d0e3e12e803f0dba127405b83b10dd2096419983291c1a1ca423283e11bea1e3416d8895128224a437b838f0e3511966fc8dfd0b7217f42f781f91aa6500c2e2820f14d50e8e03a8255000a0e8c23285c319b5119612a80750746033c32384a50cae152c00285b90bfa17bc2d981f908ca1aa46fc8e0928065ca2354c5c5064a170c2dc8e411c5e083c0ec8a6a8b67095403a83a3000a02dc1d886e904ba0f842d98e2f1c421aa438086fb1b9e397415992268d531e3400285bd0b761b4c6e4872305b6225445683a128620fe43ba8dce8b67170c00244658b8635921d1c6e90bfa17bc1428b7f009e07e400481b31ab2354c14ac2b30f1e353a0d9c0cf0c8e129432b854b0b7217145478be303b2146c7174009819e191c25286570a9616e466d8009196d01d612a84a5019e1ba400286570b72191c1af82ed00ea152c14a83a319b6146c0d9828517c6013c2e28cb68367336c28d80cf0c8e129432b854b0072001405b833f2d4a0f6c2368cb70366332a1d1c0cf0c8e129432b854b000a0bb41af85b90bfa17bc09a83a3067e5a941ed846d03f216cc15d84651aca17140ec8a8088cb0bb401c80b70a36037c5ce883124420dbc23245b3819e191c25286570a9600e405b8e2f1ab2385428d81b38b8a06ca1d1c0cf0c8e129432b854b0b720a145bf804f057635640048e2e852b0014139808385da1fc203ac00505da095436e849d016e09742dc85fd0bde00fc03a82a7058209cc04183a3030e17140fc8a8f03b2509c66f8cb9068a1be433c936d112a105c444829487470b04153800505da02dc1d183e71ad232dc9138d4e87470b04153800505da02dc2d987290cf2226c1d18cb7197e0f845f4878d19950e8e17680b7026a0e8a2d9c65b0cb210cc6b443a3a44e10142448dc68107333471992271b8501d612e803f000a0bb412a86dd0072127405b83b10dd209642dc85bf00ea0e8c6668d591c6604d402783e10e5219e470a88950f1a22b44158929074a1bdc003871d09b6020c0d743a384aa0014176825d007e01d414b80b707460f7409a85b307c235746b48489080916ce12a825d007e001403a82ed052e0b0a202c3492a4d0f7632d8659086632da1d1c25d007e0bb436e80b707621ba415d82af19be32dc65f867907c21c0444a8ccb0e3625043c6838f8fa61e8214bc3e70666356465b82bb16fd01d617687990072127405b85b90bfa17bc0c385c503f20a5c1ed8333151e2dfc03a82bb08564db465c407584b2333470a8e3300ea05e4b4f8678852f17bc2fe818703f20bb405b85b907e60a5c1078ae714d60e3c6668e33026a19e49119656871f16e415d82af083632fc2028b14852f17bc2fe81f90b72389c668943705762a0212ac005016e0ec412e80451a4a0b34173825507460ca401f8297071e16cc2888517033a1aa471e419d8b8a00e400280b70b72083c1ee88cb0f6a136c36f9657106a20c44289221033a19e40ea8e57268a363a36fcae706d22bfa1eec0b71076215c44d8eb5033a19e46c78d4103aa0f722d9c039016e251446c88cb244220ec33c80e1041e39121c7c799007237f4107838f2d9225121c7c5fb0bde145c2d98e04852f09741d1803f1a4a0ca412a82e7059a1b7424e8005016e09641c785110a2e0a5c7068d531c0a1ca41f084fb1bea4aa43c686f724520b6a14bcd2505ce0b343cc8005016e096436f87290cf2225414b8d5d1c7a0f8427d8e1925521e3437b8928852f349417382cd008a0a5c1f08d610d5313ecaa592a8852f001405b86550cf2)))) (q (q (ReplayFast.packedGroup 6 0x400283b10b72083401a8009150e1c040ce91dd06ce0ad415b8ccd29d638bc489877b110235047288839016604ac28d80de86cf1c040ce8db30ef636ba0cec2610b7a16ec0ce41b39b4e0ad471340098e020e8c1b38001000a1c0413882a7071e06cc6688cdb19c60c641838be1001233520d9c367071e0004002870104e2083415385fd0bde0aec713831917c238dc0fc8e2f1c560c1c0d9438f87d2334415d8e2686cf00040028701041a0a9c03a8367041e0984b41838f19be4904580834f19650e3e2dd85bf008a359a1b3c271054e0aec1b3820f060600d406783e31c2a096c0bc8a87052634c471580b300b23ad424e924286cf191c06786570b720a4c2a58e2b1c5e16cc1b342938cae16e432393c1242e13c42a4427184c216f42dd87310dde1b4a106c70107620004002820d074632dc15d8d58841b0a9c13085bd0b7616e40418d4b05fe0adc65b8a870e0253ac68d8d5f016604ac3708271110220e406f80fd033b1cc4988419980ba095c91b88110d56594a0c4c3190fe101d603a8001000a1cdc13085bd0b761bec37486d281fb359428d8d5e80eb0004002843f0002001439b826107ee001e2de85bb2821000600082ed05a60d7c067807507b6001c54d4083806e00d46a5407585da0b4c1af80cf000e0fd2023c5172195001e0008263007e001a000c0fd1aae001c00082ed05a60d7c06783f52a3600fa000c03505da02dc16980011b4201d44408839008e3ad407080dd1a5e14440938139026a387c665856300af13ec2d5404785da00d416980b70002368403a8881107216e402380571c3e04e406f85110a323884af58077802600fa03ac3b10526385202bc04705a602dc1768001019e015c03a86ed29dd01d6169835f1535015e17682d306be033c2988a9a808f083416980b705da00046d08457006a033c1d886570b7a16e43238e1d0dc209c443c887f110222fc41c88e1105a011c7128e15056a01d44a98057199e037c26d8127027204ac70f8d2f0ac616ac2a586eb0f66123ca8640578a22146c02b4075895e246c28880579c421baca774047893a35ec01a85b90b8a251406b851714aa387c0b38155199634bc15b8843031238ea000c3e91c2a389400080771c39000601a85b92782485c28884db008e037c41a882b00ae332c15d81d90001015e2dc94ea808f04e409a8e1f09e6332a003c0fd05da02dc1d885b908ca12b402383db07d2388c6ab8dc11c2a38941a487290cf200d437c82af112a489c739888910a2332c6979529000e35ec24a814d045e092c0ea81990b8a53ac70e404781fa011c3bf8e22808f12b423282ed016e0b4c1d885b907c6020c139827d0b86015c6ac8e331b8638dc01a820f0cf2225444c88891072011cb2b80e1199a04e4288819d278238aa02bc465095a170c041827300ae35a46e9820f068a0abc56d405788ca12b42e183e305da02dc16985b90cf2226441c80571a9e375c01a820f00ea0e3c070405785da119425685c309120d2405b8679112a2224041827d04e60b4c1d882af008e1014a9481270272015c4a683dd180e35822e1c3e305da02dc16985b91b8e39147248e27055e489c668807529d638e22d9ce370b8a38aa256c46501fa0bb4169835f019e0ec4256843d007512b617680b71c4637046d086790552356a232c0fd08ca12b417680b7076216cc2e186a307be399471b86a11b6d1a8e17680b71c8a389c6d386a18cf248ac14945c387c60f6c72445b381fa1194256825f05a616f42dd85b90b660f6c38082c10dd201d46e486d31c724f043a48be08b6703f42328799095a10f41fb44ad85da02dc16983b11c46386433c889510fa38541498da107d2389412f870105821ba403a8dc91c3a0ccc5f0446581fa11942448d591c2a1224719820f006a122422b82ed016e0b4c1af80cf076216e41a48679113220e4b2b80e1027204d428884ad07c64f046668e371c560afc022819c895b0ce457744658e02196c22b82d3076219642328455074e25341a48347054a01a46a0446585da02dc6b483490cf2488445180fd1aae0bb41d382a5053e01a41538ec11a3503f6169865b0cb20e6c07e845708a910ce3bf8d6887eb0cfc3f843a58b7a16eca0343a3857e28021d0c22f049d0e3e2568dca85ab1dec71742978cb2563a07ec2ed016e03f414b838f1b4635647138dc307d20d1471b8d3b0d4a0b521c7c0fd05da02dc1d88037071e05e46ac429781fa0bb405b83b1052e35646d1803502f20e3e6e2880705b50a5e07e8d5904ca03f41cd82ed016e00d40bc8297115e225c33c838f1c650a5e0bc803505da02dc12c83b11a760e9448b86b10d5a0b6c44a88150d4609cc13c8e272e1a38da14ac27d0fe103f61cd82ed016e09641d880fd052a21e41498297006a05e41c78d3b074a245c35886ad07f20fec16d8895102a015c9b08254871f096445888af112e5a5c16d82d50e461abc1a2881b00ae0e3c6e38d951b9e0ccc3f8438f8b7a16ec12f870505421b4c13d83f50dd636ba14bc3b105da02dc07e829510f20a4c2de85bb1aba352c12e83e9052e22bc44b969705b60b546b28723068a1bbc6a787050da50a5e6b5878d07620bb405b829510f20a4c6a594310742353c1fc82c10ee90a56910886105b60b54a2586ad068a0e841d283f902f2346c10d8d4e81fb03f417680b70762) (q (ReplayFast.packedGroup 6 0x27169c093a70d32477c2ba8b4915062eac5da8b98937b01ec5a1499f93160e1c69f498b870e2f024bec387170d25360e3934d238a1c7a1e9d16b24790ef61de894d07a65a64008901e929b0ef4b5795ab0d7255844a64951a45a06d21dec3bd12fa41ec4a883c7079640f48fb908092fb0ed41dc83b3076e425482091f71fa90ef6841907929b20ef41df8fd323ee422a4a9d2e120f1254683c907b07923f421e9d6992a6a0f4a4a7c6c117850f4e1e9908320820f347ea43d3929e40fc1e98fd2929f0f1c1e48fca929b4b1c4a683d5079640fa4a6d08b078e41224a1d045210e0ed483e4941977e2eea49fc593297924a65df8bbc812b090c04a81f292470714aff491b8cba1fdc2b949178fce1f3a48ac6750c464aca489cef31551130626085dc91cb090c04e838d2cca1ba416848d9ace22392464c66f24fd231ea5f81f2916322c492d48bf83f222c60f981c304a11796420884723e6248c2f2821e915b18a499648a59e42431c89182f31e95225e36c8d1f097910b656f842d162d2246a7382fb061a42ca447c88f1122452c1da90c891230f3c1dc90be911f454c86083c3228920d62fd91cb258520c611d8d2c905746fca27469d80be158c0a8811e897f0f8ca9a44bd8db200e4255411f818e047a16cc2d914fa47c454142d985b22e4420f8ba485b3105c8f88b9880ef182c03b8890821f0ec40da4077821e054c305814f097a01dc02881fb0b72223a0ebc7fb0d3901de0ab81490cae191c2a4807701070ca49064077910a054c0a78cb90106054c323814902ae195c2a494f7000a02dc288812705b201dc25f84db1ae2016c0a98157024e36246b681d7055a1a5606f958126610b6628881d71ae2020c05b80df1062488416c8d8e897b043c0a9860b02ae05240a785b92782225c00984bd0d2a32e46c48d6d0a32362ca7b8005110a00fc05b8d711b1e0ab491346958b724f040eb44bd82a6182c08785b9278212f40ebcd6d05e60c340eb94f71b1512f60a9814902ae053c44b80510056049c34a94f7097a20d40718d891b16352410787791b06363c1898992897b054c0a48157029e225c015812710fa20ac65c85b9278222146b884bd1ad9225e2dc8907097d1a56093814f02a6001434a8896897b016c15680852352136c36a84bc912f02dc65c8d8b005a037c41892212d2d1a5605b85b9278257acad180130056136c442803f01be20d4418882b244235c416c8cdf1b66016c156808485b31ca41a982d8821f054c0ab860b1b12182c448814902ae195c3238545029e13fc0a98695021e32e46c384df0a2e313c4078c78821f182c448814902ae195c3238545029e13fc0a98695071632e46c384df0a2e26f45ed8c7918ee043c2b58883001600fc6c548918292054c675488f8b7e06ba3cbc26108961e5a43fc00b1e1a41941799046898719d497942318c46182a062c6fb0e561db43fc87f723ca1b9c118852d018a14aca7742318dce13ac30587190c46130cad1950f046214aa42bc6e92d612146305852d80ce14b2427c6e905961c6a421cc131016300241bc62d09fd20864038c10902727147854807901e30023d1c6ef066623023d0c7831fd11e3e9f5800d29111e06006939a8eb703bc2a44465a3ee119237bc195031a2ac2376c00f27151b7eb6e8c6c8d63188c35546af83222c82214c42903221e7c81146ad8dca4bfa355c6e70dca4aca354d0290efe4022352c18d0c3a10a47bd46a3890630fa350d63b134d19e624f8e3f03ce35ca2e1c809189516ce00880a88abf06fc30a858d1d4513ce121849a89c3203c61844d998521dcc61344ad8dca49aa247c70309b112369ad824a88cb483c379965888670d441aa910c880b43fc1ab915a87eb0ce41eed4610fe10f6e19d93e10fe109a64078c4884cb165c2829391269103f631892ce808f011c2af8e5480eb08bc0aa8250801300243bd87871cad002672e87811ca90006000807500121234132400980ea10cc1d8800901fa020c1ed83dd04d221fc4638075249e09963bf8e4480030f6c000800504ca1e1403a877f1cb90f7607e80750efe36ca1edc0fd0002001417391dd06331b8c5e942d5860e390212acd651cc2171472640fd801201d40008005019e0ec432b85fd0c8e17bc12a82930a9603f418c844507d234940fc83db060e2dfc16082d50ef635a216ac5fb0bfa102c1ee8cd51c3a38ac16a8dca87bb16e428d8be3151a17142d981d919c50f6e2f785fd03f2033c14985b91aca336c7268e211cc238bc01a85c503b25a2c540884f058241646e740fd819e0954149800900ea0f6c18183dd01fa011c10784051c9a119416683f488cb336cb4e84e11c5d101628d877b1ca10f7603a800904aa0f6c18180cf0c8e195c149854b07b90fd62dc8ae70a36129c72a84fb15c50f761ee820f1ad21dec6b243dd95ca09cc57843db9c820e3e3bd8e4485ab07641fd8a8a84ab0004106c757000900260008005041a09541b3800884cb0c843f8400980120aa41578da284ab0024157807505aa38ca106c009055e0c1c71782e700120ac415482af054e368ca678ccc801300241538001000a353c1068265071e0b9c181830717c2371c12a8dcf1b96111439886ef1b8222446e1438f80120e3c6e780750ef6374a1c7c20d000200141b3c31d0fe108360048d95056a370a004c2a700ea) (ReplayFast.packedGroup 6 0x2de41398101278615944398c8f108e03a40fd96e500e6320c2c8814081d31f9c34385fd0c0e0714014820b05be1424074866308aa0d0406683ab0e921d2c29a81210da61da42b548b184d2121c6088a5716f249fc0c387171162320c0398224942b0e0c1bf8a14821b203c0868973890211fc4b98b78821b249431887c70fba1eac3d7810d08fe590c3ac8bcb04d22de40df8aa9040230444eb89db10e6500497c8c99020e0d741468bbd0e2e4eec6414bcb86de3042319c1690a8d043631886332d960434b2886bd0d8a1c724b9cc4919da30c2492c9731796249424384810496477c3398d7194ee2a544f68565157d2496240892497972f2c6b84d7ba6264c84b1c4bcb901e12045e58b789aeb4f54264860f094e51d26b9c3eb24d525ce24089729acf1b1c3b74115822a4cfa2b3c6770acd25ce4b98d670c5235b45b886291ada2f2c55f4d679ace203c5bc4d679ace35c64078ac49acf203c6b34d6d8b4a4a3a6b4c45b16bd359e23f80af1891356e22d8c3092e7249453b892512e5355e08393ec92e7203c5628a950d0e18a43e396312c8611fc10089732b962aacab98ced15822a7c3b48767254e49aa492c925101e2de423f818f0cda2d8c0de84172d2a4a52492c201015e11fc13485cb1249354622d8a9e822f045c08c80289a971d84697c1052e2d044608880709a0f11743f8448d891a4e9a661cb77198533e62bc9480998731ac4058ca0997f55d49cb941a98b7187403d931e904b316c03f882511d92dde5bb8b368bcb54bc08085e48c5f18bc04f959e96ef32fc5bb4bb3881e0d84a484b7796ee11cc6618c8d1a0e11c467c8b75193e311c10081bf1a5e4d9c2ba8475194611cc5ba94730b3e32045d98c9528d230326a0c1012af9341e23a8d069a7f528c19d4d3b838a07ea698c7450fe133e61238cf8812b069404a4d2f9c9629525bbcb77166d34b65ef8d21801a5c025bbc47316ed2a4606b866f0a064b7c5484b779586330c6468b7714aa035c2c58d209a4f166c34d4d2196ea31e46064c978b1631e60808c792a9d303e3f8875301f21d1496c4b7799f209245bb947319012dde67c82491986323423a8d0726ce15d42cf8c9516ee1d749ea890310ee4ab45ba4b7796ee303c64b93970f79347e3e386e3179133e665f8c9e8b5b54742d64cf78f86100264bcc0f2836325a672c1e3116a24f2661ccc319ca510c64f4ce59586339467b93b519f22dd423d8d0699f333dc672947114aa19cc34c8597276a1dcc67c8c809a3b1dcc6404d0799421ff46514cf999f2325267ec103099215fc9fa4cf9932e328267bcce5049229541208773166e2b0c5ba8c8119563032672ccc3193d337e2c884c92e2e4ea447e4ccf849a126a3dec1070f7919ee33d9514813709e404d82d0999b116c6164ccb8ae60a8a073c0e7264d330eb128cbf900611d465149978afe265a4abc95726fd32ce1008423031a186ca2b4cab8b22040472f8c79a3ea4dd2638c3430672576caa640cb8196114a2ecd21f0bb1316e30d807f263d2fae5d98c9d0ec230525d9c75f176507d6315823b038607d25f4c07b08464c1c0a14be3970a2e4629993548def012cb3346af8dee1abc5334a7b9722108c2068a7a97232e442088a7c97b72f6c7d4835121f92f768039153078a45125edc345068e3e52448c8912262539c17990dc9787193422a4bbfa2422f0c1788bbe97872f0c8724a7994f252d25e9c24327952b8ea5894ae94f329841db8a789097212c44783b507722b8a5e7d13b069e3e825e3ceef1cde07647a14bc3a2420bac8624bbfa26e0ba48ab4bbb8942128c2b582a297731fc45dbd3e1176e2ee4175830521712ee686382f9215d2ede9f094650616541a5cdcb9b0fe128ae3358a2a8ca31b843284bb5840206eca3e96fc975f3b1494892ac975751745d58f6705da44f25d5c30305d63cfa5cfcbab173e401a5d5d553173f2e7c1e483b7228d2e7e80483b320092e765ce8dff19fa0bdc6ed4b9d973a37941818cf8973b0bb41758d0697374ba45cd8b9d05da4eba5cecb9b22720c0c79d4b9b860a0c1c1778f3494f3297c53c8adf95be3f825ccc34b21f52b8690587f094c32b845304b95ac7a102a0f7c1ef2cc637c25c9c019001a06d25c6c00b2111298653090c085030a049ae809497131614253852096ff002c5c18b7f20e52e0e005906496ff0ba482348a59e4222925a7c30722312d265a48ffd22660f148944b499692400c1db912c96930f441dc8ffa9687449c79f830722852c5e58b82ed05f6403258bceef05de3bda58acd8d25ad2bc697b92b295cf1cac92948a5914a2b9c18696c695cf3c5c17a8f2e95c3366c5704ae39e4a0bb485e4ae1a1660bbc86e4adf94be0bbc7f54a83831a2a0a56ecadd15be401c1e0914495bf0f341da900495bb430480b8fe0957b007c00880f29563003ca5b4a8f818249ba546c3b91b412a2e1838df8951303541b98f1694f30b4c1748a78939b27348604a83884e3f92540c6f3281529fe16088e894f329841e68ff914d70bd48064a619b22446a52fd0011ff20c047ef4a1186be04ec0978ee693d31bb4b23946a93cf11a43f8471b8dd21c6a4a6c701140225324f2c56518852716a2c955a933f01e420d8e94931706ec30b8ea292fb11d4238898b133e25f41c58387142e1ff423989c50ce62bac5a585651761))) (q (ReplayFast.packedGroup 6 0x6864028481034208ec9168ca28343120456581a11ba64bec9aa857509020e0c4ce8c930cde035c4ef8c3908b606344c4821117d203fc431886710d2321c23e91bd11f2217447a8c4d193a077c281855293bf4d543d892332e0e386a4cec48113be19c42dc82070c521a2482587731b86321c03d92771872063421181db10b223e44ce4dd3890229720d1c6230f62068a64fc0af193d373657981a92bd2538c92d47078e0e372e2dc904b0cea37168e896a89b871f2496191d126f136e64028d9b047e48b46dc4dc18b72576c91d4db9815e06862408ca2830b06840c24db3901e323a64fc4872c4a327a6d0c56d0545366e2408ce89b3348e43a740e981ae4ffa057c805015e03a46544d958b0e56926c8c1951b1f1d744224d8d813a4ef2676cced07e13626950931d266935ee0d2827d07dd20ae06b882a9a0f04a47ac4a91861a3c1a415c82b0421278629480f893370b8419f4359851a37e4aad90fc853706fca4c4265838a02340fd411790e6324c47f899c815f266c54880af01d2201408b41f78ce6099208bcd730c52170408b8c39032a116c0fb8b7d04024c4c43191f32a2a30520fbcc3908b6398c11d80ff1312324cad3877117d623647ed411793c2277c6b983830c5219b41d4811716fa08046bd87cb038e0e9c205828b182a04042b29515192621bc439867310ca4be474c962906b21fc43ac8beb05a65a9c68395a70b2e141403581f700d20a6cb4d91d09af72df43148c4d155221cc47f8c150aca26746494117875227844ef83830c52398c0e1823b1062305407f93bd034a01cc08b8c9d0ee22fac2c196492b76427c64988410b4223e4b8b8c869ae7201452e4d078b2e1414a7c82a109aa1c149b44ceda61a0fba622c59726d130de3058c198e0e59ea4cdc0e913362a4405780e9100a18a45658c4d14ba33b40de84170706216442f897311f2211c2528c15133a324c62280d70b1630640a1810500e6562c64e499d982a14449968773193a2fac1d59419190d02be0748a910c5202bc4ce81c7258a09140fd92a125da01cc0c38805192630dc643499d81d202bc4cdc47d100a2b2c5be899d18720e9c678904d255a341c215886f1782470c4cd8cba933b0804309845b133902be548862901d235b469980af048a50e4a3988051ae525b63e1867f12d935ce2e08c93193a321c7da84a7030e4f2c5e084152d1e4212699c805189902be057967d100a31166498acb188a321a057c805159602bc5be4ced8c265ce2622c1bd082e4b22548c0e919d1262606b9309183103a623f8989152218ac0748c4b0fce12046228b7b14b6080455481bf10e233b4348c691192133b634085b50ee64cb46428c9b0c1e1324b1a8cfc988b262424092c5287203a45bd8c91193608040df9573182530262cb85a119361ef46424bcb8c1e57225dcc74b2a492a460748a23901e32924f2c36f0706288a4e4c107099215f49fa499d91e24abc989498988fe03a44c48ac68f7b15f43de499b8f323b124c4c48101d22dec0578c4a92e719b496d9293222d259e7ea908d0b8a4252492cfab25764472202c4051f55025e04b8bde919f15ec54848b1808245dc07a469f86761bdc19f4557803207049fc43e586762ee210bc8a5153505063c1915681d32494074814107ca11fc10b87c70fce1fec2e08631095a155c996926b0f76245c6b345578b8e33b42ab45c797ea1594614455793ca2fda0a0c3e508fe1f1c10b87e70ff61d640a08631070635a45ab8b6316be06546bd96390c82233446788f910ca084406b8b71265a2dcc1d5855687cb11fc10b83e50b8e4b14122943928e61a7c60d8c43188a310440dc1951f691a7e10081bf19da2fd461495731855171e5168ced14650f962e08217095a0f922aac6c11acd0f963e387e70ff6050493587bb122e1b1c3b7943914150eae2ba8583251e322a10bc1410f8e49ac3d58799095a1f9c23f96430f9e0eac1f28201042e26a44d38bf7280211762b28c45188633f43b98c40842f18c40a084ad24d61e643d587c705be11fc3f387cf0cda0eac1f282010706590c3ac81d5155221bc4398865108e24ec74c87f108d6085c245845d02021594af882d30aaa15d42c18f6f251e272445845558706121caca878b019e1cfc1a095b1067d11761008487133a25244cd9401246a30248ff85830aaa33f47dc8c050b42300a10bc66d04022aa443788651d32034c8f988cd10e624ec97c884723860e0c3ac927f09224c9410b81870316105406780d12a36117408096292be2095c147869f0b8e183c40d85750b063dbc94788b1a802322a40dd4130f16021c69996968d3f034424e881b11325a5c16d878b0d3e16447e4445d970e2524139873724a90f961c187c72c861d643368b57130e262436994010e561cd45b981050b0659245b886730ee62dbc307971711f6240c8e188490b8e04fc25293a2875711fc16f863124d61eac2568a330f8e590c5058201037e1d644b48967144a50045289573149a1dcc9478a470aea51a216fc7c7095a49ac12296f72cee167c325864d0ff61f3cb9781f31ae60f948ed845482831f1c34381c325e25ab4973864709d9043696093c881d3203c4b9810d124a11fc240866d01d209a4909848704a20e5c8368415177903a6909848704a25b7c31895bf1162115c22e87f11822295c4eb89db1892) (q (ReplayFast.packedGroup 6 0x29d653a8af7070627ba53ac37106de27ca539c6271a4d292ea208c7d0b0a322250cc585149526f64de8a7500fa29ca4dec0791379280e5018a190202041c51c4a0394062d9c0828b5495af04040818afc95a72b4c56884a715ad2c0e58187611669392e59884a7165938fe4f98103163d38ce3f88e238e8a2cba698cd31191d387e06a80db14992b7e7758f090b8a3c42310c3e907ce1882535c0af0cde317a52fcadf14be0ba45354d5b9c3612c42528c570b2201ec30d88d710ba356a70ec7451ec5381e00590909be7141c1724a91a1222a448204df19eb2436418691829bdf010490c4ded85ce077c30f867126aa48b46b6816102d6374a6f5c0db1ec537a62e992389bcf036c7a54de5941a30da6e9c2e71ba5378e1468f269bbf1d1455f4ddd952e31826edc74518bd376660f84a71839375e05780d501b628da179d0e91eca0bcc89d4dd3a30e5184aed921c9b9b10fc4524db9a4fa4dd246ad28511aa08523b2c5b90ec9366e0e387cb27ce5b9c5ca4d8d947e20ac62b4cf98eba33e25fdc75f0eba2fea6b4c187031e582c5bb4097801a09d404b4b97884e10445cb4d5ba70a4b32383c5b90e0d35460c7882a8bc3178442e941e9a670dacb2e4d2fa1260d4c82f41cb839654c268ecebb22ae137c8aa4ce99d7604a47d54ccda572487a551caa3094e2a92665c66d0cde3232664d1c3094a300a0fad37b20d607d2659d22b05b9328e19587f0891b12344394c9fa7622e1264ad39d2139320630f8671291a03d43768efa988f15ecb7649e593ca5b522b8cbbb0ae1306e1838f148feb115c3fa4b4799d23322547c57b25bd0c7e18f8a8e897b146c25e47e98fd22d1a606c3e32a5530260a68e68980719b488b4bed8066426a590cb7716412fa63128ca297a3055c977419f9b1a067a553c58317a1288eb378b4493a7031c81c49d18c064b421cfc2e7073d261e371956c91931a1cb1848758dd65c92421ce792d9a04bc5f647bd8ce2187c1a1833b018256b23b2d1af2b59123647f848c815f202c05741dfa6a652ca08bc61f1ad902be0ef80af022e330a350c7612335077e3b287bd022e077c35093550aea312c609848116f6080455496ef10e6035c47f8c0919211ef63de81df245a091408b8a5a8f7b045c0ef9355245a121c43a848104962dec2cf87bd155221cc47f8843193655d46484875a45a4d5424385a510471204125414380f615fc0a147bd8d42045c62546ab8d561c620d5c1ab09751d9608b8a068d43045c0578cc3022e1a8460946b190de23ec9dc46a18d42045c35846a18d42077c338861f022e2dec10086931ada302452d890310ee5452350c1171826045c35086b18906281a350c1df0ce2187c08b8b7b1922159452d86932cee167c5638cbf193515de3b28d2e8983070c9f1433da91a527c19e448d8a0615da22ed05f068a414a22dc3890fe10b7e25084a31995088e8c2912f06aa3eda0efc11714450686b0584c0822f2fa40d081df0446116c402847f05be19c431481172cee297208bcc150402159408b951488b706845f481df0446201416f8487245a4d5412585a50b3e11fc60a8acb192632fc64e42df900a11fc5be422397d2077c0d082df091a088c69982010ce21f1c3f391df0cf249ac3fd86b12cee1a843d49401146611745fb42238446080433885db0b8e1ef422d8875100a0e0c52e47bd900a30e22e3c6712ced088e554887311fe080433885db0f8e1f9c8ef867924d61fec35896770f52570c111845b134628b4a0085c717ea30ac3b987bd184d088e43a87590f52268c516940123fe088c61597170e2e309a246c48d100a2df22a9c24523f112365b1926b0f521f1c33885db0fce1fec3ac8d692cee1ac48ef8679130e282c5af940107062d5c5b996392c9204144668b7111f21dccb8b8b6e85bf2fa40ef81a10aa60b7c33888c91a66121c554887110ba20142468c391596063441148c98ce216e43148683090e1f1c8ef86b126aa1234125859f02c235b40b58bc90196232460d8aab19663102464c48713a223240c38b85243e0cf423783f491932aa4438885d2d8235444648abe93a308046138c0308b6327a411cacb2d82321a2a9c2df03be2fa40d0880516fa4d54243922d0496167c3148d6d0ce212343e396430eb22d8c6b48b5706de2dc45b78b7316be4f54411963885bf077c5f481a10f6248cc0d58e1b0c52121c9169355049635b49ac41df815e0b7c23f81de85bf2fa40d080af0aa6077c5ba82010c521f1c6408ccd188e27444e982df2c8606fc52a926b095a30342b287ab280232341d58773154d32065ba8c81188e08046168c9f181932065ba82df14aa311c1008629037e3bfc646932d0ee64a3c2ba8aa78f8e590c3ac8c0d192a51a4640455397d218a40d080af090e34740ef85531ab633345538ac3031a30b22a9c2010c521a0c3e3924913a22b0c3f39643181a49ac3d587af280232544e48cbf0aa5356e332866f0d2e1a4c9658c8c97af1b8c9d64aa7a4fe2f5c5534d1d834202bc5ba4b8f83522bccaf494e303e515de2bb937c93bf1ec44ef42239856306c5fa8b8f020e10541114ca3834e12ea5f4cce903422fa44078b790402356c618847f04d2304464fc36f10e92fa664f927919d1277e97f8dcc933b133c41b41a1815e36e40d08d9a93131aac9a045539a3a32320efc8051945) (ReplayFast.packedGroup 6 0x40748c047358df61dc43b6916b0e6a4e0c92550afa0a63a5c1569040a13f296c4048a56a13b304c4048c10a137125c84d47038e0615b284dc68d12f93ee67dc8ca5101631ba846c9b7101e275a761c351227128162c88a048d1b3b0c34691049d873b0c15696b721b13b0e75282ab1d85422e84591990eee465a845c77d0f06466a843c50529f12fb67598bed1d9d421687482f5227541967658e71025a39fa80bc15f1ee940560028d3506a2371a7f3cea51d9a0bd47594fe59e6a43341db8fe69e6b0ed41e6901484b309648cb4f299eca3ca41a98f349f430f64569c06b15f1146628c919715a63d8a7bdcfbf1dca0c347c74dab853a0a7c00b8daa940328048854f4b83a6442a6ffd1ff16ad34be7c782f51f4131f67598ecf06aa39fa5f6c3531d5508c62dc823095f334bc8294ad38a2e464a500cf29061a42a248ec34129891e968cb86dba1ca0c347b04519a322146428a8f5e886722143808a011f7e3b3402c85510262462a204c4971c0d0f661ec910d21f60d547cb43d987b210cc1a98fc087b344ec1ab8fa084b344dc17a90e483a742a417a90fa82f341940bc867304b218a434b932d1ada4a3c3b98e2903a63f946fe8dff1fd63b0437d86e924960b04204907b25822e6c2948663045204847d590771889096683281790ee63f9476086fb07b105e67f2915920ca074c7f58ec10db609640bc906f02c2050212cc1d31fca45647a28f4b165d05e637486fb1c660b9c6fe8dff00964bac07a911d002e008c05880bd018609643938fab0f4a4b048d786712782455424e8af915a61c5c93592f523ee451c80482a1007a05e487f805d2d3e247257cd3c122aa1ba48dc8af9202e492a3d2c04b01ea02f497580c32db61bec6fe8dff0f4a47540a0868f20dd2b4e2d58a4322ad1e9637491b924960b0483b8b008db7074c3748ec10df63f948ac90651c660b9c84087191ef6136c79782a705820b3413a82732b16453487f8ebb0fce1e9484386da8f4b1bec8ed8b9a8db7016c6fe8dff25d603d488e80bd235e3eac33885ff1562209c3d241d3a0ca3f9476083db03a61dcc39b86fb07b218a4996876e87b346cc8ae8b3b0fae45320e9cec107b61cdc37d876f210a0f6476086fb18fa3f948ac90651c660b9c86186db1d060f6c060873701ea1ef40068011005601040268e5f1d76455487f82ad00b653ec44088e1105a2fb48ab8b351f561dbc7f291551d761f1c83286291bfa37fc76085612b162be4305848108fe2b4c0e9810124110f6676086fb07b61cdc1ec90850edd421e2d38140a10b41947f291590b3e05021eccec10df63f948ac8e3305ce3a0c1ed80c1218603d400680490082013472f900922aa0b441ec5081967641f63fe8b3ca0f71cdc83ac6fb0edd41ae4028ab6a08b2bac8228b00a0cb102423a9059967241264078b2688133b043b8916b1fca37f48ac8dff0df649cc82c871d099e41243ba840924b9416676086fb24e60f6c7f2915905824126580878320ee4c048ab5045851a2c6281cc24f20dd40963b38cdc9b6736cc62f4d278a36349a3d2c7a52011405e1609076a0070ab475d4ce999d23d127fed14d21fe0fec8a3480d901a11d465e4ffb82623eaa0f8c473049907ae0f881eb0c153fae12e826107b53f967f284751fd53fbe3ed860a9fd72c041b78b269c1f05847074fe596023f941b58aea9fcb3b0437d927307b62c04160834726023eca7f0c78523053f7e3d492749fb748b43dd4c7d9d8228561ed8a0f8e6e494a503c80b140d20365938b3b101a2ce227ec04504ba599c63e84fd254e4c5a403ca15100e203c1b58371141d3f5689b834522113f2634382d117be45b49264fb9901e5b727d9c7851f0f1e248cb4f7b8dd248f2793cf271c693dd670387f09733005c1724347868e3e841a28f96868f0d1c5cc4f59827604d47b043c19f1e3ecc1e08f749ddf3bbc76581331cfd3bfe77f8f829e97146c28c9155180e455a622cacd15ae27ba40ccc450be64cb2033c11d00ce20627a1c7ff16f93cfe0008d049e4f3cfc0ec8f269e7f409c77a851b204932f659d8cbd16713cee58e8b1b163e0224590452d818e14b2797d3c109e24d52793ce711d9a146c7644f219e4239c40958e7e97370cfc5cd4f25826a038a0e6c1cd14b53c8609781351dc93c5e09a8ece9e2b02a405686312401019e033811c9e170abc7614f09857644126aece491c7217146ae4eff825e3a5a5e7cbcf06920d1c7e043d98e3e499c26d83d922b93bce15790d897cb2f9415b82a91d553bc626d84df1b76464a777c13b025e3ef2760cec122b23b763bb915a9d831e143bf919a89ef13dc2a34eb58e6e39e274cc0590262042a74ac15707253a3e827853708a539e618a941c823f0b3c0a7805f018e559c08f95f3142602a405693932abe4a341cb4e738df63bc2644c05f191139a627d8c7c9ccb08bc8334e5f8e0a1cdc152847f0ed9395e03182c71481301e278921e974713ec5d14a418082057460349378b26290248dc9370cc6246c3b64e558dde0ca46d84e518bfe21e41364d2780725b2425540e380720c1c28d84bd240e038a644c151015131f637d82cd266d29062c48a40974705a42d84a418b1a290206ec0b302520372478c61311e105b6307816c966b158c8ed4a15942a0e0c1c08ba2942b285451d4afda6462ca257bc2e70731)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98402d82a71f7e04a420486fb23b6153c84881290166094c12881d5043a042471d44099f7e0b7c8cd83572d261024386871302191a9e00d82cb02920b3c36d82a71a320e34353886182a64242353cf63123a3b3487391831d1e1bec9398e7f09023dec02d816f049e075471d844b104e3d4c91b886107f60ed43538cd69d1f422c73fc16b2121346636d8f091443125c84844099442200c513414980361b6c0a487f1070e0c5489c840913833efc3c7c06b212110261a888208293006c16786db1d9a0b2c87380312306390472182a705ce10240a4925901f2013402485112326409c37083cd2d0221e4440923711c212ac26f91971d1e1e3c89c8ebd2335102636d84091073057c84844098db63efc173801b059e3b3416590e70062460c15384091d6a030427a919b271e013472790272326221c1e686e110f65a0236dc01b059e0b2c36d87f1070e0e243c187771cfe2474767805b010a3acc78587f98df62cd2042c91d0eee006c1538f75010a094c12881d5043a1fe48748f8f1e3a1bec8ed80b3025238ec2a78109821220f441347f98d12070c0ea82610eee006c153803113823464440882d010e136c2d788390df61cdc93985610ff23ee4318931b000e182a41cd67302523f02042cedd20822704440882d107200c40428f8309b616c428896551e0d3dd63c182a71236439468c8a4103aa094a767ccd119a63b2c76786fb24e6476c2b08e9704a609440e187f90c1618c47dc4e7f8eee006c36d87f107120e1c16782cb062a39fc7598ec91e1701ac8494ec987120e1c2b185af0e2e3ee2759c06b148139fe3c1801b054e39fc02d8ea50df63b24ac28eb31e16369c8718f8f216a00cc2ff88270e853c2e02d8031138221e4440882d0e8634d42ff80049a3300c468c89c09d670a9c82f8f831d6641024f7ca1f015e27ba764d1371f7a4394759c5ff10f22702752c3d9104139fe7528e7f1d663b2c2ff958510f209b47644edd9e0e04a47c1491b92363d840948fbc923704dc0988ee48e87302c129825103aa08a404384db0b5e16c42ae85610a6e246a36dc01b05960b9c3a1891d0f061ddc3a286db24f61bec93991db08ea0e542cc8db28e870b9c00d82cb0f061ddc3a1814901f23b7475a908b1c8e39147474edd85ce09643c790848e87006c16582cf0eee3b743a1874505ce0a9c78582611d6a030484582df21d246140b1958513c200c49c79195205207641e695e711022384255894509b6467c2d786e50ae61bfc9f493c5021a43f2785c01b05961e0c12c816308131024784c2e707293b767f38eb51d9d1e3e0b185630f1d05067d98140868f0d1c83b4817808a54d203ad06f00ea3eaa00dc01b22460abe23a8e168037006c1578595a1fe1e1488542af8b2a0abc7f045958036205c2ca9159028239a476e414182824562779c7d90fb63bca154c2a921853bce99e8f149d2b0b9c07948178036205c4e2d0ff1e123aaa06fd20701bd205e00d87038e060ac478547039d760acc8a6459580360aa477990c285530aac154914c897f2f9480190c28037006c23a84be8037426c70b88170b2a05a400d811f808a39a427d85af01523224a99401b902e006c70b909b0b2a05a486c891d222e13ec89e86310b5e14144e28e950e06141408f85729d2b220c74a85728b2b1a347ba8777202e43342ca8770a15f259c5bb509b902e2e8c25f8ddb892e376a80bd10d230a0acc7674ddb9bb6385a7bad10b1d9a3c9e15991829bd7125c6edd0532d72420a603c5730b5d205e25f849714811d06885878322111cd674b8f07026e423a381c6fb2391146682090530556420a275d04f0ee249cc4c98702897f006c3a08b471f7214641cb8c0717c20c444108ddb0dea127c02987c705261a1c39a881721161f3c92584eb097e2904116824e897f09748e984bf2635376e2d18157219a0f6240bc64b102d301e1cb85191f722d1c3a0801b0a8e2d642d190cd27912d6632593a48a332d1c7dc8741003614641cb816902d6055c60390591b6602bc5ac87f10dd20c4441083d9249618b498b91f703e63c9c55b4b59815e376c6f545199f72448c3a0801b1b66146490793c12d7e2084134828d25fa442254cc6af15312906847878321211d061cb9123225e42fa39ac64d27b102b60a7868c8037006c18a80ad08ea1cd40af815b1cf21adc5ac90af1c2d1cd605684751c2e006c27a804101820c54a1a868c815b006c18a8eb50732058c845401b8036057c056838b1ee902b600d815b02be02b419390af224502b680b801b87260c9c1cb909b0082006c3a090d12bde55148338595047242fc4be401ba1360e4c1cb87350d0e0104193849712fa448485f87c709f629040568f150b5e006c8a28ce10ece001a39ac735195b0f643294735a2d632b439a509b87260e5c193909aa2a701b492e5147a28a13c427686470cae152c2d651458b5e54cc2d8513d89f645da134c269187d44be0b58169215d448e5d3880f1779448685f955f0d19446623f8774a19b1ba49254f53a2ea3d4c18690cca22f1a3405684f789f613da87ed61115894366404960f194920263fe8809194d391e72187771c8d30bea1b8e26938b181437f890089f311e44e244078e020b5c6a184f924ce01b461b840701920fc461750cb8e6a430623c8774a17f40743c190e7221642e61559182a03b) (ReplayFast.packedGroup 6 0x455c48dc77f23311ca61a3847320ce0b4237bc14100361bdc1ed838712361ca4569909c923705041ed83870dee0a5c343801b07b242749e4864b0cc24eaa394d3c90dc61cb43a746f7995a2b4c32942dd95a61d1a10dc3d9221244dc8cc8fbd0e52393c05d888717ce0b720f5c22904a1050610d81eb07ea050437b8b86843707ac0a08b870436165228cc5391a3d086e5c38371142d07ae0a08fa1170d05060a0821b0efe0aa20a0c1eb028113beb958f0683d71a340b285188283006c346891b043614640a0877d203905260d890ae82831b8c277814909f632d40a092a90dfa07aa48dcdc71b4e0aac7134879a0364102427c05f0db50aa615490fe8def0d1c0a38af88b2b43fc88e835322b512fe25f8be521fd0f6e752836b95a620820a4c6e309de0522118c0af20b1086e88690e9055646120a4cba309f6149c603414189f64d1203ac6e900c721e46a1401b803601d4031814904363b040a082c10dd2492c2ce86f7269e2e6a10dc14900ea006c1ed8ec108ea22aa0bcc06d17bd0526031807500363b040a0814905824334891859d168e4d3c5cd877502c22534410848306d640e20a4c01b00ea3b040a080631d060f6c72f8e5711564464a9087370e124d3c00e806f00da03bc2ae8fb90f8e288c11885bd0cee114a031c0750036018c74181491d820b0488c414980ea018c5cd801b11563b02031c01b0b2a0b0448d884f00ea05e4057801b07b6397c9a7821b00c601bc6908505090215b423a93cd029228fa48dc01b109e165403a88ab05820f6a455c70524e522065e789248b2b006c42788810eea11e400d884f0e0a0a8469095050b29220600d884f00ea1dd45a3848304a2201c837484f80ea3b0237bccc11c1e1bda0d9cde5036637f2204ceef08123aea03ac01b058a01d210dc47f0435101e76e8e9683a7246c83240df97264f7a03ac01b00ea10cc00d807503a639047218407109e0e2c6d580df10f31c0416b806f22a5213e00d88359a861d0e23f8b46880f074c7208e43003601d42a68393072e0c54380888505ae350c037806d08f2497484586e5228e451420385f5259d074e00d807503a610ce382911924e5074e0e9801b1a8611fc219838b168d10ce00d80751a860b5c23f806d110a074c18a854d0eee391c8458e45228e45143e5840683a7006c03a8dab08e20e4206fc6b50d6e2e64150407581be3904721801b00ea247415e8701109e215c31681d30eea0b5c3e5806d186d037e00d8075123a0af421987052a0a1dd4150806f00da1d0c17388791816215c41a84db052634d46828e39097a02cc094802d0a36037a43cc01b00ea247415e84330e0a0a84036806f0eea3ab46698cd1106b1ba492e4743803601d448e82bd08661c14150800d050a0e44860916a8bff341c7db443380ea247400d81d384be1c043748dc9057a0b5c6a1800d00de01b4b3381e524b901d603a883900360b1400d81d30bfe0e5a0e9c075233644e40e982e71c82390c00d8701110a3efc1aa82d70866350c037806d1a4254cc8cb925d0b5e1c4484e41d380360b141c94075803601d40e985ff858a22143ba82d72196058c69084790b2b45ac3b891bb2495074e03a801b058a22140e987f107160b5c6a1806d08f243643bb8e4721161f2c72284ed2289074e69b877721090216006906280eb006c162839702c6057c520401b810a1654042801b173601d476086fb0e6e11d43b640339e4233a200dc01b00660b3403a80851d8211d450a403380ea021400d8743093605e40578feb054e0b44374870d0e2e00cc2888ec1028256140b085370b5e04243428563068e11cc126883505ce074c8ac911d1f56455439385ff0db2480a41ad4352816008c05f8835263648fc953969d239500ce03a801b0e860214168804b093605e405782a725d64e7c0a0816100651d0e03a874188ea4362164c159290500ce07a80f90b6202f417384db068e11cc12681d50066074e3c291391d9a3efc09785ff115500ce75d805b223a45547d580330bfe4262084c0c1063650d203ac0850036074c74182cd03a63ee40428b9b02f202bc7f5801b1d82050439b86fb0e26042459a8cdd0b7a3f7c66c907b0aba114c33b8599015e28fc7908ebb1e8a04a403a41d3810a3fac00d8fb903a63b040a082cd0e1a1c4c38b815d0b5e0f6c2d886850aba1cdc29b8cdd0b7a114a0e9c08505923b040a081610296074c3a080ef0b321fc483d8e068e83021497586db868e2082164cfb9010a05e4057801b1d82050438b85af0d0a15842b182d1009628fc0a4825304a218c40e181f902124c6c30583ed05911a9e1a58fbc88133fec8ab41d38036021416841499dfe41ba084c7c7168d021600d82cb021202141c487f11402057c82940858212052404281d308121fe43a041d3803604240a480850596442c0e987f108123b243a044098212102488541498036042488282cb21520b3c755910b054e121c1c387f114023d2c0608475271e43647fa87d303b20f3421d88bd2bcd021600d82cf02123aac7cb805922160b2c0a486a70fe20c5404246a7803604240a4910b0596280475a84098eee44320a4c2cf1d563e5c02c82cb215200c46e3910b054e24740e990fb15ea21e44409221105a224c88686fb0e821d0c829410980361b6c1678ecd0596052448e8f630d4e1fc41c383890f1e)) (q (ReplayFast.packedGroup 6 0x2ac00d87050e561b8ca77874f01de1dbc2cc82c702e102b6055801b1b6a02b45a386531102126c3988757089608f4121870121b202ac12f801b0dc64b0c3698fdf168e2ddc86c90fd018a4a9c0d886a90322063c58540c581920fc4b098b0b19e22d72056c25f0e561c148b5894f0da502ae056872902820e5c00d80ad02821ca489180ab1b2e201c15440ab8156006c0a092ab0e561bec39480ad068e3ee4846834d022a1dbc2b180c4822b055c27d8032815b1ca40a09123003602ac39586fb2dd64aac84b8115065202d405691ba822b02ac00d814125561cacb75872903a61bec89188210ede46ec08a83f5097e302443c4115a376133c08a86e30eae0dacb97814d08b903163e3872b0df64aac01f876f0c5a15a49a180c5106e14b411983f51ede13f20a0c01b01561cac0a081eb065e4ad20f5c01b069a1ca47dc814103d614641a380ab212e1c5c1918821124e08c4b2041eb8282006c05581d38e565bac077909682831ca400d80ab0282074c18e81eb068e0b3c37f41eb803653dc395838902a61fc43a786ef09dd074e0a08729003602ac0f5821b068e0b3c0e9421b8e560e2495a41eb81560d343948fb90282006c10d8d1f0a6a20841ca8317202a149c34387f70cc60d1c16781eb080d0d1e51f880f14ad086e39583891249050600d80ab069a086c3948fb90f8e4234343872b0dc61bec01f87170ede10e481286cd0fc60e840a083f50a5a3fbc3cb41418156006c84b82e70e565bac28887291f721c5c4108347211a0a9c3ab82cd02821a521d0c34d00361b8c3948fb9211a02ac37d872b04361dbc81296eb212e0d1c3e3868707420fd4225847f04d20b447fe814d0f12423a1d0c6cd0e2e10e4166827504e655bc7ef93d32b660e8439781c124b50d1e10d801b01560c76395856320e9086e00d80ab212e25340ab834d0e524234153801b01561cac17389870df65bac410876f068e1a9c282831d043614ec494494d803602ac39592b500360d343948fb91a3e149c29a80ab0e561d2c4108347125241d48468769204924a62de8734828b0514af7445d88ba40e2493cfd522ad05ce0b98d2902e124963a9874f0b32563248dccf116ed213ea8d92a68437086c7a246a78f121a9c8844695869a1f1c055801b130e213c7ef90ff223a3aec7a29157242e02dc016805b1a3a1a52427c7891fa91cd634384528e5311d41a646ff80d61cd236dcc7714950d3600d8ae701550bfe37194ee82af055c1a682fe87b312842518da082af055c77240ab815611d405587e727923ee21e0c7e316890bfe7d5812d22ad055e7a281331ec102ae055801b0eae006c37180ab0e62098417f8b4702ae37dc1ec89d309360b7c36d90d90e2e1c345a283c102ce24921e0c0ab13a60b7c00d873104c24364961849b124a149c2d785730be61f7495387950dfe165439483c10ea3584c61847299e8a1dfc7b246ff83da4e721e0cb9f02560f021ecc2ff168e055c37f83d902ae249237fc01b01560bfc5a381570db6249427d85270b5e4aa437f89d30ae51b6e00d86e32a9a02aa10dd0c304363eac8aa803704da519cb2a434d827204ac7de42ff82ae0b440ab84bf1c2d0b766d38dfd05fe34120abc01b0dc6499405541418282055c8ab8f591d95055e09b81391d7505067a28f591ce102ae00d814102ae02ac16e834d2792197432587c71caa1bbc16695dd1b2e49e424d94eb1792537408f85448bcf1c5c053434d8282006c16e8e55008a02ac166849b069a017c0a680a909f6249216ec1572c5602ac36d849b05ba0d340aa8924869b0d1c32942dd8e520a9c36d814100360b7417383350b2a0d343bf85e68e5f18c4b3181e70c164b0c3ec8027122a06d216ec6db00361fc439782dd0ca51cbe50087528e531b6c1b58e168db702ac0a082cb1bb5165652e83db9006295a1a6d0ff223a456c75d93731e8902ae0ab801b02821bbc12e83db069a011436d8b47109e1a1c14b87c727922f24325865d0cc2366419a82cd2bba16540a88bbb0a8a58dca7585db015516569e4804504ba0b34054811f177658da1a6c01b02821bbc0ab8b4727921cb41ed8b470fc609741a6870d19b90d361b591228437455428b915682af055c10d8729213a0d1c1a685948e53055c84e909f06e21652381cf3f1bf9086e0ab87030e523ee424d909d068e055410d47038e061ca484e8f2917da04d484f472982ae165484e47038282055c00d83350e0642741b8909e8e07253407c853922ad179e78b8f6487b3059c24d43999dea3d7c2e28f6686d71c0c4e2434d829a179a16ec5951e520bb41a6415780360504377825d06520e641ec815717760dac1c68285001a003c16e847b024a1bdc39785050ea10dae1b583d88733050416583988def15ac49384d528190e6600d8141065239541cc8deb12510f661ec909c8437253448d414182821ca437b83f50436547c24d434da1f60d3489d472984361bdc1fa81410db60514168421b8dee0fd40a082a700361ca4511847b05a2419c50a85390435288e3948a2327921f8c00d872d0dee0fd40a0908d1a3e14e45dd8b4494471ca437b83f500363ee4511852f0a7242741a380bd08f603da511c6f70e523ee41fa909d068e02f423d92248e531bdc1fa8141168e1ca43294a15ac9e086e4a6821a940314e4492c925129b1df43c4915a924b) (q (ReplayFast.packedGroup 6 0x19cc032862b0d2615d499694432cee1dcc51f80af18ce11fc057810318ae18f461f47758d4602bc032867325ce510c5b642058206080406a820512c51d863518065288602bc397c7fd18e918f626486190d0206fc3e0863d270d1a8e405806528862c9a032c6a300ca51c4124872994de1c160578ab68d4701946b6862928e2092435186ff96761aa60578c728d470194a388249047e35b431484570b4a4d54661867d0d4659ac353c80b164d1a8e661880b0fae08cc5934695966602bc633467d96da02bc56c421b984e265c615414384362b1a032c673028618a434b84950ce6050c314869704961204032466186e21d848514655815e27f231cc0af165517fe9998ec480cb17fc0328673028618a434b824b0d2615d49968773097e11f40578c6718ea315c61f8c250cfa1d74264861b037a1f0ca0f885911f218e4487406580ca17fe53780af0bb741ac55c40658ce6050c3148697049612fc05786730c521a4c2ba932d0ee628fc6338c7518ae1d74264861b00f6019463597050f625afc0c39277187e356c3df81bd11fa18e44754065815e115c23e806509f311ac5ec44bf964e11e64028b3c828719cc25f81430b2e125434c414382862b1c25f84fd028613e425f8b770bb617fc0d884790f6e2a7ca2282ff032a408a2ffc467097d176e0a1821b8ffa2b2a0a1c4f9097e115c0a1847b0436176c50484fd1235176e25f84fd09f212fc5bb818f0436050c23d8773190a326c4b58b7a843712fc10d84fd892a48b210dc4bf09f2050c27e8b7708f61dcc22b85b50c3a29445238a0b0cfa1324100966b043606ec7bc87d5122113f627e8b7708ce06c43db8429185513f65bb818f08f61dcc22b85db09fa11b40d887b708f23f743cf85fe89fb13f43f845db96ee11ec3b984570bb606c43db8479085217fe5af95650435176e0c7848708ae11b49b684fd81aa0844433886911ae211c2c18c5b12c6040c5b7414389fa050c64d43c1840206ec1e0414389fa13e425f87730286296c9168241190a2dec654820103762a9a0a1c4fd14b613e425f8b7709fa1dcc0a18473031e115c2ed414396ee063c22b846d0fe203541088869108e32141bd81428bb7176c486886b1ef2084410080d508d22d422edc18f1d8a5b3c4b58c8489fb13e427e853b8ffa327227ec4fd28ed14666788a0a89fb12fc28c899709fa2ddc91682410a5b1ff45be44fd8afe01ec22b818f09fa219c10880d513cd14663b987fd190d13f630e88d7263d13e65378b3b097e13e484089fd166611ec4cb8ad889f31dcc59544ef901627ea25fc673014e12fc2cb88230d3112fe25f877309de092c9168cc3156e13e451f818f18ce315c4b58b6c89f32c6c53389f3164a2c7c4cb8ace89df12fc55b84bf18e6029c25f8773147e319c62b859118b623b440e946f0d4512fe057880b1675029e5038c75140e1ff46394065956e28fc62b8c3f00f612fa030c0a700c201948f044bf837a0354309818f1d52084222ec613031e077221cc1011ef90f063098f79031e3aa21d0c583250d0e2633885da86f32d940578ad086d728d405789f485ff559417f434d836210a2197cc7518d6315c6338d8f18bd0c8e76a81d9205d0c76612961f156d0bfe54f841315550b7e60b8a9c8553075448c841b18790a7e15c960c847b31e460a4233956e086c5b641cb979a072a111ce1b05a213c43808122843706ec100866d031e4ac496d41eb831e530496d41d3851a0a741c890a683672dac0378ab482af036c2bc91a302c63dc20a0c0af06f20dbc5774137872a41ca08acc8b267231fa037c23b00dd031609981391ccd02b609b8ee28157246416c406f8c564ef2036c6071831006e055801b110a01b40558a87003501b605582c7003601b4ab5847f168e006c03684712ad501b616080aa803702ac00d865501560b1c00dc01b0067436423a8fb8803702b403782df006601b4055801b07260cbc18b8329018a385c329859518fa055c15c85fe815b01bc16f803300da02ac00d80ad018b05049e440ad8ca602b42ca406f8066006c9a3803301561c143ba801b0e5601b40378bc5072d00ce05582c5003600cc6fb81151102427400d811505be02ac12f80c5003600cc6fb81151102194a08ac01b006601b4395806f213e102429c96ea80df045423a806e822b02ac382801b0e561db2062d3c90e5a0f02019c03300da0d1c019806d08ea1652056c0331bee2202037c06d00362d1c1a384090a3200ca036c01b015602b408a806d02c6056c38086e305ae1c7492b806f106e14fca9e406d803602b408a8d97015637dc0628881170e427438086e305ae350c38e806d0f9618b40d9414184be1c0437196370e39045606280ad0156006c08a814103a63ee49e482df04be58dc37194f483a70a5c343838b08f213e414f864b0cc21ad46cc414182822d1a0abd0e91f1e0d5485a4141822a0e2c06280ad0156006c37183190282194c70b874f04461afc93882a118fa0034037806d05720a146d38da924b905060568d43015504560568115106a02aa08ac141015a02ac00d86e32c7a04520a0c0c5003611d432986e32a9a220208ac1710b464b4a062c0ab0e0a006c05680b5054203142cc9086818b0bfc00d40ad815a0b1405540ad818a0b7c05680ab04be006c0a08fb90e0204520a0c47501590456371810c818b) (ReplayFast.packedGroup 6 0x19fe33f851980be0eac102896f0cde0de422b8a0b0a321d86b258a2c8a330de41a6805f08ae01bc28c8b768d4715d49aa8b768cff081402f849912de190603284690bff03e43a995550fe10eae02f896f13fa0d3402f85e123be1994539820506f20eaa197ce33065e1fc21d5cad91666140c08183aa8bc3125402f43ab91ee279a102c47906f2017c0328457040a55ec8de86650ce203fc5bb818f16e208046dc420580be11e44b78379069a18a40328457149a322c5b883ab040a279a28fc90b0c82147a27cc46700bd0cae0c7947f01f20cdc19583899fb21e147e7437988e6017a197cf0d01b227f210cc7450431017e25f80af00be31d2108c863037e5be20a8c5a72ded01be3d888050f7d017e03284bf14d602bc1a6845700be01bc62f8c2504220cbc39796772dee50e433885a702a10cbe057906b031a201c63593550b4e167c057867d18ae319c10088d4842302bc62f84fd015e07d633e81eb8aca30020e7cddd14a901be25f805f015e0194612806f1da259f411f922d18d60654197406f897e02bc02f806518be11bc1a684fd01ae01bcb568e6303864b9c11d8671260231ac0e781f5088630041b8875f22c60cac7b541cf815e166c05194bb17f623641cb94891df23d340ca8381171501be03280af18be035c22b906b039e11f40578c5700f601ba0e7d06b00ca02bc62f80d708ae073c0f58c6b26aa15d42cd80d7015e30fc6338c2506f21d740c688f904224d2c2f08866839f41ac03280af18be1a0c22b87cb039e0e2463585b909da4d521c4c0d70c520dac1088867121217fa037c0af184a0c74995405f80ca12fc057834d0ec213e41c4805f00de0914a1c947318be05465b68c6b015e16d433f8c57187e319c30787c3037e522a037c4bf0ec213e402f806508ae1dd42ac8201015e28fc4898c3e80bf12fc057834d00ca5ab4731806f10621a8c868805f02a20f9c50982cf08d610fc5ec8753114913e6835834d097e13e405787d5101e31ac3dfc7b10f7d203e057935b0ce231aa3eac4bf0faa115c403ccf10cf91f5625f806509f23b44b3e823f245a41ac0578c6b015e063c1974775815e317a27cd06b00ca12fc057834d09f21f543ba8c6b0f7f18a4032867113111dd6032834d097e13e43ea8457031e1dd43df44f9815e1e643d884f918d51f5625f80af0faa31ac402d35509e2386a3eac761097e0d3422b87bf0faa07ae05781eb0e2e1fde5d3841b187d1f5606b84fc83d702bc0f581bd187d1efe25f8797815e019462f44f99d8a2434435818f015e115c1088dd709f11dd60578d8c8ec30d3431487cb0fba0f7c1f58761038e2e5499a4761a0d60d3425f847d0f9618a43ee87992d7e02bc22b8c6b015e59ac5b6447788ee298c2068a648e5f59dc323824528e618a434180fd038e5af4b7845c996662cacae2875d0b911a8eb5684fb00dd13f66b98a3e88ef105c2118b04869b1cbc351908108ee5cdc5bb896f069a13f43b08ac7287232a46428c351b22326a27ec72f0d46420423b973716ee09244b7834d031e1d840ea81b11952321427e859f0b0a3f5a3b0c4670d451cbe032834d192111de1a6847714b51a8e84080af069a31ca29dc18d261d0dae2e080af031e2a621a6d08100ca0dac351896f2e6e2ddc66587fd069a5bdca1c85750a7618446498c870a06129c26493fd252e30e43a2949a869b1ff41b586a32e6e2ddc56584670f6e0d3461c46a388ee51da2f5c1b10f6e10a2111d551044513f656384fd19411726264917e89fb30d40c88c9b1b1e321223bc0a709fa17ac053806508ae2cec5bb8477048e324490a85c9186a1a8c2398b7a8d47035c54b820127fe326c2cd8c848b93019464880d7048e049c23680f90fe2124ca4b4477814e17ac59d806508ae1a8c5bb8ccb158e324461a818f0c26035c108886710ba2424a0f8ec50b92312c252872f08ee5b3a397c18f1056321454b83c12b22326a2f5c5eb20fa035c66184570d46586c354c7fd18711a8e23380a68bd701943fe8c9288f30194597437981ae218c477821127e6565a1b5ca070e5d01962f58479015e1a8c032862b265a19cc97394432cee1dcc3f3837906d6282c51c8a3d04021f1c3b0437988f202bc032862b265a510c633877300ca510c23c85eb0fce02bc35487c706f2080467e8c5686f317ac3f386a927921d64220867300ca4b9cb3b8479015e510c315932d14061dcc23f86930aea1a0c1bc8b6116aa5c5c48188491142258c6998bd9168211ac256926b0e1a518c9af46a980ca510c35186a908f117ae23c80af0ce60194a219677147e0194315932d28861a5423c8775040202bc351867300ca18ac349857528861dcc22b8103040a2f642358c730bd6315c2648c751c0630fa2f5c0650c564cb415186730ee61a0c07e87cb038e58ec22086e528c651444cc902b1b8915de2bb9397167d15660578b6c88f311e43ba86a30ce6019431586930aea4cb4a2196770ee611fc3f385eb13ea27e44fd89f10f8e06fc4f789c9020e15622f5c0650c564cb459984790eea1a8c33980650c561a4c2ba94430ee6040c3f3847f0dfe1f1c5958b19037e33f42acc641273111e63ba867300ca18ac3498575265a510cb3b877308f22c6c58f8e3f16522bf42648559120621dc2f547758ce6019497394430cf91d864e489ee8d471a8c3ba8761015e)))) (q (q (ReplayFast.packedGroup 6 0x18ac108806f015e017c032868308ae06cc10e820104461f1c93c926b095a1eac3ba832b06f2295408a89b1135e4c94a008863052e4f2408691f30cba54b498c4379a4d61e6410080af147e02bc9928867121228ac62b432ba4d60874385832b284646f43b38d472c664a9a195c7c7040202bc151832b12be28e4b1b8d57143d0cae54b8694844708040578c5d147a035c2c5932510d2211caa78bfe836703a403780af00be06cc93583eb10622db20d9c62b03aa084403780af00be019462e89b3147a2dac4da81b301ae08ec24196ad1cc6067c46189e517fe0e5c61e90d11bc62e92074c22300de03a410880af00be115c1958ab72d2a59aa195c0af19e22ad2111c21100de02bc02f86ff24f231aa108c06f0fa60844661922d26aa15d433880650c4203a4057832f048a4d6c2cf816b02ce088c55b8c570d2a2e9c30e81bb08622092108c32b00de02bc108832f28720544b7b8575069b18442e086950246315c3bb8d74865f0844074806f08ae08040578a3f01ae4c942c58869108e553c600432b80de03a422b80af19e22ada108c79700dd08160828c00839f02bc34a884518ad04de0ea85c10bd504565ba80af039d01be108806f2e6e092408a805f0fce019409b93c926ce167c256926b0f761f3c6b34137ae6e2ddc4b7813728722c2c5978b2b16761e7c0448b32826f5cdc3db8b7703622c2c5378429167501be108811500be1f9c0328457026e01bc9e48759040a03a210cc6830b724d5491686710b4e167c0b591cb067a27a49b54205965e2c2c5938b0106de0864537967728720544338820484332c9c20696392502234434a885d0b3e4d544788b3681d303a402f421180be11d44fe805f022a120422b8137161619f453a8b272c7223348f993c3160104de02f847f1631048e635844318ae319c3359592822b0454916847900be04dca39812323be4d9c325859f27921d64102cb3716562ccc0b6c60f09924f549949314824711e408a922d00de2ddc335806508da38cc3a9813728e6017c59d8b2b2b8a18442c281232b262cca091c5852076167c32591a10f9e048a09bc06508d638cc3a98467022a29d409b4141885a105420c8ae8822b017c10280650f8e05b41228249022a11e422b847f08d6590c7198759164e29bc58c8b010282105c2489281119a234c34a91f31276581c3c580ff0b0a46f4595420582da0924037416d892a045410e824b00be01bc3e3931b07d2019468f846b01f20e546e687f0822b2b64240805e81d3120433e406f8d4e1bfa02fc065069a017c03781150bc24d9c9168b7702da13e464980e90b3e30e440d8c9c81d30454032805f00de17840b684f9192648b45bb8205040229740748c38840b0de40378b7c82db017c037816d00ca04542f0806f06f2115c6498b7d14ba2a5c64e8a73190d05b64b78c86822b2cf4037c16d040a017c1a6832b245a2ddc108811504024d9c2ba84f900de08642cf89e7094e036c3a2852111de23cc47c8909250a513c0ca8c2a843328b40ca944f121a21ac31b89e6822b0d34195936708ae04540b6806f040a13e402f922d16ee08441008a470b3e15d463f8c270a0606544f3866f01b60862108c05f069a0cac9168b7726ce05b427c8205022a0de45b782110b3e2d7c40d8b72865705b4195805f0492091c27c82050cde01bc22b876113d90cae02f8249042301bc1bc8a0a840b01bc0b6834d00be019422b832f0a32080427c8a4d2e6e2ddc678973704924d9c2cf85750c522afc6458d9b0992310c7018107180901be0b6834d00be115c1e0820501ae161c1088201264a219c484806f0bc248b45bb8d5114562fc49ff8a9e80df05b4102821108ae0804992886911ea0f042c380d7024e04541a6805f090e0194236806f16ee129c6a8832b0a42091c6ef936c84230f04102858702da035c1bc834d00be115c2f0922d16ee354453b92990f324fdc3a289e6840b0f040b6834d00be18a403284570bc248b45bb82050a3213e41008abf1852366c9898211188514661bc806516e10f060b68115069a017c3148457078248b45bb832f0a3208044898c41259e1e6494e8abb25420fac6cd4519822a0de45b743c180be126419781270c82017a197c11500ca31ea195d22d00be01942369247143908161bc806508ae01ec1e08b7082db04541bc834d00be0194102832b065e2cac59791df0cca48b45bb93670aea27f45378ad90b3e1cbc59985c9163238cc3e181bf071605b2197c32f00ca0d3402f8115040a0cac59791df0cca48b45bb93670aea27f42cf8b330b921d74719884508da0644585432f822a2caa195c20500be09244fe420588f2017c2f0812700ca11a407c8753065d04562ff8a73069a48b49b3832b022a081402f896f06f218a40328a4d13da294450582010a32366c51981bf2ae628922ffc115040a017c4b7824713d90cae08a805f12de27f208ac45706f21784195834d00ca017c102811512de11a424985fe822b48b466593670aea29cc26d8b71157e045410096f50eba061ca1d86b08a335bd41f583ab8fba13ec9df432b840a0de41a6805f00ca2cbc195936723be29cc2ba866515b22ccc28181030eba520447d88e32afe279a195c05f048e29ba102c51900be0eac33f922d16ee08140ea896f00ca1efc0d8832a8f7f017c33f8205075625bc032846d181d) (q (ReplayFast.packedGroup 6 0x1f1c9e487cf0e3a1d649778a732dea13ec276818723ee06e41a08b57144a5264602434188d62dc45b18b73141604141a096e288d720148ff828d1f2a3e2415c8e7a86835c4ca88421f88e611d44fe8b1915b22cf458081bf0f8604043af96e3113e4be494189550c86087a13ec63127b65bd478a88b1120211ac13e844b2a960d020d2d6df1ba218c40f993bf03f6069498d81c5005256acada4835844e543c090895103e50ef623883bc9057206c59c43bd88d2207c34883bd1892295c23a8ca718221d7c411882588e62de2411c89d15510ef604a8475171e0ef4b09481f967211d440dc8031679203e02f849a824304842cd8c88900f25f424d46918d2211cc4074691900e206c23a90810d22296a40dc80708ea42043fe87f6901f11d42964807a8861d02402cc4317ee159451947f794ba30542b28c928fab17cc30381fa8fa32de404a8ad88ec34b9442c43d38b4e0f4c9f2467fa8f229b20f0c613031e1d8482681e0835709f4007805f0c3e19c40d5867e8e5f29bc30b872e8f7f15b42b784d524e51e7e5648ac48f2f060c4a841e194162d8c5ab8079037a24f445a81e08ec331345d48b7c8c7b18748db4103820618f2200c40117e91cbe58c89fd167a2c046728a6e8b87170c624452d8a5a2dea36fcacb152a27b455d857715811ac67ee9095041e3c4233fd5ad18e119066a38db48c5f5b6c6e04625835218943d885ff0e2e16ce1fb85b307e5184619c834305c21d322eec3e1199a17722e4cdb502aa18422d9c3e1294113762c48c9287ab40f41db903e877f00642d9409596ee183404a847508e20da20c5c18b103d0da629d8645127e0c321acc36906b1025623a80950d16165204ac47516ee18bc0ca80950c1a14ec322847109ba200c62681bf1a2208841df83cb07aa172226ec53b0c8a1a2c86c880309ba3132317c09508ea584a2e4c24320f240fcaf28fd2812b025423a85c88c4346ec317409588ea1a2c2ca847516ee1884238867f048618c413296df012a08043068669100631340df91b11d4621bc2ba85810b1a470c308864100521a9e64e8bcd190d19fe5bb862108e2200c33f847508e21376401860d2c2252f4826858d09ba1c5c643467f88ea3132310c4750c4119164018b7c8c83098c12e83c08c6f3d0c5bd4621900614ec5be46118d861b243b68bba8bff06a43d895e915e6487c1fb45eb84c609741f845e19a7e0d0a0c9c00d0032064a2e4c68b21b113463e484d08b5f164c9a844c38b72130a29dc4810a75155e22f801a8a7702bc23986448a4316744ce4519815e31aa284c0af18ad13e607495d489bb313420d8bc080eb0b0403a44918a1237ca23bc60f26290de61838378884b02bc23b42a988560aa216fc42505bd120e0938a0488f30f1c79a446f80be37b206ec02d01b911b6797921e88d703a46bd446781d221d2221c7c51fbd0fce07483f287ef03a41fb43f181d20fc21f7c0e907dd10b6074846e885303a48b9441981d2118220bc0e9253d05ee074817a83cb03a40f243f9acc627a20c9c19303590fae2fd8dc287d30fe44cf43bd87620ef21f3c0e912e10f7e0748d84878303a467643958b7e155a0f7c04303dd0a06074828086f34e8460d43758f924c621a6c2fb1bf50cbe0748fc68657146c44b4141815e0502032d2770f320192186c803189908ce28285992b725214073422398ea02bc59e40e981d2017c2338b4684331254952420380be2d1a074c0e9036702bc243805f20b103a6233805f18de5b740d980e9038e1f44240821926360fac1ef820324b508663e8805f043218c46c440e980be03a463741d3a01a45842e2916881d311ac5ec87e72dba1f1c0d9863101d2017c4db8ba7187e0dd498d96430f9e41c448087ab07d60fa41c88c01087e261c49181d321ed03a602f8c6f00be4234074871300be088c074846b0902017c119825103660cbc1ca8bd909021a1c02f87172c0a0c3421f971916fe482c84b832a865f0f9c69281f2865712e42fc95f4861b16bc50181211f0908ce0d980e90f8e08cc1f4931a846703a438b846b087e10f40d9809d0f8e18c438987e717b258ac84b931b0f560faca0095a927be31448b68bdf279605ac0af889104661374a5c42238d86088a122c26f117a10ea119d0ab22260c3479542238d9a1b2466e421987d64c6a0e7d62518d106ce233805f0446073c0d98c6d156608645b48b2300be115c67896bf18d1088e0e7845704325b7455b8b270cfa5afc6788c6a8433120c0e7cab70432073c22b87f7164e49e46358481046508660d9805f0dbd073e23f8467039e084602f8c6e839f119c24096dd0f8e017c61f846b2c861fc4127843d087e002c84b8b8d20fe0fec82a82c505822dfa08ac11518dd06ce3e980e8822b02bc59c40e988ce01be02f8fb880cb3b145bb405f80be11d4037805f01d21f9c057806508ae11bc23f832f090204549e48441087e1d640d9967728720544b7b86710aea19f41008211015e30946358195039d084661d8c59189e51ec5fc41b38fce4f243148d1f043219f40578c25156e459c6354115815e0454b3b943902a25bdc3388575198606cc6118c5d18aa206c63241b3869a317a08ac48108fe02bc16f867d0dfe29ac0578c25156e187429d40e98422017c0748115048a59dc0a8864b0dfe4f2493584ad24960fac9e5411581d2) (ReplayFast.packedGroup 6 0x22dc2388c49127a385c13990e10e260fd43a4844b2586019465d427d84ee06ac03080ef043e090c0f0838b012a1ec498292750f920a2a0d5c47504fa0184077821f0492090c0f0838b04ee1c342e4828b012a06aa145c5252096110c5dc899b0da506ae0d58b7684fb018410f8249048611d413b8e170ca611c413e8ac5194e2de46188c4904022e5c67b427dac261914b088617084e578213bc47500c2087c124882a835706ac19c87d0843f36b403041e38e4219241e941e180c20e2c24d82490e8106762418937143229120c5d01308f20f241d98fe2820b311456b810515a905f661994e882431b6469340d38382407a068d49f291a0d0a04dc9ff012a2962030c4710136018409080d104e60e1c23a80d308e60672069c1e3013704841c381e100c211d409080d1075211cc0be8273070e1c5c2ff8b770cda16d404a81d50fa60ec415384871892320c3e889d714ae276c4ea89d9194e183c10081bf15521f0c4b6886f10e2133443291c3116e034c1e0839b07fe100c0c5843b051622ec04d950110220244a54406188e2087c0308740843f04841c380d10e82091c705417d824203441398387062e11d40be8473101e091c238819c82fb2ce418b8121070e05f423a80d113be09f2030c06101a1078e090838702f903460688121070e11cc147880f048e078c54f8a2d16be2fd42b28cab09b1078e068821f02420e1c238880f048e0a3c239847503c629dc5b1818d08222d5c5be8a0b0e1a18a402f819d04ea1d7c1b89151200e1dc4939876d0e561bb499680f5067d078e10f80d102420e1c4078247051e017c23a847308e2078c8b38b7725f6110c33885b90e1a18a4341819d055e097413b82750da647441708765067e48ecb23846d1709087e238828f08e611d410f833b05fe1ff461a42ff81a211d4239828f043e0cec17f87fd18962dec56381bf08220634af094990c3632443b98c84867731346548c3915962df4209833a85ff296c4f68a0b145a0bfc19dc61d2bc1078602f81e0851f04841c380d108e627f45858ad9062e203c123847114de572c58c8b0108224f0c438885d25ba1c5c595421f843e034623880d082fb11a42398cce81a311d4090846908e61d04386882b067630c46248a57194e2de46088aa910ee256443992f9108e21bc4328871020208043e181bf13b227544ed89d7070e0b9c1b8875f0aca57e41ae87f3191e0b4c14786350fc203445bb84430e2e2ee46418b9b0b2257da068c19501a6084c06882db112a20541ce817c867720ac09087170b2a0da430a962086732ce48b38ac484fb025440d41ab96160254618419d8e2e017c320819d04fa06aa0cec6290e1a067494742af88864d541c384750d0622b4825819d0ee209746e58bb923a21b4c32f84510e7906ae3898610833b19cc02f86830e2606ac1a18339033a0a6e2938452835719cc02f86830a7214a419d826105c2114496a4061824209cc1c3829b055e187c33881ab0d561bf4380806105a10abe090838704e60f9ca6a938d17bd0a6e0908273070e189c14d81ab0ee619c402f86830f7a18bc638429b8242017c1c3877304e60f9c38a94d7234e184213ed7031a5908e6097944c844b024469d421f80be04841c381e1848e126a090c1e102422bac50b82af048e09045428b4b170e32ac2b28bad0ee62ec20f0c47103c1078e0a189ed14ee2a5431482010aca2afc3b9932d0dbd078609082390482091c112829b08ea0eac10f824704820eac3148683083607845bb827d077a078c5ab849706b1078e03c841b04024ab4438885d03c6076c2f1818d08010ef65058a5d10da28921d5caab14ee27b456583bd15290a6e23a81430a5a069414d83ab0ffa312a1d5c07912ae22e4609421f96c628cc5fb8079043d08e609081f108e211d42ca8121047208941d583bf8c8a2de21d5c65321b20eac6538c49077b1d7c41143ab812a0c341b489df0bc6584c2079042844b207c0908241048e29bc4fe8ad9160201e40dd940f10e608944238b2b28261dcc2c58b2e868322b468f431788ea420214dc079182a2df418b8ca884fb1ec493b87c90b6d087e0dd810126ea21c4439885d108e11743519412824311c410f805f0242201a0d2d47714b504860d28475043e048413e829b245a2ddc2398b6303764ab4438885d08ba01e4519431784020404218863c8537048410f8475034a09f420d922d16ee11cc0f0427d82864ed42398d70834b2c6409081a4843f087c4be966c843f087c23a830d1891087e10f8475024243f4608828d07d2165210fc4750e82048439780950b72188cb08841b1b02556c828828d0ca5069653789fd208a0fa2090c469100e11c434883bd2536087c1a091df0c8e1a0c02f849b0c62556c326864b0c924d9c9da82e708e6190409081a509b629ccb7a818704fa20ccad58455062a0c5c1d58bf716ae289414d8c0487570eac5b88b6316e6282c06b828d020a3b7a1d5c771100a1fdc8ff828d1f3a3e6c7cc8edf0ec60caa13ec6310755069602f86830c6227ac1df827c8243017ca878835024206921dfc05f1ba218c423595ab08aa0b841df86070d5a492c2b943bf8d0618c40fd837500860efc953895088d71f7430287c90e3a45ac2b9427d8c624f6c0f992a52636240413e86ad2d450d068ef86470d0618c4aad93670c964ed4256847b262e))) (q (ReplayFast.packedGroup 6 0x124c24a862301d20184005867503c22b82151c06108021b8c1f4805f0ca610ec20092ff00c21b8c3a7872b07d20c7c00587f101d2017c21e82a31baa3494a2996b314fe496c87e882b1ad2270c17682fe8547100403086e30e9e1cc439683e9063e1e8c209800b01d210c42fd844100c21fc49028493054510ee200841300c21b8c3a787310e5a0fa418f800b000a1104902843d00c21fc45a484930f460a8a218d275263606c2209c5f12e65100e1e783c32251100602f874087ff10f49b143e9802a497c3a786cb0e5604321f3d0bb06123cf21eec06101f21fc219fd0ef06123db207cc33f1521002e07c849500c21fc421f800a86f30f741f383b706f23fe21f3cb4f1e610f7658b82ef05f60edc7a040f9802a125407c835301d2008c02f806107ba50a491f970d001e004402288c708ea54fc87e43dd87ba0d841a9843d07a50f7600a80f901d2008c02f806111824d748d686b9168a1d021eccb1507ba0edc1ec43d387a60f9c8b783c523190f9e1e983d1076e45ea1eed1491eaa0bb489543d9962e40021e9d03520320ee481040f981f20d8623a831f81d2017c3a8418d8e8a310a07cc47500c21fc41e9826709260d4c02f818d01f2090c238865307820d8469890c681f320ac03087f101f22a242ca418d80c21fc41a9849307a6017c415818d21fa109c13390dd139a377c18f8a8287a710fc02f84751c2e124c1a980e9004601843f888a501f2063400bc471002d0636249835300c21fc4452805f105603a495f8a5f031a43f21e0d03f081e0c321dec5d30ced0eae1628062873b1d145b8435380c21d4a17fcff106a6403a151c84b15c508be02195ec8047008c110c9b7015e260a0edc0f5123903ce0c58fe4804b098412e852507b9008e4d1822103b6008c030825d004a004c010825f04c659bc11780f311ca05740d68fe90f122b72117c25d00c21fc436582610d7a1d3c45242218442076c03087f10d9e1b2c12e86c50d7a26445d98948844311c44d341db8926008e4d1802300c21fc400d845f1305008e4d186cf04ba1af41318023092e3f6c064402380c21fc4365826104ba004c01086bd28c22edc011875483a31ad4a4e4193802a2d12089c64b290d009e00a82612865007626b811329a5005e1218061071a2f4c04e8017003a009c5ef40d9984a02960578b0a804f585c35a82a4802f005400b8192803b58641684015802a007415186c32ae2187c9aa86710b361aaa00ac3bd1372018400a95710d921aec0524015802a25a40ed89b900c21fc4366801d0d761ecc3648755139659d406c8e311ee500560ed89b900c255c402f86cd003a1aec3d982a3002a009c2cf9439207609244c283d9035e19cc0e886b083b726e403087f12ae2017c15180150d921aec0ed859f207609241ec8bbb0ce607444c987552e41076e4b489b900c21fc400e89dd2ae21b2435d874f1c5238c44e5967501b21f5c7ad40a58e9e38a2011d73501e50076ab8801d054618a46f087c72872232200ec22112ee008c052801d130a061c24f80af031e06344d89669134102964ad80af12c1007601182210546127c00a86c30d76007417f80a5045e25fc4bd842b00f2076c42e8921073a562c38e439d93b65c9c2d7422f803a005411082ff014a008c36486cd0da21b0c35d80af131a01e411742ff8442005400e85e700461b2436686d10d861aec4c280af1f7608be66e802304420a8c24f8015004e4becac581af13563a1c2c88cc50b2e3a22011c6bb00c21b243a782ff0d760184364802305ca0054079828901d211d43208db50fe208bcb9042ff8d92018401182e50d761d3c0308015004603cc3f882ff0756126443f42ff80c21fc400a86bb17362294074828884e70bfc7034221873a09cc1e0822100c218c415186c90d861aec02f95a7101e1d545398857075508861e080610fe209cc1ce82a30d0a353400a86cd004e008c00e898513b625a44d480950a7603545c794c91e0a0ebc4d281bf1e06117c1db8220878326e41dec0af130909ce1de8273048e55c2139c27304a10eae364802305ca2472139c39d0c620a8c25186c90942008c36186bb003a017c1d5811b1ede15cc8dc868f0eda1f1c33c89012bae1d341e0885704e60b945cd43c1894616ec39a891c87570a8c24f84a32dfd0e7631882a3002a008c07980f500c20eac1ce83bd8d9a08eca8543ab802a008c31880f50546569cab8439da65a09421cdc539251d0e2e28392390a850e1e9aa97070bd10da63398bee86bb0984a234359970202bc56d434385f23e2a19fc33f06160c24786433f9dfa0c3c823433b85d63bb42e28f3686730c0c17b8ff90b8a447a18bd05d1f9a076474842ffae820bac5c142af8b261792147d25f0dc65cba13ed18724da2eda13bc3e30bb9087e3748a4883c34d4c57840658d12188c103870680c311a4030838b2cc20784030821f04860924032827720ae09f45bc8c8f051e2b12045d1c310ca5bf40458c02851f4ab443888b710ba21bc47189d913aa006c173848708ea11c46538c4918221d7c49e84471c2e18ec31f87e10fbe1c5c641861b0952507c4b6846309962312145c201276e4ab213ec27700ca018410f824308ea1914b0881ab9316200c26e406584fa09dc0d58061071603bc292821f0492090c0f084750b922de46538ac518224ab443788712386) (q (ReplayFast.packedGroup 6 0x41a219ccbab067253341cc82ed1ffe171489a41d383a60c3c7a3433986720cec7a344b9a99a0e641839027232617148ce4447a32e4394180915686b71cdc0f14215842a01fc653421580ca01fc25c8ca50ebe085431a844708e2312210ac01700fe2b14956887325f201843f88365042a115c22f8c3109820a2c06782f706b603fc0838c990b321414afe87bf22d60eb4b908497173513060c3818f09810856956886f10ca080467882152c962ddc6b487b118611306b828b76897301fc415406580fe209200ac01500c90d7600a835c8953005426040f1802a03c2119c0150465072e00a81ca8947005437b44a1802a213a086c0150219127e00a8bb8834700540d143eb802a0faa241c0151b9511e600a92c288db0054463419f802a067a076c01501d9072600a81c888d700544e84469802a58da231c01529f9116600a8732841700541054451802a502221dc015280110be00a92a6885300548eb4427802a4b8a1e0c01525810c6600a91d0848700548e941e3802a1b4a014c0150051055e3e990d900ff0924030807f28e21d4a03fc96f013e0e3438f815712de027c0f18771071a092403087f126ce4ed40b48beb21421d1463d8bb100fe3a720abc09f03c61dc41218249002e01843f88ac117d62b2c3fe8ac7276a1d4c6ef8157157d078e04f838d0492167c9b381e30492167c9b3809f051f0e3438f42438492090c2cf93672101090e04f87712e6a0a3c4b782430492005c0308e330ea642049b3816916021d7c76d8a6f00fe2caa147c09f071a2baa121c96f2e6e2ddc00b8a710c26027c1c68aed06be092403087f1165a01fcb9a8b311c9619ac2c2874509d2239c46b88e3127214743c585010eb22c0c2cf94150d35039e2178b2e813f09244074017813e02741c6966f0486126c0748016813f027c147973716ee2bac4b7973704864b14b4780610ea6017c27996f702c6039a147c475013e385a132c43f087a29e2073d2c512de0e3404f80610fe22ec45d6874501b647a204fc24300c21fc41538427013e0a3c318934d04ca07ec0f9829d03820ff434683c108520c6400a80610fe21a3418482f108a2039c95a87311cda0ae47994319802a10a403087f1013e0a3c121863104ca07cc9a682a7053a07ec0e083fd084e1a341e0845101ce0cfc17b83190875114635e95d288773a7c85282b3216510a603087f1013e0a3c121863104ca07cc9a682a7053a07ec0e083fd084e1a343a983c1855610a402483c1061e437485682b31d4d0aae185843b1d8e0aac757443b85720ab48834429802a10ec22882b321ba0cdc17c84292165114600a90ad061e0be419f8429214910ee00a8ea7061e0be419f8e9f08530984a8443c1867e0c2c73a82b91eb50cfe7358f1305663c6a147c2a70e82054438f42818bde17f40fd414f867e1e9204fc281084e027c0b496f7029e0184147414f80c234940a7816902b61fc46d2801b209e11d43df833f07821b6a19fc33f06160c3c78f43c182d2056c1e085490cea53aa213c4930501108631893bf03e607ec98d81c1128d0f060ad86328503090c140849a863f0184a0e4281854e0184140805f04861fc40a2847108ea10fc18f8a6104ce0f042078c48880743ac879830521910f5630385f725150f0e22c8b26866f0c2c1878f1a8667220c48e432d94f6103c210842715410c866988b3900c202bc63742ff98a2314c2be8c62856b0bfc00a82b50dd60c8407480230f520cb439586fb0da50cb60a2805f2c562d1a15ac2b5028a10b41998a30864310ec240843d028a017c216832d06660ad421d83370786375421486eb01d23eb436087b70f8a54e41e782510fce110423f972f03f2590c0e28320879f0f3c4bc83d4878710ec15a8145085a0ccc074805f0786093c21e83cf0d5e25e481f847f08490f3e7e88fd3076a3f2a1e1c48108750cde15a8145085a0ccc0748a310fb61eda17fc14500dd0ad621d8015056a1bec07480230dc61cac36991d129de0bfc2aa8441087a130c3db92bc85ff005415a86fb01d2008c371872b0da61f3417f84308643479429586fb0dc615545ef92f30e3a14d48f742ff802a0ad437d80e900461b8c39586d30f9a05148e891e529de00fc2168333065a0cdc02f87950f521f6c240847f03622ac42aa844125e614ac29a82ff26165cbc0f696452ace250c1908a75015e0d26b02964114750c867808f7d025a0d1a17fcfc923de1c7215ac0e9056a1e44b21843a856b0ad40a2805f168e10f495e42b5802a051421680e90046017c15a8bb90dfa590c5a342b58dc61d3439180e908a246ac0a2842d06660c84196833705ce017c220843b0d0e118c4478469247219dc2e883c308060bfc1da83cf056a44b48bc917d04da02dc1a48cb28807100c86a846b2161100e1dc90bd08d643d21e1c88f00be0f0c859846b21bd0f0e447805f08da0f0c201846b22e111b6447805f2266463c235c349104111a62348da31c6e0f0c70a446988d22a346db4469876a0f3c712446381d210a46f48fac88a3051402f87428877017c0a28b4685ff0ed41e78f56854717ec300920483c3380499d8d52828b124c17f840100c2486c07482a31f5a188c005867503c210a4371874f0e621cb439583e900be11c422084b90ca64bcc50688a7028a55ac70b42ff8546018490d80e91f5a1004371874f0e62) (ReplayFast.packedGroup 6 0x1b1c32183610bc610fc1ec41ef83de03a4303853505fd03160628a1103350c4e71083b71ac907be1ae831301d2190c30e8535181a1edcaa3842d06f2119c5f4847508e207ba1bcc00f06c20b941ec41ef86c2017c0f7435d885a10fc379873f062614d41b080e90c860de423884f285ff5cec17f41ef83de1e7a1adccaf1962198a189c0e90c860c4c21f8b14869334045458e2e868b120440043138a6a03a43038312818b2844062431381d20c4cb8e86b12e763eb219ec6fb06b50c4e07495470bc50bfe005842c81db1c2c2eb80ed09050b9e173971a858f157428741ef88221c920e3c493085906ce1d0884123e623e48da417582ca056454d4173856a03a4011846300522a6c0a980cc81c311fc39740dfa03e56ac0ba40d39ade36041da8d7c812f025c15a836101d2017c030870d0e2e038442b845b19460c4c16282cf0692037c069934d084225744a185b1168e20841348b59279206cc5e883511f020fec7bf40df80c21c5c070845b0692017c3868857012e328c15a8361087a037c1e789430ba617546df40e1887a0382069c7d90fb603a406995ab038e4f9c163871481a71f6c952928901a5038604b80e900c205cc07081f32796577439940e1812e1f6c0b9822501c21c3438980e90046017c03081ef04ea0bfc3d485d3168e064c18c820b05c107be04b87db02e6089407087170e1a1f6438980e900460d8402f8061168e0c64343847f27923f242ee81ef0692123c2b0894285ff09d4aee81b502fe11220b9c0e10e1a1f6c38982b501d2008c02f806102e606c43d485d303260c641ae833d2c8e2d1c170c68723964f220b9c05f00c2038438b870d0e26025c15a80e900460d841e7833102e61ea418c8b470d0e4f2421d844105fe4d7c24185cf1b6616a440941b3a0b60fec82e417386c206cc357838881c31c4c074946281bf0d8407481b1079d025e030805f0e86025a058c0df0e1a0a9204bc06100be2d1c05880e900c2017c127870d04a2116c04b809d0c620ad401186870fce1f1c9e484410e2e1dbc0c980070f523f249eb833102e61664070417382e6151c2b340b181d2018402f824f0e1a094422d8097013a18c415a802306c21adc36387230fd60b84a3187bb0e5e1a1c08687c708821d9c38b8fc90852120c17f839500ea0cc42e985cf0b524f7c01480b1104236cc3a282db068a48848b2900b22be47047a44745a2823ce428d913e868b0ad41b082db068a48848898ff71e564704887473d94aa28d42538a36825b04cc0968e6e8dfb04c437e40ad9dce04ec056473386c2017c12883ce8693017c0d983488d0b0f3c1b04677a10e0a92070c7c70d0e017c33b87e708824dbcb214039807201844a285c5119620ec07080af039d069e342958680ab069c02a472f80be1c860308b468baf1ea42eb42ff80be06cc17f42b5856a0d8238fc0af07091c6e881878322011c5621e840a8e130a34b70470780be2ce21b0c3610e0e03a46124707815e03a458546fd94223b9c0948f488def1ba42ff85e91735072637792628223072408880288ddb10945338b0708222c3236fc6ef075901964c78065168d1b6e36c91cc80cb01fc10e80650a7620aa2d9cb4322d20bec7a744d9856643fa13bc6230f6216cc1f983f70e2e09da173c2e709b1130e17384c289730b9c25c433385ce0cca1d6c2e707590fa617383e887fb0b9c1fe46d38eb61fc2068c0d10fe1025e04b87f086bb0d743f8427d85ce09f2312c2e70c4903c607887f08bc317843f845b385ce16ca030c0610fe113e627c87f08da30b9c6f746cf85ce497a366c2e71db113ae17384ea8d930b9ca6d408585ce0212361c2e71a45124617384908d770b9c4f046b185ce486a355c2e72c2d1a8e173938e83bf0b9c0ef433d867a1fc224fc49f0fe11a7e1738d988d231a7c3f840fb85ce03ea346c2e71a0519e617394c28cd70b9ca59453d85ce14f2321c2e71501190617394348c7b0b9c53f463b85ce2af231ad1c90fe118ce173935c8c5f0b9c474461d85ce5c3230bc2e7212d119e17384668c2b0b9c92c461185ce36c2303c2e726a50f7e17383de8bff0b9cb5945f785ce531a2f8c2e72d8517a6173940a8bcf0b9c82745e385ce49822eed0370fe11746173946c88c7118c3f845c985ce220a2ddc2e7132516de17393ea8b5f0b9ca56453585ce48fa293c2e7257d1496173922e8a3b0b9c937450785ce1c22280c2e717c113ce173923089db1d243f84335866a1fc2194c3290fe109d613a87f085130b9c1444325864a1fc2198c3310fe10c6e18d87f0864f0c9c3f8431186221fc218ac3150fe10b8617087f086270c4c3f8428385ce0a0a142c2e705090e46173839087270b9c1c942e585ce0b92268c74b0fe110b6173842c81cb03943f840eb81d61fc2115c7730c52017c341859b2af629cca1191bd099e191c115967f22d61344a77871724e60e5c5cd44e99ba631c43f840ef81de1fc226ec2e3005113669c78419156219d48d744cd87c60f8419c44cb89022d1a174c00509960bac1748da6899737f41788d9c8987056c76c44c18e021c6a1ccc4c107320c0c1758e6c8983130c18182f70981130e5e382eb1e66076477644c1a23607647fc4399873239ba25cc71f0ee649a21ccc2f71d61074e25c81d306060c147b48f730b8a3bda19dc96715be0bdc8308fcd0b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x31ac00081e101ae011c0b48a3e84eb343c720820f1ac909ae2dc8b37007203a406684db04aa04440728003165e083627d80468223394c68b84bd0db2146c000834d03c20c4400240cd819a06246ae825502220c3c68b41898b722cda066c5b9007e04445bb80cc8223357412a830f01cb339c2e28d08819b16e428c4039abba00e201fcd6b1a2e083c7244039807e018401c403f84d608340728003007e09d201cc26b019a0394088805f056a062400280390dd2518a088c6e928c609ac06694f10b720b5c0eb80a50ba23082066c0cd04ea018408842758dd209ac10680e5000616f42dc862f01261c5c00287b929c2074c66141118dd2518c13585fd238e033416b81111616075e0eb8d6b079238da0ebc3cb07ae3562088c0e5041a09ac06681d70bde17e427f85fd238e09d426d85b90bf602bc14381110fba3e8a143c367050d0b5e2dc8d5d185e2b0a143c65b0cb216f42df845508fa0eba13ac24f0b4e092a129d5b71641075e2dc8d531bfa33ec0f08e1107ae083c58441119ad6338c7298d171cc239241078f24819b17bc2fc86e909fe09ac10680e50006017c01f8061056a06240668287001a0d8402f84db0bf617f48e38253024e10f4088832d05ae102a088c5b91ab234047178df91c561abc05780e2819b018412e865b0cae16fc2fc85fd04ea0b048e3824f04a604440aa80cc807f17ec2fe862f0c7a1c5c8e3800b007e0d2438a82de807f002c02f825d0cb217ec01f81d68473339c68b83c519fd08362dc85bf2bc603942fc85ef2bba13fc2ff82cb064a0c441948005024201840b583968243136c05bcceb1b16361c6c18d49016e083c090403999d6362c6c3851b007103962308d3728a6012c001825d0bf217bcaee84ff2cce1ba416087170bd20cc4106814b01ca0bd2106d4a50b7216f43dc820d0f0a16e47308d3d0472336a106c5b91aa637f40f08e1107ae30b2001c00309ce083421ac6e90bd108362738003086a168432b86470a9616bc2ff8717041a05147dc44e7800610d42d085a30cae191c27385430a9603a412e86590b7217ec2fe8d77007e08341658af70eae006c5bb87fb000a0bdc0e48ce72ac620ac92d818f21f90836049820c8a8703a400184350b4614e436b82cb0a850e3e720838f1bf9150e08482a889cf03a4001843509ce150c29c8d370551150e273800507c2000c29a80e90cae191c2a580930dde0f7a273c003086a168c32b86470212152c14781418e1e09c208fc0050127024c68282eb19f5024e17b82ed1bf900e62dc8ceb1b0e364c6a480b70071000e32b86470006152c12e85bd093e018421a85a10e163ee2001c51109b609742df85fd01e2047c04991c700c20c6c0028331064e0cd42dc85bf0bf217ec2fe85ef279e09fc16d800323b238e466a81411c55000e36c800285b738247178cdb1c82050615d814080071c9c36d892f1262488446e84ab00060b6a08fc31b000a0cd403084350b42168c28884db0b7216fc12995d9023e362c6c38d4919721b6401784ab11c224cc36d44358cae17e432385ef0a86151421a84fe85e70bcc16e44cd81d213341fa42f399f60bf467742f185e20bca1f3c3f500c2139c029804f06722dda178c3e705ee0bc479145ebab4231222eec44f089a48122ebcfc11f260bc47d245d58baa164c2c88c828bab291c2c68a5686d70dac8ff8a0a8ba3361c6a485c51b25063620d818c8b9f4224841830f1e0915fe844905505663a6a17ac5fd0bf216fc17a4547a302462418590da86873e44697830b0685096612c854705f20c2c85b4547a2820bc4877434386863e421ced58300c10a3e377804f050908f6147823d00c2017c1a98337866e37c2147c06108ce5c6a11ec061047a0a3c04f971a851f08f4030805f004a3a0c1fa868d0ba21cc437181e2847b1f4c11e824928e60a3a11ec0612e3a018402f971b047a0e7412380f8873b0184b8d87d308ea0694840839d01aa0904786439d8fa61ff40a1852d034a420460a8c9301aa325a11ec0610a8e091c12087d31c46377c1ce841f031a11fc0d287fd0f06035411e4567ae3603e22b0c5e708a5151e030971b00be03e2287d71b1a0a30bc4f14337866e3d6c18490dc8953293c7b144a18e6210e2248c041009207ca10dca9f145a2d7c10d8c34891f513c9b88b8885c31f9417041a18c460682082c127020912363e8867c820715fc081439f873e01821e1c45f0785062e22b818a846f08dc254433d8922018212fc6d700c101a612f8068811b098419e401d811a0072233c47500fd10e6172806084c7098c3ca81e2823f0b3408f43eb8c020faa1efc5eb07bd104607484a087b302bc2438b2f14de2ccc1d08b01020e1234b0343b58c962f0a16cc67100be2e1477d9557243e461c06842a9800a0aa417582f91c110aa66fe82ef1c8105062448ba681570b640a080ab05522ad21d0c50916550dae0938dff23fe2d3217ac0710051060e02f850d019206c40c194928337066c6ce8daf060a369a0cdc19b05fa0c2c704419b9c820c046fe412da9ca001472082f51b4d03160d88b071452308460f8c1d1bb20dac2c3902c815b02b40cd80c502590e2634989650d3104b60968e7c86f309d4709436d86da10e21aec35d22c902b637e80ac86bb0c2c8624069817a01a401442ff841611520f7c53501d20d740f792f52c3a) (q (ReplayFast.packedGroup 6 0x2a145558415156d00be32386570da601840724009807258541f085fd000616e4a7591c709e216f437a84db04ba140415387170582114438782cb0e4602dc017805b04e2002202dc5b9000a0aa42628092805f16e46a98e111b7a331ca01825700b600bc0438ac7155625d456188270f3a1e6c3598291152902de6fc8e270b720c1405b84c51c5d01a661f841f156d00e601c806906ce00142dc8003278209742de84ed08a20574907406980060a4c32c80390cb6065a01cc03906be000c2dc93c1022201a405083051a0a14cc3c38e3c8223000c280803906be038e2dc80e2816f389c1818d008143000c1af85b927821bd42de82a900d2343c2998009811a002201cc003007202dc30380a1000600e405b85010b723824071c4c50126050400240b78cb6196401a80b71c1100d604180348073000c01c8607014200f6001873f0b724f0437a85bd055201a467d85331c0a02343bc8e0c80731cfc32c80030cb6065c1494035864e0a4a001c65b0cb2000c01c80e9006a0f8401e8061029604440718e010312146c67d8197863611520c4cc5f015e2cba071c4db000600e4074803507c200f413f814b0222062403080e306360b0a071c4db032e02bc2448e391a0a146cb4680e2832f1cfc62f8ba70576065c684820d19a9065e28a851b1a1a13ec657418980c237e47158169000a0c6c680851b18be2ec4057837d01c5044601e8111000a0d9c01c80350bf617f41f08189081609fc2198e5d0982052c01e8111000a0d9c7048039006a38bc0748e4109120f840c485fb0bfa102c13f80610e162a1c1d18d3d19b60d3c15d8b808223196432d8039006a0f840884189807200d41f080e90cb6196422a814b007200f413f8061006a0f8407483671c8238247178e210912350c21b8dce82bb196432d811181d204420a5c039007a00d41f080e90cb61964090c31108a900f601c803507c20fb401e80a18dd20f7a047c0691a0a343c1828cfa80d301a416a8dfc80d30c0c1878e08807b00e4074803d006a013c12e85bd0b7216fc2fc85fd0bde35dc37484ff050a1c5c160845100d206bcb72808f048e1d02047c093000a3ee42cd8bd505c60bd2034c5b90b7e169c7dc8017035d00f601a804f007203a4001825d007a34dc15495370182023c0a5815d05ea0b0436b403d806a00e41f080e90006196c32c94e108a900d601c80e90cb6196401e83e30242065c03480a1007203a4001803519f6024c187800529c2382201ac19700d200f401a85ef0bf213fc37980030596078457b816b19d60c3c0c48d8a83c317bc2fc803509fe0b2c0cb806900060e4c1a9816b1b160c3c675419780d200e42fe8035238e17bc2fc84ff014203a40018dfd0a1e05ac6c140698072028407484db00d238e46fe832706220ca468280051c821c9c1954069807200f41f180e90cb61964034812182421152034c5fd006a471c050800300d20c441b38df91aa638047048cfb2806146c1078a68806b00e401e83e301d2196c32c80351aee02de1b38454806b028401e86f3007203a401a86111bfa3824154830f024233ea01ac0a1007200f41f186f301d20ec400184db00c209fc05b81e1000a0c440908df91aa638046fa8e0919f6083c01a851b097a2b9458e88df0856214c0cb41e1807203a401e83e302d3196c32c811185a6115205bc0611bfa0c9c5f98005016e05941cb40a18cb2196c01c803d07c603a422a80a10072000401e86f30242044486b8d0e822316f4046877b1a25028601c800106be000c32d86590cae17f432391c700d20484680828719ce0d6c15d848903b25384687830500c209fc53e40698cb2196c01c803d07c603a422a403f8f0a0b6a01ec0a100d200fc09080051c2200e40748e4905d609fc0308d6b0bfa00f467191c71c6e0aec0ec848914f900f605080691ca600fc09080051c2200e40748e4905d60cd473086d91ad600f426d825d2ad2351450d889511ba12ac28a84fb1cb5028669b803e80d300fc090803901d2000c26d806903c2354c70087b5007a232c417811105525c6c6cb8127011e0a9c050814b198e545c695411180c2354c1d885b918d6202c3d34069807e0484002803901d209740348e3905d6018413f811102d20396a89825307022e9a034c03f007203a40348d5d01ca023c0b08d82811f09742df85f90bde13fc6bb808e81cb16e452a8121007203a400180e505520ddc1b1835317f9039601c85b900c209fc0724069807e0484002804b007209741758061066a09fc08882550b8a05a403495691a36286c44d89350db6145427d8d6080d316fc65b8253025e346c0348d4f0562544c5d34253942e0dfc51f41698b7e17e42f7808f09fe05842e8412180064baa088c03904fe0442047c08f08c5044603085b90a32094a072c38107062e8201fc03f0b722ddc28c8b36807f1ba401c800309b6044407284db000600e42f785f9007e1ba427f816903c203a46ae8189019a0954188800502421c9c0b5832b1abe335410789fd025201ac69c411182d207840748d5d1a2e0624066811104a9062667a832905ee00120b4c35f04d500fe01c81691caa00fc0c481e104d709ac0008d16807f00e40b48e5500060d4c07485b9007e09ac28c428781d21c0a135c1e1000203920b4c03901d2000c2dc80cd00c209ac057803f18d6317c07285b9015e) (ReplayFast.packedGroup 6 0x192c9e4876924d61d9c217864726ce35b468f80830f8e017c256962f076a022474180c10592051c7e491bd120102269358013010e18a42cf86930c964f243b48767085e12b4b1787c7287206c433286471ada020c3cc805f0d0e4bacaee81710ad2182c0dc80890dda2c2c5cf8a6f272a2c841b78afe8113021ca1c80af16da02bc9fd87050b9631aa043c6291ada347c041926b00261f1c02f80872cee1934b21855503a21bec04683e525ea090a043c7e7010e02bc5b680af0c5235b49358799011232345d78aac8113080405787c701124ab443985cb11fe2ff4aba8c6081132a4c6ab8aae810f29bc3148d6d010e1a4c3258ad90f8e06ec59786951602039c0db40878b4e18a46b6926b0f323cec1ec8ad516e22b440448b74810718a46b68d1f24d618a402f808326aa4d9c349815302be1924325864d2792021ca47855503a2023448e92f508a9021e04186290d26192c9e4936702be0924b7b926b0026017c25686fb2496215c22d891d08fe0cdc39b842f084a0c72041c05f02c605ac2d3859f23be192c9e4855503a21bec0468857123901de39b872b07c9016e58580a517ea307c514856516b50096116824a804326f474587771d19004e02f825d04c200843b98d1f123a0f94009815f28e50086130825d0c52017c010802507ca011e1cd8d1e804318a402f80470441004e130825d0026008468f81da808f008c365826104ba008436286bd0f8e018498b83e91202104448e838d0d4500fe01e87ed09f900f63f6803f007a069201fc03913d900f623983db007a18a44fe8a2d141600fc9aa96bf0f6215d45198e1b155212941c384b110e24cb452388d714a2186c271403f93fa18a452a85b50c2600fc996877314a2291c264896d287e28ca01fc9fd14aa063c33680612e460a2a01ec7ed0b2a0184023803d076200e402f8a0b048200fa023c03d07b64ed41208a0a807b00f402393b507b5011e01e803900c21fb42ca83b100be00fe9168a5503625c6c4fe97231cb100f610e803900c2093402f8629007a27f4996845f1c3e0d4cb8d803e807b087401c824d00be01844fe8a5108be00f4523877306a65c6cb91803f9c3a293201ec75d13fa08040dd857d28d2289201cc03923ce0f6a01cc03900c2295c123944306a65c6cb91959b149900e604a89fc800b092400d40038b72000c5bb8004806b056c57b40059a6e16e40009217000600142f786470072195c2a58c8d006a00f42d5816b0d2d00f601c85b90002485c00180050596195c323854b191a00d42cf8396807316e400092170006001432b86470a96323401a864f0bf217ec2fe85ef0b6216a403b803d0ae500d60238d091a1e145468640058652000436788568007001400180e90bfe0ca2017c4971e110016001803500961d5c0178003065216e400092170cb61964002845500720f8c2ff40399aba0bdc684805b19cd00d600183290dde0b2c142402f80060ca4165828e800716e42df8003005e000c2dc8001242e195c3238083007e0f8c6ae80350a96033403080391a12357c715820f242100e61d095c5094e1dd201ac0830b72000490b8003007e0f8c6ae803904ba012c19382f9000a153406080870c2200d2043c0c10a9a0c9c025825d0d6e149426182f4807f020c01c85b90002485c0438327007e17a46ae86b705f239e400240878b72000490b8083010e4bd40014087819a357403081d701b1020e21e800280b7171468b4039800616e4000921700724bd412a403f8c860c9a01cc5b90b7e00be02783e10369000e0178e2f1c42000c1b0832506260ee429a8e60800700bc7108e2f0b72000490b8e4d0cae191c69b854b0bf617f47208169000a15342058dcf07f6000c13a8b11161d000e2a68dcf007e38bc1fd831104b616e400092171c9a127429a80030dba1e34a1888b3115e222c49680390e46149469e403f8b7a1be472e86e9011900e66e7805d05320a9c1fe402f9a6e196c32c802f057a1534002845506c20c94319942505f608e2017c5b90b7e00bc027803901d206d201cc65b0cb200e4090403d8596433201cc5fb0bfa102c32b86470b72000490b8d370a9600e401e803f07f6016c1878e390a36310a02dc5b90002485c6848c43094e3102017cd370cb6196402d8417005e1bcc5f9845480b7195c32385b90002485c69b854b0cb6196402d8311064a115202dc05b01d217fa02dd69d0bf617f4205865b0cb2195c3238039007a00fc1fd805b185e0c3c67381d906b5016e2dc8001242e29945528aa301b6342201fcd01061e389a01ece19061e33fa01ccdc7061e33ca01ac61505e900be32d85b90002485c32c80cd0241000e68b830f1cc10006001800101d2181c19882b505250026ae196d3147d00062dc800327821bd412e85bd0bfa0004a7584f1006a018400487bb0f660fb413f870b24b6127c01f802e806b000c37a85bd0a0200d4165805b011a0e3c01c803d1c1100e618280a0801316e49e086570c8e020c1938548800300040048038806b000c04180e30a0100be6fc94030e51002600184f10b724f042f783a70c0e483c0308717251e3ee2000c0390b72000c2fe961507c253ac8e3800900c209fc0008035010d00062dc8003278209fc03085fd29d6471c12e85bd000200bc262849f1a021c2c055402f800616e49e0827f09e200ba043cdf92806))) (q (ReplayFast.packedGroup 6 0x2a2051c0af0155020e05780a70ee6317c0fa862904765ab427d93bc80e302bc61280a518ae1dcc62f80d70b1606543368127014e18a463a80830476070c731822b014603fc34a8ba719f201c44818849027a01cc9de4083816a19240578c750ee6317c06b858b024e029c2ac82010106084c34a88690e2e46e44238ba701fe01c409f40b5815e31d43b98c5f0b164b9cabd855901061a52052c195015e02d462f867325ce15640528c74816b164406b866f1796513c253851e8143035c309817c80f7035c6ca8785091d014633880a70c5202849599355245a017c028935b1ada05ac0b0921f09d1014605386290ce2028495b92b300a24d5403d932d26b101ee057922d014e028405a85590476176c51f86710c524acc95b818726aa12942ba86290d2a01ec27883a080f702bc30d807b099213943ee88ed0f96207461f81bd259902d6916821d049603f424240a18ce202bc05092e72cee28fc11180ab8cfa02940f58c5e814b08040538629015e1dcc9968c570d2a15dc60040a1844602bc05387b10bb6008c9aa8671245a18a434180a10d2a55ec2cf932d18ae28fc1258c5f1902325403d820701ae370473a87771cee1bec21440a1814e02bc2ed922d0c521d740508c57014a35b411f8c5f0cfa32fc60040a5815e176c30d8a3f00f6081466f40a1815e4d542ba86710ee64d6c5358c5f147e035c281820519f223ec48188e31092148c3c2813e813f1c5c5d34093a3c62f8a041c0d70eba233c3c2958880e30dfc1c08a3e80cf097413083e480b714e4b8e40478c1217d436686a303f100ee223835d060a0bf487740258cde035c6238a8f030e23bc64f40139dc63b941758ee0800311d400040098aaa1eea003c7a90875000631487c70002020c1cb82cb0026002400393c90ece49ac3b4842f265a017c34384ad0876098ca3187170886491c0239367004a182c263805b0076061c0d8823b00ce02bc31c8655165e02bc2c3945b166d019e033807d13e5019e01d818700fa2c6c58e8b210b16516a02dc0a5018a08ec02d40478f8e18a4009808300020e5c00393c9001212b421d8443265a1c5c923926b0ece1da4217834128c6098c16582cf00be069c2b1802501b2017c01d81b11562398c9a691a7008e101c03e89f313e227dc2068e34808f254c1d983c71d423c648678f8d0252122c39e4025845a00940f3805b007703cc80940098012020c00083970c52004c00393c903a215543ac835f00be120423f87170e1a0b2c04680b5123a033c01d8575251e290a01dc9fd020a04fc42088f900762b445668d4b15a900ee09f884123e65624b3c8b1280131f1c0418001072e18a40098007279207442aa80091e12017c34380af0902092c38b870d072a0b2c04680b5123a00ec0e280f100f900ee02f86290026020c0008397000e4f24240824b0e1a02d43e382cb0aaa0744046891d019e589c38b8a0308fe01ac3ac82cf06be49ac92d95ab0092090c1da82ff03fe1a4c0388575098e00ec09f957d10824e245b3403b93de28e451a89c914150026314869b0e2e27aa003c7e30fca064a000c08324d6004c02f803b0002192c32686730ce24f2400387ab0f5e10ec00492f520f61152004ce8307ca030422591a707dd001e31487c7000e5774000803b0c964f2437d864708ea020c02f868700122e6c8ed804700ce02bc51f8087815a1a3c421407d815e19f46008c5f0aca28fa033c03b0002192c9e486290df6017c0048b9b23b61a1c3e380830c8e011c003847509022c9c033868f2bba02b44fe40678cfa2c041b689fc808f15a40638850801300043388083000e49ac97a864b00be19340848454800f00ec000864b279219c437d8673010649ac02f8e8307ca030437894831a42476c23f958b054a1b94168924a800300ec314805f0d2600040038e8307ca0304b158009058e1cd2004c03b00be001c1f28e83000218a434985290e69001e93586f30002477c3148693007611d404180130f8e017c3438007008e1c3438b810d078201f45cd804b235e021c2d585290cc607fc1148067089a002405783a10d2a19f467e89fc8013280c0048fa91f563e9c1d98c24810f4cb407a407da0f6157439a4047800e49ac37980130c521a4c01d87c700be11942fb86910d820434480907b0ff246f2003d26b00261bcc3d5805f0c52020c23a803b23be1a4c00083ed000e245c0f140078d7e1f94170810d045239a40468b9b0096092c23581f8800300ec935801300be16f414b86e5000e0234a318077055209fc00090cc80770d0401d8629008d00ee02f808700fa00ec0498629013e1a4c041868701420a6c2d540a18d0e1dcc065407d812618a404f91df010e1f1c3718475010649ac009805f0d0e02843f187e5078211a40c9870128a211948fb81b9045a0a5478a824b266a02ac5d38a3f070202dc0668acf163e2c6c03e81b2819b142403e8e85041e39ba05bcebb09b24532055c0af2a26195457580af0156105458c40ab9d7201f41d040a18f9e02d49e4409f8c962f5c9e44093a4d6004c14b86fb0749022617982dd06060c246ce40878dc60fa2041c0830112027c04340898c5235b468f808324d6017c343867126aa1ec49ad96770112167c3f3846f05b22e6c9e480d10e6e0fe2043c481010d022631491df02c21a4a043c47f0026021c314859f0d26) (q (ReplayFast.packedGroup 6 0x3a4011808b087e1104b218687001606142148e810c9205ca021c08b01d2008c02f91c503e610840bf83d5077a10a40da40398016005c10140198072026a005c019008611d4318801500c2020c9df81fb0c064d3414088550d5a1f540f980e9011617dc0a2800b0046017c2108091092216dc74a82e701861e4c18c80d902261c2c603409180c20d8402f882b1c2e165406a8267067d010e00c808b002a18c402f88bf23ee080c240847f072e41c412889cf2245006600c806101d2022c00a881700be010c02f84cb0e65010e5a3804303d2022c00a80e90d0e1b94a318ef2803310b400a800b028a020c074808b102e017c342809101520064b508b93128e174cb0140a9801600540a28091008613dc0544091802a03a4020863b010a1b3405480c3279e13ecb74408b802a0d84074805f0116018400b8ce10c5e0244058859506e6124c44740b181164c6c3e292ff00c203f407491ab01064a92048c01519c2017c70b408b8c62017c98b8b46802b18c400a808b262e4c6c9ed805f0121022e02f808b002a02c424c96d68163018400a81ef013b01841b082b504c9005600a8493013a017c045c42d0115027600a863100be4c5c97f82cf089212645a34015802a1f1407487cb23561f1c05887d9013a0d8402f82cd111e16541b88652816300543e3805f277e02460418720802b18c402f87dd002a020c0584015802a1c4c31887dd01d208949a693bd012e1aac5ef4015802a0ad407495dd087e085a00ac0e900460ad431887dd009200540f6809103d2577410580db018202f411a8b7f012d036e00a86310fba027402f86a301630184045c4cb012d005638980e900461c3431887dd002a078c3d493cf038211240418331012e0b4423e80b0802b012438980e900461c3418c86310fba518c36389c70ba611ac22480830662025c1688689011600548d791a681b31b9422c40d78ac20182068c0d11376101418789ac81a326fc4c040c5860a0be47fc40b7818a02da066c2eb1d6d032e80082eb201902deb0080b722d10316b00830505d6450a05bc2f9224d004e0098f9f05ee3eaa05ad73b122a1ec48f1406588f60192055c061013e13345bb409f8cea177a03dd55908060c2c180915c80e707bc1b0807b088a01ca045c0e9004608da014c06100dd00765e684cf0b3a008c11781ad003a00a203dc3d300f60c1c04f8bdc80e707bc1b08b1500e6022a03dc07b1385029e0758378814b39a437d80770ed5028e637859318de049c593853b0cfa094410081bf1316345455b8b8f18d5028629d898b0cf900966128b2700021bfc012935518d61edc7d1819501461a540508a3f0b0640cc5588b93090219f408e8e2c81432c9c61280010dfe00949aa8c6b0142317c9628481156e144c33e40a1964e309400086ff004a4d5463580a30d2a06547d187b70af23ed481983a102a206c2012c0010dfe028c6128695004a31ac00086ff164e4c0c48281950aea120433e80a126ca28fa050c5a50b4e317c7da8c56804b000437f9355184a2c9c0508695004a2adc24086a50cf9009659384810cfa171c51f802518be168462b81032c59028e05087d3014d02866128b2700021bfc0508c6b026e2adc3158481265a50e403e40a1984a2c9c00086ff090219f43528ab70aa64d542cb807c804b15ec012409f813e0f441db914a813f40441dc9004811716cc1e88b171ff1020e24a842c80f701ec7ab83b71eb901ee1e883c51ea101ce0f7836100e6020c58b82ef00f63dca041c1ef00e60d845a18eed00f70f4458a407386c20bb4183807280f305142164073a28601cc29e900080e70f44898407180a22d1a036d25b1aee0fda028c051015e01c451f80a70c5235b403c807b02a2176cb3e8559037631ac0c7947326b6191c2d38c5f0d061dc44ca8083014201cc05180cf01b605c422d806d094a4f046018973120a47cc9ba808b1066583415c8fec811718a42d380a3019e036c0b8845b1ada4d5c3888d43013d01b641b806d0115028e1008613031e5bf44a58867094a242441b8ec50c0a4cca050c1bb0402184c0c780af03ba216434a8c0123e62cfa04fc1bb031e02bc0b88391011612949e0945512e63ddc7f6829f1d19022e0dd80af01165834050809f12e644441598ed281432ed479682b31ced027e28d85172346445476b8329055a43c2045cfc51f86145c774408383760804340861309b616d407f814d10024dd4483886f10e221cc26384d30116213447f81250c7e1fbc2ad86a680f751cc02f9423237a051c0a98ae7141e2e6a03cc0af014e18a40388a3f1ada317c0288c6b00be315c30784a700f250e42cf8ed10bb61a4c2ac818f1806192410081bb120a24344a591f3103a033c06d937508ba03fc039856d02e215bc26a88570c6901e6057805118d6029c3148071147e35b462f82230d2a4a1426488fd11ae11da038c0af00a231ac053862900e2176c0c7807918ae01ec62f932d0d2a19846004079844602bc0288c6b00e2176c0c78127014e1dcc62f858b01061a5403c879901421e147498c0080f31a54281866d015e01e404f845d037a4d5c61f409f81ae162c42d885f11c6211c2918785299501e60578079013d020e0538a730456092a038c223014e02bc0288c6b00e2049c31482210106028c11d92e710625ab473193bd0ce6010c4f5819f0232) (ReplayFast.packedGroup 6 0x24c0b08f63173602cc39b802d104e20f4085854f0edd00b6004809b012605845cd8e830dd202347b181671d9a00b48ac82b10e6e02447df805d00ce049c05c808109b6087c23c918303b2409c29a87e90d55026e004809302c23d8c0b38ecd005a456415880911f7e02cc741834b00ba049c04d80b90102136c0ea90cd04fe029c8c181d9204e02741c288a3033205dc0d6409d88462fd204dc829105a07f4454871f01b9025e0048ef08127002404b4091801202440048093012f3e1c8ac409380122182048c1552121022e004909080ff0594848403d8012018400d847500fe022c01e89ff01225c6c25440918012006c23a807f011600f4004801b144e02443b886a114a502463b98819115a45ac524408b801201841bd8a2122b1016e34981610d2d00ce04a8ca48043002429a803300420fd2019c0090a6a0084b8e85e300b624ac174853f0a821cb41c58679011600cc004853500421bac02d85e30e5a24ac174971d0a8219e429f838b0302022c1f48b47002e02d4aec408b83024b149aa95d881074a8cace4079822a41240398b471f721f1c03c898b26361c1203cc1151f722d1c2c696fb074101ce824853b0ab101c65a387e71f722d1c3e3908d0ff601e439b844b27ba01c40c9839080e3002403c8fb9168e1f1c3fd85c9001e141c74180731f7201e45a387c70ff6112c9ee873700e101e65a38fb9090201e43e3931b0012093c139407980122d1c1c882cb123a12046b1958280e71ba414240719f7242340c9406f801203e2013c2610ad615c426b802680bf002400d40298012560a005d7210013017c0048b47028a002c03080710052002c29e8072801311d4240800901061c1a004d04900de00241b08457015e19a455b964b0cf900a6249800b085a0c92011c7890f06431a005c00b00f200a403080e906c2080c3e384311461002e03c806100be3ee4004807900c203a4011836100be080c34387e70f8e4f2421e844108fe12041278097079e002c0d8878128be35fc2e684430f5a174c21d91ea80f310b403c8009080101e60748079085a022c024841923c647b40d885272c8e05fc20083610122125406940918886188c074802306ea120a045c42d038e027203cc43f038e01e410b400b86c2002c1964083815e084203dc63716f101c603080e90869015603884be808b1384612403fa3320c2c8784039807e2972010c6eb0085004602f847500fe015400893b500420184b8d835307b9008602a8011276a0d4c916802100c2017c35580830ded0046008847500710046030807b08be00440229443047a2cea022c01100f6015491680210362060ca10818a8023018403d845f00aa48b4010847500461aac14482830bd2003c008804516ee020c236867f03220c5c17b8eea80f7018403d85ff00aa48b43db805f00aa022c1a986730d3214c4a21922d0291022e02f805500c203e40458061004217a402a805f0192143402487968117015491687b680f7203c02ac06100aa077c010805f011601ec021849707e901ee02a867100c2077c30f847500fe017c24b807a81170154123847500fe018431d80932e3501ee13e948d1d05015612381b100aa01ec041c08300420184144800f138e10e2041c02100c20a2400785e90c0e2ddc02f85ff00c212840e9407b8042018402a82890bd2017c03d86730bfe0f9c5cd89c7039101ee03083530ded015624b802100c2017c03d808300f60d4c3b98055073618a49f7407b80aa11d403f806100be09f41f2800f138e0b9202ac2470362090423a807f00c2017c02a827d1d0601ec0068041009a5c6c339932f0ee6548c0459377289a086c3fa8408811711d4030807f00be3a0cb8d867307ca066c34186bb01161ce46cf408b80be3a0c18f83e480ab0084030805f06a6015429c808380860fd202ac47506a61dcc339824700fe018402f937700aa0fd436884b90e321c04168405580c2010e398926280731aa461a40218dd21b8c35c86b70d6a11d403f806100be1b9c3728e1b16ee00e412082470362010c067863b2e361dcc99786d10ed601549ab8713075e0eec5858a9f031e022c0418020811700fc51740838cda063c145405596ee11d403f852d02860694840929d176a1f5c0c18c348087017c01c84971d0500e602f847500fe01842b386730d2e17bc030805f0d06035cac14015842a194a004c00900170384238842c8013022c00a80e90012407c0089535088a002c00b842d056a407c0e095ab0c62037c0ba81f88017022c0748009203e0704ad58219011603a4004800b00be094406f400b811603a4004847d203e56ac1ff4009801600e400b808b0dca03a400a847f1a861f9c3e7843f0e3a5cbc004920f284a17b4290834506c2017c410826922460a342078bdb21f1002601c87c701161b9400587e70f9e5cbc00a871d002e10b415a80e9087e1104b2186870012085c0758043028e020c4e386210edd002601c87c701161b9400587e70f9e5cbc00a871d002e10b4074847f1a86590c3188ca30122004402a8009013600740f94055896a015204dc00b02d6024400880390f8e1f9c3e7808b0dca005438e82b501d211fc6a196430c620d84004801d0f42434a048c0390f8e022c372800b0fce1f3cb9780150e3a005c21680e90882590c343804302a6020c3108008810700e43e387e70f9e)))) (q (q (ReplayFast.packedGroup 6 0x1d5c01c801386f60dac009407788ea009c030803f08e601dc05680a5018e1234312807a818f00fc03080c71056080404a86690c4a06a460991fb0cf63212063c7d3197a00fc03080d50402025433481a923f61f4c3a387ff0bca163c64340a5807e02b403b847308e2000c23a8b79101209e413d825d00c230446248ca516724f0c31280a501aa08044378b77030e21943368212814b0fcc1d4870d27be0c6421784dd014902b60f8804880ef00fc024847308ea093400cc061039a189400c402786a6031401f804904f211cc03080810ca643642ca8027057e01dc50780c8804f02042f380ad17aa089c2dd942f004d02b605685ad0b621c2c93940c580c202042f380370d061584024868f048213ac6bb82c1018a021c0648a24818b031c07b40bb8bde1a7a055cb910cd5027e339932d0b2e141430f93d08137295c2c18c988007032c001848121b1000e01f83a70196170c065880d007e000c02f83e100c2026c17b830f041e112c800409b813e02ac3348095007e000c04d80cb07c6018405d8b7b040203141c6909d055e296a062c0610a0225045a9841b158d02ee1f1841f083a0b2c2808b53150902ae01f83a70006026c0658c49194a10741658bbc813f000c04d8061092e02ca04dc44b0101000e01f800306a60184225844d089e031405d852b0155000e1a980cb007e0f8c1f0806103ca000c3ab8497089a113c295809b013e330a065c475007e0f8c1f0806125fe09dc03680cb007e0f8403083a70dd20a14006829d1c2e43f45bb882b012a063c624841b0bd63fca065c061007e0f8c6bb805f07c24bfc03684750596112c1cc90fc807f018402f84751056117c3a84009801200fa064c00901a1004e0048012816f002405b40c58012047a061c00905e102260048088817b00240cd40bb80122e7205cc009025902d600482a8816700242e740b18012151a054c00904b1029e00483b4814b002417f409d80120ba204dc0090675025e00483388077002401d40938012074a048c0090665023e004814e811b00242ab408b801213a2040c009173501fe0048bbe80ef00244e9407580120e7a035c0091d05019e004834280c700241fa405d8012090a02cc0091239015e00483e4807b002422a4005801200f40028fff05de4022024c0090935010602080cd1d7d010617c83051d6100f606280ca806f0024047403180620be4175914e806b00241ce4031a2360c14898402f9f5e0be47cf402187de125c010402d8012175a00dc01b20621e24807401b8efe1df4805400580be006c002803d005a000427e402d800a00f400d8a3f015e13ba00dc00900360024018803d005e4564016919b000a00d4766812f026a3efc7b1856315f6168401b8067043d00de004802f22b200d4766812f1f7e00b48cd80310ff20f9201ac009006200bc016919b000a00d402080370b2e5c6c73485e0806f002401a8031005e00b48cd8e4121221a3c01b85291cd2029439a83e4806f00c40028056806b0024018802f22b200b48cd8f63173604ac34e8fbe806300240179159232e04e47b181331f7e04ec7668e65212100be01e8009138200240178f63025200dc766402f8012001404580371d9a00bc00480312216460c159802d23363ad489c832721ce00d40048e510262464cac29196806f00146aa4031807a0014b13402d8012016401882cb005900d60358fbe8063002402c803100121e3a018c03100120162018c00900ba3efc87380311d9a00d418a913911262254444877d232e00dc72b910a806f002485c8e4e806b00240188ecd007a017416780348063002402e8fbf21ce0014018803d006e2bdc31d971b0a2201d400482a7058a442c727888710f6236cac280632326409c37084af009209bc2e0810e80eb00247df8759000a465cafe81310aa228e405789f8806f002418a913901760d544498895113221f441f803704da464cac291970aa23a6201bc009006d018e00482a7058a56148c1910b23260f34328405d80123efc7b18e8300ba3b3401e800902520014b13910b06ae27ba02ec0091d060014167803d072d00b601e8397000b002400290e700fe3b3401680378572460a016c00900ba00b40488075000a01fc76686e723261b547b190e7006e3efc03b84df0a2e53ccb2f405d801201d4002891d005a390472183ab22160204153845b00ba466c50786fb0666476c5e680630e31017600480911f7e01d47b180b3005a049c02e4081801200b4046800901223efc7218e41005a0eac885800521ce01d47b180b3024e0ab4040919b00bb017403b40818012001403a891d141e48f4031c0010035017602e8357111900160168005057a018a002c009005a01dc004910b005a001422d8080800b002403f802d012201d42ba816f000a0b2c1c8407f801201fc0164081801200f4040802d01223efc1c8835906223b0a040c009005a0204046c07f1d99020600482a700c63c9c885406380121ba47208e4300c501de73f919680eb002441c802c80cf000402a402d801200b48cd80598efe4562016c0091c82390c016910b00ea0024016910b07ca3a0c28380eb01de4d3c455807721ce456403380911f7e049c7208e431ce63b3402c82b7011605848cb80971a16464c37392511b76109c0319531039605e2016c0092122002437d80911f7e45641a5805d024e) (q (ReplayFast.packedGroup 6 0x31bc33e855f15520e8443780ed2386199c0e7400d800636cc00680150b1231ba006c015001a003a00ac0030461004e3d787ab08764f2432e84a28023024422d400f8012000c38280a1022900360018db3000600245a3847f04d23ee43e3964310421204318908d18de19f42c481bf04024c5cab98d150dca001e34a80072c49002e001821d00e500260018b26800b0114001c003002211cc23a8009002e0184329882b21fa0d94005800503561912002c00306a6004400280610642379c647400b8022003c002806108ea002400b90fd0016000c1a98471071a125c2a68d771c2e02cc0c6857e8017000c1a9800500c2020424b800a8007004400780050006003432e865f067a00f2006c47500220014004815708e211cc006882b0c8a200c186855f012a3c3c6434005801e018400280c105ca1adc2f4804b1af24bac0048019002211d43e98065019e1c5c006882b002211d400480170cd202543d881a1030e43f41458644801b004400a8008800b00443a0801308ea003c025825d0022002400b806104be0e3402480b502b205840a3805f0062010432990fd001a027c0ec942b06ca0014160870d005e14d41f0871b00ba0c6420980a706a2082407d82330ee24492009c475001e002403083531b2e514c29c838d0026006400f85350f622ddc0088009002e43f4007801100c21b7c415818f0035007e007945306a61504004853f0dde012c00b8061122a0fcc20981af2892060434f401980221d02009c009001e0d4c29f94530a5e150400883e30bbe1134227815727e20a8c3ee8032801f11d4008800f092e0024008800f00c2004c014806f0a0e058cb484013802211c4004800f071a005c1a981571c2e20ac87e865300ea085420d830c8023119c004400f80c200fc0bd800f002616e400c801106a5006601f80130b72003c030817b00ae112c06085610cea14741f74013801e004c02b831f0d7e112c030805f08e211d401f8009002e01241f7815902c2535401d8bdf0542385c15580228027003c030803f02f60d4c6fb809d002301242ee802107e1003e01f817b0012005c0308063011201ac22584a10ac20d4c007801f0cea06bc1f7400d8ea20234415400980120044006801300ae125c008800d006a004e006801100c2004cb8d806f0022004c00680612e36125c03540138d060044006867300261a0c03084970ac217bc34b401380c202f42b04011801a0d4c00880090d0619cc009835300c21b3c3b99579092e4ed2009c0610112035c031401180220026004874080230d4c00685390a820184008944326ee4d54197863b2bb10026004835300c200643718043075a11d400684730e2e009c29c80852aba57f4329836b002600b2013c47308ea003403080c30ca6004e23a847110561d7c5be8c4d194e157c6434009801a002402b806b0182018400c80850d9a11c45ef400988e6009c009800900be09842ba835f08ea01842ca86531056117c06a87510056030429b8085034612341008d4080570184006849700dd004e23a801900c20034013800900b214a429b805f002620ac22f875102f61c4c015870d063100ae030800d017201648d786631d2a081ca8780368013006400487170ba9002600c82a70fa60184006808f01523ad406080b1090e1b3427a86a300560134876800929da43bc191824480131ddc004402780c25c6c0134037801a018403385950ca604041df4027803200340308717033a16c40474019803202b41c98060803301841c98473001a0064013806b00c21b8c021402788e60064318800d00c25c6c06080470d463a5425d844b063e1f741f789c6803311d4006806100ae018c1a986e30a5e14e4042807f2aba0eb42ca85930ade026a009c2610d920162006c039092e004c013803900c214043748d770dae0a14006800f0872128435f87370e7600dc15080190d06090438e958b023a032422980871449006601380610dd20a140068013001e10e435f82a10e6e128423a86d708e6046c06486528027009c030806d0dde0a14007800d009e0fa436186cf0dbe0724147825f00ee00e412e807b019601742398497292a046c00c93c50a16004a03dc06d009e009c03086ef07d20a14007800d0dbe0d4c12f80390482206408e8497014901b6013825f0072125c040404f80c2009c36b874100c2009c280866b16ee013c03d850101020a3c2f88096809f009c03085010e8219ac01c82470eae125c5bb80610a02013c03086f32a860a14007806c80f7125c01c4077802200fa019c033197901b621c8080809f024c040804f29ae0a1435b84388073018401383930091009e1658049004e018401c80bf0c8100e6013810900ee00e423984710596009c025847500c2017c01880ab007a13cc04f85e907c2001403d92ff1aee01b402081d921f901ee02f81cd0e8e01ec1b181010b6e00ba055c06100ee0b2c01c805f006211d412e809f06321c3486c409f80be09ec3798751079602da03bc02706a615046fb86ef28a600e4239847504ba01841268641017e43641f5870d0c621f741f1805c8073009c0308683002209ec320971b017e19cc01c80bb073500e623a8061004e0b2c024971b002209ec02580ab0ee616dc12081f70ee200e45f5836b06f63ec2013c2cb08ea01840138077002203143b982790092027c1208bd5014b) (ReplayFast.packedGroup 4 0x440a6959e8023189c267809909fe014c02684b3096e2f3432493e5247a53bc008806a802f000c37f401580062ada009c68b0009003e31c800318ad001e001861f0ce248b412581170bb2001a006c00300d1002e0018050800f187c3389355245a016c0b5808a800b000c7dc8003000a002c5a387c72c86185c03887af000d0016001800b00be0f0c002400b800601e4006800b09a2001e001801518de000c5a387c7001e590c3f3882104d20054004908d00e619a41008aa923e6247c00994170106001a009c003001e09a400a800900e6157c1d0862d168e1f1cb218799211a00342ba85930b020d1cb1187690026591433b801702fe0072007c0030e85002e0018b47001e002c23f82688017002c00180150012132c637867d0abe1c5c1d0400b80060d1c00a912318de028c022838100160e5c207825120d9003e00180150f320034077800f002e1ec427c81cf00361664001912300322d1a00dc003001a03bc3cc800f002e13e489180150f62073c5a3908d00260066265882108fe09a40018015001200645bc8c631552041c43992f90e11006600180730c1a06fca558694802f000c00a8009168e003400284cb08fe31bc33e82690abe2aa41d0886f23f6470cb7981ce801f000c006801500121e645a38687211a061c265847f04d2))) (q (ReplayFast.packedGroup 3 0x240178151000602bc00f8029002a00440158cbf0039004600180af001200bc0008025000e0044a394009800602bc23f8027090200a40938001002e00240078103006200ac3398597003500262408029000602bc00e85650ee6007a001c0050012202c001801680234d6c2d387730c4e0042001c001000500be32a802e800f19c49ad80068007000c02a402580060092018c00300f900be0018a3e805b000c091402b80061a52014c0030cf9009e0018c3e8047000c6374021800631aa00fc00318bd00760018c008037000c1c44011802246f200cc59f0ce614141b4928f0be615b407f814726ea1514664886e8023) (q (ReplayFast.packedGroup 2 0x2bc008800f0032007c2c284810052000400b8619001200bc010800d002a50e4015802d0eee05b2006c0af00420754b26847f001900660088481000602bc004802f001e000400b802508fe009c3e08029000602bc96280150376186400380210b6a00649d9876100550046004802f0c4e35b4004802f2cfa) (ReplayFast.packedGroup 1 0x602bc0098023001600142408009005e000c05780250002171c00340018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38227 : (runProg 6 (evenMask 217) (s38227,get4 s38227 0) p38227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3212 := (m.upC 62 0 [63, 60, 58] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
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
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  intro h16 h56 h62 h64 h78 h87 h92 h93 h95 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38227 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3271 64),Z7223,(R u1 Z3 1)⟩,⟨(R u45 Z622 45),Z4768,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1385 u31 31),(R (R (R Z5549 u62 62) u87 87) u126 126),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2236 107),Z6466,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z162,Z3495,(R Z7351 u16 16),Z162⟩,⟨Z930,Z4946,Z930,Z930⟩,⟨(R u95 (R u93 Z1614 93) 95),(R (R Z5805 u62 62) u126 126),(R u95 (R u93 Z1614 93) 95),(R u95 (R u93 Z1614 93) 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6742,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z308,Z3686,Z7506,Z308⟩,⟨Z1108,(R (R (R (R Z5113 u62 62) u78 78) u87 87) u126 126),Z1108,Z1108⟩,⟨Z1890,(R Z6062 u92 92),Z1890,Z1890⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6920 u16 16),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4168 u78 78),(R Z7735 u92 92),(R u65 Z437 65)⟩,⟨(R u56 Z1220 56),(R Z5330 u87 87),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2057 56),(R (R Z6256 u16 16) u92 92),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2850 56),(R (R Z7058 u16 16) u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3328,(R Z7253 u92 92),(R u65 Z29 65)⟩,⟨(R (R Z747 u16 16) u31 31),(R Z4821 u87 87),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1424,Z5611,Z1424,Z1424⟩,⟨(R u107 Z2270 107),Z6518,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z186,Z3543,(R Z7392 u16 16),Z186⟩,⟨(R Z985 u87 87),Z4992,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5860 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2492 49),Z6782,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3760,Z7572,(R Z350 u87 87)⟩,⟨Z1130,(R Z5151 u78 78),Z1130,Z1130⟩,⟨Z1966,Z6110,Z1966,Z1966⟩,⟨(R (R u116 Z2680 116) u120 120),Z6942,(R (R u116 Z2680 116) u120 120),(R (R u116 Z2680 116) u120 120)⟩⟩,⟨⟨Z489,Z4432,Z7819,Z489⟩,⟨(R Z1276 u29 29),Z5376,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2086,Z6306,Z2086,Z2086⟩,⟨(R Z2968 u62 62),Z7098,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3392,(R Z7298 u16 16),(R u65 Z62 65)⟩,⟨Z813,Z4868,Z813,Z813⟩,⟨(R u95 (R u93 Z1495 93) 95),(R (R Z5678 u62 62) u126 126),(R u95 (R u93 Z1495 93) 95),(R u95 (R u93 Z1495 93) 95)⟩,⟨(R u45 Z2310 45),Z6586,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3598,(R Z7424 u92 92),(R u65 Z226 65)⟩,⟨(R u116 Z1019 116),(R (R Z5040 u62 62) u126 126),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1780,Z5976,Z1780,Z1780⟩,⟨(R u113 Z2512 113),Z6833,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3845,Z7619,(R Z378 u16 16)⟩,⟨Z1146,Z5198,Z1146,Z1146⟩,⟨Z1989,Z6158,Z1989,Z1989⟩,⟨(R u56 Z2746 56),Z6971,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4600,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1315,(R (R Z5417 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2155,Z6358,Z2155,Z2155⟩,⟨(R u43 Z3009 43),Z7142,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3439,(R Z7325 u16 16),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4906 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1540 u29 29),Z5768,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u109 Z2327 109),Z6694,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z272,Z3639,(R Z7451 u92 92),Z272⟩,⟨(R u93 Z1077 93),(R Z5078 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,Z6020,Z1852,Z1852⟩,⟨(R u49 Z2532 49),Z6888,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z394,Z4012,Z7669,Z394⟩,⟨Z1202,Z5248,Z1202,Z1202⟩,⟨Z2028,Z6210,Z2028,Z2028⟩,⟨(R u56 Z2797 56),Z7003,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z589,(R (R Z4732 u62 62) u126 126),Z589,Z589⟩,⟨Z1341,Z5481,Z1341,Z1341⟩,⟨(R u43 Z2212 43),(R Z6412 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3119 45),Z7190,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 (R u56 Z3281 56) 64),Z7229,(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4781,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u95 Z1403 95),(R (R (R Z5570 u62 62) u87 87) u126 126),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u107 Z2240 107),Z6478,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z166,Z3501,(R (R Z7358 u16 16) u92 92),Z166⟩,⟨Z934,Z4953,Z934,Z934⟩,⟨Z1636,Z5818,Z1636,Z1636⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6758,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z322,Z3710,Z7533,Z322⟩,⟨Z1112,(R Z5121 u78 78),Z1112,Z1112⟩,⟨(R u109 Z1925 109),Z6074,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2617 113),(R Z6925 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z460,(R (R Z4248 u62 62) u126 126),(R Z7755 u92 92),Z460⟩,⟨Z1239,(R Z5339 u87 87),Z1239,Z1239⟩,⟨(R u56 Z2063 56),(R Z6270 u16 16),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7068,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,Z7262,(R u65 Z34 65)⟩,⟨(R u95 Z753 95),Z4828,(R u95 Z753 95),(R u95 Z753 95)⟩,⟨Z1429,(R (R Z5630 u62 62) u126 126),Z1429,Z1429⟩,⟨(R u107 Z2274 107),(R Z6536 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z190,Z3550,Z7402,Z190⟩,⟨Z990,Z4999,Z990,Z990⟩,⟨Z1743,(R (R Z5872 u62 62) u126 126),Z1743,Z1743⟩,⟨(R u49 Z2496 49),(R Z6796 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z354,Z3769,(R Z7578 u92 92),Z354⟩,⟨Z1134,(R Z5156 u78 78),Z1134,Z1134⟩,⟨Z1973,Z6120,Z1973,Z1973⟩,⟨(R u49 Z2694 49),Z6950,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z501,(R (R Z4508 u62 62) u126 126),Z501,Z501⟩,⟨(R u93 Z1286 93),Z5381,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2096 u120 120),Z6316,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2975,(R Z7108 u92 92),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3399,(R Z7305 u16 16),(R u65 Z66 65)⟩,⟨Z823,Z4876,Z823,Z823⟩,⟨(R u93 Z1501 93),(R (R Z5700 u62 62) u126 126),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2315 109),Z6594,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3603,Z7432,(R u65 Z233 65)⟩,⟨Z1027,Z5055,Z1027,Z1027⟩,⟨(R u43 Z1789 43),Z5984,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),Z6849,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z382,Z3854,Z7639,Z382⟩,⟨Z1152,Z5205,Z1152,Z1152⟩,⟨Z1993,(R Z6170 u16 16),Z1993,Z1993⟩,⟨Z2770,Z6976,Z2770,Z2770⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4642 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1319,(R Z5426 u87 87),Z1319,Z1319⟩,⟨Z2177,Z6368,Z2177,Z2177⟩,⟨(R u107 Z3033 107),Z7167,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3455,(R Z7330 u16 16),(R u65 Z126 65)⟩,⟨Z904,(R Z4913 u78 78),Z904,Z904⟩,⟨(R u93 Z1547 93),Z5774,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 Z2333 45),(R Z6715 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z283,Z3654,Z7458,Z283⟩,⟨Z1096,(R Z5085 u78 78),Z1096,Z1096⟩,⟨(R Z1863 u52 52),Z6036,(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6898,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z398,(R (R Z4044 u62 62) u126 126),Z7683,Z398⟩,⟨Z1207,Z5272,Z1207,Z1207⟩,⟨Z2041,Z6222,Z2041,Z2041⟩,⟨Z2830,Z7018,Z2830,Z2830⟩⟩,⟨⟨Z593,Z4741,Z593,Z593⟩,⟨Z1351,(R (R Z5492 u62 62) u126 126),Z1351,Z1351⟩,⟨(R u43 Z2223 43),Z6426,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7196,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,Z7236,(R u65 Z21 65)⟩,⟨(R Z692 u16 16),Z4790,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1416,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1416,Z1416⟩,⟨(R u43 Z2245 43),Z6486,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z175,Z3517,(R Z7366 u16 16),Z175⟩,⟨Z954,(R (R Z4964 u62 62) u126 126),Z954,Z954⟩,⟨(R (R Z1646 u16 16) u31 31),(R (R Z5835 u62 62) u126 126),(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨Z2479,(R Z6766 u16 16),Z2479,Z2479⟩⟩,⟨⟨Z331,Z3718,Z7549,Z331⟩,⟨Z1122,(R Z5130 u78 78),Z1122,Z1122⟩,⟨Z1943,Z6088,Z1943,Z1943⟩,⟨(R u116 Z2668 116),(R Z6930 u16 16),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z475,(R (R Z4306 u62 62) u126 126),Z7776,Z475⟩,⟨(R (R Z1249 u87 87) u120 120),Z5353,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u56 Z2068 56),(R Z6284 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u113 Z2921 113),Z7078,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,Z7280,(R u1 Z38 1)⟩,⟨(R u95 Z764 95),Z4840,(R u95 Z764 95),(R u95 Z764 95)⟩,⟨Z1433,(R (R Z5645 u62 62) u126 126),Z1433,Z1433⟩,⟨(R u107 Z2278 107),(R Z6556 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z194,Z3560,Z7412,Z194⟩,⟨Z995,Z5015,Z995,Z995⟩,⟨Z1768,Z5956,Z1768,Z1768⟩,⟨(R u49 Z2502 49),Z6806,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z360,Z3813,(R Z7593 u92 92),Z360⟩,⟨Z1138,(R Z5171 u78 78),Z1138,Z1138⟩,⟨Z1981,(R Z6130 u92 92),Z1981,Z1981⟩,⟨(R u113 Z2714 113),Z6960,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4568,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1307,(R (R Z5395 u62 62) u126 126),Z1307,Z1307⟩,⟨(R Z2101 u120 120),Z6336,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2988,Z7115,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3415,(R (R Z7310 u16 16) u92 92),(R u65 Z70 65)⟩,⟨(R Z827 u78 78),(R (R Z4887 u62 62) u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u95 (R u93 Z1506 93) 95),Z5754,(R u95 (R u93 Z1506 93) 95),(R u95 (R u93 Z1506 93) 95)⟩,⟨(R u109 Z2319 109),Z6642,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z249,Z3616,Z7438,Z249⟩,⟨(R Z1036 u92 92),(R Z5064 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1818 107),Z5994,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2520 113),Z6863,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z386,Z3875,(R Z7649 u92 92),Z386⟩,⟨Z1160,Z5219,Z1160,Z1160⟩,⟨Z2006,Z6182,Z2006,Z2006⟩,⟨(R Z2783 u120 120),(R Z6982 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4686 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1323,(R (R Z5441 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2199,Z6388,Z2199,Z2199⟩,⟨(R u107 Z3044 107),(R Z7177 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z139,Z3463,(R Z7336 u16 16),Z139⟩,⟨Z908,(R Z4920 u78 78),Z908,Z908⟩,⟨(R u95 (R u93 Z1599 93) 95),Z5782,(R u95 (R u93 Z1599 93) 95),(R u95 (R u93 Z1599 93) 95)⟩,⟨(R u109 Z2356 109),Z6722,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z292,Z3672,Z7476,Z292⟩,⟨Z1100,(R Z5094 u78 78),Z1100,Z1100⟩,⟨(R u116 Z1875 116),Z6044,(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨(R u113 Z2556 113),Z6906,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z402,Z4100,(R Z7694 u92 92),Z402⟩,⟨(R u56 Z1211 56),(R (R Z5290 u62 62) u126 126),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2047,(R Z6238 u16 16),Z2047,Z2047⟩,⟨(R (R Z2837 u87 87) u120 120),Z7031,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z609,(R Z4756 u78 78),Z609,Z609⟩,⟨(R Z1355 u92 92),(R (R Z5506 u62 62) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2227 107),Z6440,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3213 64),Z7203,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3324,Z7244,(R u65 Z25 65)⟩,⟨Z696,Z4798,Z696,Z696⟩,⟨Z1420,Z5595,Z1420,Z1420⟩,⟨(R u43 Z2250 43),Z6498,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z180,Z3524,(R Z7379 u16 16),Z180⟩,⟨Z960,Z4981,Z960,Z960⟩,⟨Z1665,(R (R Z5845 u62 62) u126 126),Z1665,Z1665⟩,⟨(R Z2485 u128 128),(R Z6773 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z344,Z3733,Z7567,Z344⟩,⟨Z1126,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1126,Z1126⟩,⟨Z1959,Z6096,Z1959,Z1959⟩,⟨(R (R u116 Z2675 116) u120 120),Z6935,(R (R u116 Z2675 116) u120 120),(R (R u116 Z2675 116) u120 120)⟩⟩,⟨⟨Z483,(R (R Z4364 u62 62) u126 126),Z7784,Z483⟩,⟨(R Z1253 u120 120),Z5360,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2079,Z6298,Z2079,Z2079⟩,⟨Z2946,Z7088,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3378,(R Z7294 u16 16),(R u1 Z42 1)⟩,⟨Z809,Z4861,Z809,Z809⟩,⟨Z1438,(R (R Z5652 u62 62) u126 126),Z1438,Z1438⟩,⟨(R u45 Z2306 45),Z6574,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3578,Z7419,(R u1 Z201 1)⟩,⟨Z1003,Z5020,Z1003,Z1003⟩,⟨Z1774,(R Z5966 u16 16),Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R Z6819 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z369,Z3828,Z7601,Z369⟩,⟨Z1142,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1142,Z1142⟩,⟨Z1985,Z6142,Z1985,Z1985⟩,⟨(R u113 Z2725 113),Z6965,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z512,(R (R Z4584 u62 62) u126 126),Z512,Z512⟩,⟨Z1311,(R (R Z5406 u62 62) u126 126),Z1311,Z1311⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6350,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2996,(R Z7131 u92 92),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,(R Z7320 u16 16),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4897,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1530,Z5761,Z1530,Z1530⟩,⟨(R u109 Z2323 109),Z6664,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z263,Z3632,(R Z7444 u92 92),Z263⟩,⟨Z1065,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1065,Z1065⟩,⟨Z1833,Z6008,Z1833,Z1833⟩,⟨(R u49 Z2528 49),Z6872,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z390,Z3886,Z7656,Z390⟩,⟨(R Z1169 u31 31),(R Z5234 u87 87),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2021,(R Z6194 u92 92),Z2021,Z2021⟩,⟨Z2787,(R Z6992 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z579,(R (R Z4703 u62 62) u126 126),Z579,Z579⟩,⟨Z1327,(R (R Z5471 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2203,Z6402,Z2203,Z2203⟩,⟨(R u116 Z3080 116),(R Z7184 u16 16),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩⟩,⟨⟨⟨Z158,Z3488,(R (R Z7343 u16 16) u92 92),Z158⟩,⟨Z923,Z4939,Z923,Z923⟩,⟨(R u95 Z1605 95),Z5791,(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨Z2382,(R Z6732 u16 16),Z2382,Z2382⟩⟩,⟨⟨(R Z297 u78 78),Z3680,(R Z7491 u92 92),(R Z297 u78 78)⟩,⟨Z1104,(R (R Z5106 u78 78) u87 87),Z1104,Z1104⟩,⟨(R u116 Z1880 116),Z6052,(R u116 Z1880 116),(R u116 Z1880 116)⟩,⟨(R u49 Z2588 49),Z6914,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4120,Z7716,(R u1 Z414 1)⟩,⟨(R u56 Z1216 56),(R (R Z5305 u62 62) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2052 56),(R Z6248 u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2843 56),(R Z7053 u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4761 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1360,(R Z5543 u87 87),Z1360,Z1360⟩,⟨(R u107 Z2232 107),(R Z6454 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u95 Z3255 95),Z7215,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 (R u56 Z3272 56) 64),Z7225,(R u1 Z4 1)⟩,⟨(R u109 Z657 109),Z4774,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1386 u31 31),(R (R (R Z5557 u62 62) u87 87) u126 126),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u107 Z2237 107),Z6468,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z163,Z3496,(R (R Z7353 u16 16) u92 92),Z163⟩,⟨Z931,Z4949,Z931,Z931⟩,⟨(R u95 Z1617 95),(R (R Z5809 u62 62) u126 126),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6745,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z309,Z3688,Z7508,Z309⟩,⟨Z1109,(R (R Z5114 u78 78) u87 87),Z1109,Z1109⟩,⟨(R u45 Z1892 45),(R Z6064 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2613 113),(R Z6921 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4182 u62 62) u78 78) u126 126),(R Z7737 u92 92),(R u65 Z440 65)⟩,⟨(R u56 Z1221 56),(R Z5333 u87 87),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2059 56),(R Z6258 u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7059 u16 16),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,(R Z7255 u92 92),(R u65 Z30 65)⟩,⟨(R (R Z748 u16 16) u31 31),(R Z4823 u87 87),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1425,Z5614,Z1425,Z1425⟩,⟨(R u107 Z2271 107),Z6522,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z187,Z3545,(R Z7393 u16 16),Z187⟩,⟨Z986,Z4993,Z986,Z986⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5862 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2493 49),(R Z6783 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3761,Z7574,(R Z351 u87 87)⟩,⟨Z1131,(R Z5152 u78 78),Z1131,Z1131⟩,⟨Z1967,Z6112,Z1967,Z1967⟩,⟨Z2681,Z6943,Z2681,Z2681⟩⟩,⟨⟨Z495,(R (R Z4462 u62 62) u126 126),Z7837,Z495⟩,⟨Z1278,Z5377,Z1278,Z1278⟩,⟨Z2088,(R Z6310 u92 92),Z2088,Z2088⟩,⟨Z2970,Z7103,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3393,(R Z7300 u16 16),(R u65 Z63 65)⟩,⟨Z820,Z4869,Z820,Z820⟩,⟨(R u95 (R u93 Z1496 93) 95),(R (R Z5685 u62 62) u126 126),(R u95 (R u93 Z1496 93) 95),(R u95 (R u93 Z1496 93) 95)⟩,⟨(R u45 Z2311 45),Z6588,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3599,Z7425,(R u65 Z227 65)⟩,⟨Z1021,(R (R Z5045 u62 62) u126 126),Z1021,Z1021⟩,⟨Z1781,Z5978,Z1781,Z1781⟩,⟨(R u113 Z2513 113),(R Z6839 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3847,Z7628,(R Z379 u16 16)⟩,⟨Z1147,Z5199,Z1147,Z1147⟩,⟨Z1990,Z6160,Z1990,Z1990⟩,⟨(R u56 Z2747 56),(R Z6972 u92 92),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4616 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1316,(R Z5419 u87 87),Z1316,Z1316⟩,⟨Z2172,(R Z6362 u92 92),Z2172,Z2172⟩,⟨(R u43 Z3018 43),Z7155,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3451,(R Z7326 u16 16),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4908 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1541 u29 29) u62 62),Z5769,(R (R Z1541 u29 29) u62 62),(R (R Z1541 u29 29) u62 62)⟩,⟨(R u109 Z2328 109),Z6696,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z273,Z3641,Z7454,Z273⟩,⟨(R u93 Z1088 93),(R Z5079 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1858 u52 52),Z6022,(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6889,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z395,Z4016,Z7670,Z395⟩,⟨Z1204,(R (R Z5256 u62 62) u126 126),Z1204,Z1204⟩,⟨Z2032,Z6212,Z2032,Z2032⟩,⟨Z2802,Z7005,Z2802,Z2802⟩⟩,⟨⟨(R Z590 u16 16),(R Z4733 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1342,Z5482,Z1342,Z1342⟩,⟨(R u43 Z2213 43),Z6414,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3143 109),Z7191,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u56 Z3282 56) 64),Z7232,(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4782 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1410 u92 92),(R Z5571 u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2241 107),Z6480,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z167,Z3503,(R (R Z7360 u16 16) u92 92),Z167⟩,⟨Z936,Z4954,Z936,Z936⟩,⟨(R u64 Z1638 64),(R (R Z5821 u62 62) u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2435,Z6760,Z2435,Z2435⟩⟩,⟨⟨Z323,Z3712,Z7535,Z323⟩,⟨Z1113,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1113,Z1113⟩,⟨(R u109 Z1930 109),Z6076,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u116 Z2662 116),(R Z6926 u16 16),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z466,(R Z4260 u87 87),(R Z7756 u92 92),Z466⟩,⟨Z1241,Z5342,Z1241,Z1241⟩,⟨(R u56 Z2065 56),(R Z6278 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 (R Z2863 u52 52) 56),Z7069,(R u56 (R Z2863 u52 52) 56),(R u56 (R Z2863 u52 52) 56)⟩⟩⟩,⟨⟨⟨Z35,Z3353,Z7263,Z35⟩,⟨Z755,Z4829,Z755,Z755⟩,⟨Z1430,(R (R Z5636 u62 62) u126 126),Z1430,Z1430⟩,⟨(R u107 Z2275 107),(R Z6542 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z191,Z3553,Z7405,Z191⟩,⟨Z991,(R (R Z5000 u62 62) u126 126),Z991,Z991⟩,⟨Z1754,Z5903,Z1754,Z1754⟩,⟨(R u49 Z2497 49),Z6797,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z356,Z3773,Z7584,Z356⟩,⟨Z1135,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1135,Z1135⟩,⟨Z1975,Z6122,Z1975,Z1975⟩,⟨(R u113 Z2708 113),Z6953,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z505,Z4556,Z505,Z505⟩,⟨(R u93 Z1287 93),Z5387,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2098 u120 120),Z6324,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2976,Z7109,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3403,(R Z7307 u16 16),(R u65 Z67 65)⟩,⟨(R Z824 u78 78),Z4878,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u95 (R u93 Z1503 93) 95),(R (R Z5705 u62 62) u126 126),(R u95 (R u93 Z1503 93) 95),(R u95 (R u93 Z1503 93) 95)⟩,⟨(R u109 Z2316 109),Z6630,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,(R Z7434 u92 92),(R u65 Z239 65)⟩,⟨(R u116 Z1028 116),(R (R Z5056 u62 62) u126 126),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u43 Z1792 43),Z5986,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2517 113),Z6850,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z383,Z3861,Z7641,Z383⟩,⟨Z1154,(R (R Z5206 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1994,Z6174,Z1994,Z1994⟩,⟨Z2779,Z6978,Z2779,Z2779⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4644 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1320,(R (R (R Z5429 u62 62) u87 87) u126 126),Z1320,Z1320⟩,⟨Z2178,Z6374,Z2178,Z2178⟩,⟨(R u107 Z3035 107),(R Z7173 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3458,(R Z7332 u16 16),(R u65 Z127 65)⟩,⟨Z905,(R Z4915 u78 78),Z905,Z905⟩,⟨(R u93 Z1550 93),(R (R Z5777 u62 62) u126 126),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 Z2334 45),Z6716,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z285,Z3656,Z7459,Z285⟩,⟨Z1097,(R (R (R Z5086 u62 62) u78 78) u126 126),Z1097,Z1097⟩,⟨(R u116 Z1866 116),(R Z6038 u16 16),(R u116 Z1866 116),(R u116 Z1866 116)⟩,⟨(R u113 Z2553 113),(R Z6901 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z399,Z4060,(R Z7688 u92 92),Z399⟩,⟨(R u56 Z1208 56),Z5274,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2043,Z6226,Z2043,Z2043⟩,⟨(R Z2834 u120 120),Z7019,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z596,Z4743,Z596,Z596⟩,⟨Z1352,Z5496,Z1352,Z1352⟩,⟨(R u43 Z2224 43),Z6434,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7198,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R Z7238 u92 92),(R u65 Z22 65)⟩,⟨(R Z693 u16 16),Z4792,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1417,(R (R (R Z5584 u62 62) u87 87) u126 126),Z1417,Z1417⟩,⟨(R u43 Z2246 43),Z6488,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z176,Z3519,(R Z7367 u16 16),Z176⟩,⟨Z957,(R Z4969 u87 87),Z957,Z957⟩,⟨(R u95 Z1653 95),(R (R Z5837 u62 62) u126 126),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R Z2482 u128 128),(R Z6767 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z333,Z3719,Z7553,Z333⟩,⟨Z1123,(R Z5131 u78 78),Z1123,Z1123⟩,⟨Z1950,Z6090,Z1950,Z1950⟩,⟨(R u116 Z2669 116),Z6932,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z477,Z4312,Z7778,Z477⟩,⟨(R (R Z1250 u87 87) u120 120),Z5355,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u56 Z2069 56),(R Z6286 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u113 Z2924 113),Z7079,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3373,Z7281,(R u1 Z39 1)⟩,⟨(R u95 Z767 95),(R (R Z4847 u62 62) u126 126),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨Z1434,Z5646,Z1434,Z1434⟩,⟨(R u45 Z2299 45),(R Z6558 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3561,(R Z7413 u92 92),(R u1 Z195 1)⟩,⟨Z997,Z5016,Z997,Z997⟩,⟨Z1770,Z5958,Z1770,Z1770⟩,⟨(R u49 Z2505 49),Z6809,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z363,Z3816,(R Z7595 u92 92),Z363⟩,⟨Z1139,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1139,Z1139⟩,⟨Z1982,(R Z6132 u92 92),Z1982,Z1982⟩,⟨(R u113 Z2718 113),(R Z6961 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z509,Z4578,Z509,Z509⟩,⟨Z1308,Z5398,Z1308,Z1308⟩,⟨Z2102,Z6338,Z2102,Z2102⟩,⟨(R Z2993 u126 126),Z7119,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3417,(R Z7311 u16 16),(R u65 Z71 65)⟩,⟨(R Z829 u78 78),Z4888,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u95 (R u93 Z1507 93) 95),Z5756,(R u95 (R u93 Z1507 93) 95),(R u95 (R u93 Z1507 93) 95)⟩,⟨(R u109 Z2320 109),Z6646,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z258,Z3617,Z7440,Z258⟩,⟨Z1042,(R Z5065 u78 78),Z1042,Z1042⟩,⟨(R u107 Z1819 107),Z5996,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),Z6866,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z387,Z3881,(R Z7650 u92 92),Z387⟩,⟨Z1161,(R (R Z5220 u62 62) u126 126),Z1161,Z1161⟩,⟨Z2017,Z6186,Z2017,Z2017⟩,⟨(R (R Z2784 u120 120) u126 126),Z6983,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z559,(R (R Z4688 u62 62) u126 126),Z559,Z559⟩,⟨Z1324,Z5446,Z1324,Z1324⟩,⟨Z2200,Z6390,Z2200,Z2200⟩,⟨Z3052,(R (R Z7178 u16 16) u92 92),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z141,Z3464,(R Z7339 u16 16),Z141⟩,⟨Z920,Z4921,Z920,Z920⟩,⟨(R u95 (R u93 Z1601 93) 95),(R (R Z5786 u62 62) u126 126),(R u95 (R u93 Z1601 93) 95),(R u95 (R u93 Z1601 93) 95)⟩,⟨(R u109 Z2357 109),Z6725,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3674,Z7484,(R Z294 u78 78)⟩,⟨Z1101,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1101,Z1101⟩,⟨Z1876,Z6046,Z1876,Z1876⟩,⟨(R u113 Z2557 113),(R Z6907 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z403,(R (R Z4114 u62 62) u126 126),(R Z7695 u92 92),Z403⟩,⟨Z1213,(R (R Z5296 u62 62) u126 126),Z1213,Z1213⟩,⟨Z2048,(R Z6240 u16 16),Z2048,Z2048⟩,⟨(R (R Z2838 u87 87) u120 120),Z7032,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4758 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1356 u92 92),(R (R Z5508 u62 62) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2228 107),Z6442,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3237 u31 31),(R Z7205 u92 92),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,Z7246,(R u65 Z26 65)⟩,⟨(R Z697 u16 16),(R Z4799 u87 87),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1421,(R (R Z5596 u62 62) u126 126),Z1421,Z1421⟩,⟨(R u43 Z2251 43),Z6500,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z181,Z3525,(R Z7380 u16 16),Z181⟩,⟨Z971,Z4985,Z971,Z971⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5850 u62 62) u126 126),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R Z2486 u128 128),(R Z6775 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R Z347 u87 87),Z3735,(R Z7568 u92 92),(R Z347 u87 87)⟩,⟨Z1127,(R Z5148 u78 78),Z1127,Z1127⟩,⟨Z1962,Z6102,Z1962,Z1962⟩,⟨(R (R u116 Z2676 116) u120 120),(R Z6936 u92 92),(R (R u116 Z2676 116) u120 120),(R (R u116 Z2676 116) u120 120)⟩⟩,⟨⟨Z484,(R (R (R Z4414 u62 62) u87 87) u126 126),Z7791,Z484⟩,⟨Z1254,(R (R Z5361 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2080,Z6300,Z2080,Z2080⟩,⟨Z2949,Z7091,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3380,(R Z7295 u16 16),(R u1 Z43 1)⟩,⟨Z810,Z4863,Z810,Z810⟩,⟨Z1439,Z5664,Z1439,Z1439⟩,⟨(R u45 Z2307 45),Z6576,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3581,Z7420,(R u1 Z206 1)⟩,⟨Z1006,(R (R Z5027 u62 62) u126 126),Z1006,Z1006⟩,⟨Z1775,(R Z5968 u16 16),Z1775,Z1775⟩,⟨(R u113 Z2509 113),Z6820,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z372,Z3829,Z7602,Z372⟩,⟨Z1143,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1143,Z1143⟩,⟨Z1986,Z6148,Z1986,Z1986⟩,⟨(R u113 Z2726 113),Z6967,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4588,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1312,Z5409,Z1312,Z1312⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6352,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2997 u126 126),(R Z7134 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3433,(R Z7321 u16 16),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4901 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1531,Z5762,Z1531,Z1531⟩,⟨(R u109 Z2324 109),Z6666,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z267,Z3633,(R Z7447 u92 92),Z267⟩,⟨(R Z1067 u29 29),(R (R Z5074 u78 78) u87 87),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1837,Z6014,Z1837,Z1837⟩,⟨(R u49 Z2529 49),Z6878,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z391,(R Z3980 u78 78),Z7657,Z391⟩,⟨(R Z1172 u31 31),Z5237,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2022,(R Z6196 u92 92),Z2022,Z2022⟩,⟨(R u56 Z2794 56),(R Z6997 u92 92),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4704 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1338,Z5473,Z1338,Z1338⟩,⟨Z2204,Z6404,Z2204,Z2204⟩,⟨(R u116 Z3092 116),(R Z7185 u16 16),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩,⟨⟨⟨Z159,Z3489,(R Z7344 u16 16),Z159⟩,⟨Z924,Z4940,Z924,Z924⟩,⟨(R u95 Z1608 95),(R (R Z5794 u62 62) u126 126),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6734,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3682,Z7492,(R Z298 u78 78)⟩,⟨Z1105,(R (R Z5107 u78 78) u87 87),Z1105,Z1105⟩,⟨(R u116 Z1882 116),Z6054,(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6915,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4128 u78 78),Z7728,(R u1 Z423 1)⟩,⟨(R u56 Z1217 56),(R (R Z5310 u62 62) u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2053,(R Z6250 u16 16),Z2053,Z2053⟩,⟨(R u56 Z2844 56),(R Z7055 u16 16),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4765 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1362,(R Z5544 u87 87),Z1362,Z1362⟩,⟨(R u107 Z2233 107),(R Z6456 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3258 u128 128),Z7216,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 (R u56 Z3273 56) 64),Z7227,(R u1 Z8 1)⟩,⟨(R u109 Z659 109),Z4775,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u95 Z1397 95),(R (R (R Z5564 u62 62) u87 87) u126 126),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u107 Z2238 107),Z6470,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z164,Z3498,(R (R Z7355 u16 16) u92 92),Z164⟩,⟨Z932,(R (R Z4950 u62 62) u126 126),Z932,Z932⟩,⟨(R u95 (R Z1623 u87 87) 95),(R (R Z5814 u62 62) u126 126),(R u95 (R Z1623 u87 87) 95),(R u95 (R Z1623 u87 87) 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6752,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z310,Z3707,(R Z7522 u92 92),Z310⟩,⟨Z1110,(R Z5115 u78 78),Z1110,Z1110⟩,⟨(R u109 Z1918 109),Z6066,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2614 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,(R (R (R Z4184 u62 62) u78 78) u126 126),(R Z7738 u92 92),Z455⟩,⟨Z1222,(R Z5335 u87 87),Z1222,Z1222⟩,⟨(R u56 Z2061 56),(R Z6260 u16 16),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7062 u16 16),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3339,Z7258,(R u65 Z31 65)⟩,⟨(R (R Z749 u16 16) u31 31),(R (R (R Z4824 u62 62) u87 87) u126 126),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1426,(R (R Z5615 u62 62) u126 126),Z1426,Z1426⟩,⟨(R u107 Z2272 107),Z6526,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z188,Z3546,Z7398,Z188⟩,⟨(R Z988 u87 87),Z4994,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1731,(R (R Z5866 u62 62) u126 126),Z1731,Z1731⟩,⟨(R u49 Z2494 49),Z6784,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3763,Z7575,(R Z352 u87 87)⟩,⟨Z1132,(R Z5154 u78 78),Z1132,Z1132⟩,⟨Z1969,Z6116,Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z6944,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z499,(R (R Z4464 u62 62) u126 126),Z7840,Z499⟩,⟨(R Z1279 u29 29),Z5379,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2090,(R Z6312 u92 92),Z2090,Z2090⟩,⟨(R Z2971 u62 62),Z7104,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3394,(R Z7301 u16 16),(R u65 Z64 65)⟩,⟨Z821,Z4871,Z821,Z821⟩,⟨(R u93 Z1497 93),(R (R Z5691 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2312 45),Z6590,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3601,Z7428,(R u65 Z231 65)⟩,⟨(R u116 Z1022 116),(R (R Z5049 u62 62) u126 126),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1782,Z5980,Z1782,Z1782⟩,⟨(R u113 Z2514 113),(R Z6842 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z380,Z3848,(R Z7633 u92 92),Z380⟩,⟨Z1149,Z5201,Z1149,Z1149⟩,⟨Z1991,Z6162,Z1991,Z1991⟩,⟨(R u56 Z2750 56),Z6973,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4620,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1317,(R Z5421 u87 87),Z1317,Z1317⟩,⟨Z2175,(R Z6364 u92 92),Z2175,Z2175⟩,⟨(R u107 Z3028 107),Z7160,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3452,(R Z7328 u16 16),(R u65 Z118 65)⟩,⟨Z883,(R Z4909 u78 78),Z883,Z883⟩,⟨(R Z1545 u62 62),Z5771,(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨Z2329,Z6702,Z2329,Z2329⟩⟩,⟨⟨Z276,Z3652,Z7455,Z276⟩,⟨(R Z1091 u87 87),(R Z5080 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1859,Z6032,Z1859,Z1859⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6892,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z396,Z4020,Z7674,Z396⟩,⟨(R u56 Z1205 56),Z5268,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2035,Z6218,Z2035,Z2035⟩,⟨Z2807,Z7006,Z2807,Z2807⟩⟩,⟨⟨(R Z591 u16 16),Z4736,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1343,(R (R Z5486 u62 62) u126 126),Z1343,Z1343⟩,⟨(R u43 Z2214 43),Z6416,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3145 109),(R Z7192 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3283 64),Z7234,(R u65 Z19 65)⟩,⟨Z676,(R Z4785 u87 87),Z676,Z676⟩,⟨Z1414,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1414,Z1414⟩,⟨(R u43 Z2243 43),Z6482,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z172,Z3505,(R Z7363 u16 16),Z172⟩,⟨Z941,Z4958,Z941,Z941⟩,⟨(R u64 Z1640 64),(R (R Z5826 u62 62) u126 126),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2457 u16 16),Z6761,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z328,Z3715,Z7536,Z328⟩,⟨Z1114,(R Z5128 u78 78),Z1114,Z1114⟩,⟨(R u109 Z1931 109),Z6078,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u116 Z2663 116),(R Z6928 u16 16),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z471,Z4276,(R Z7764 u92 92),Z471⟩,⟨Z1244,Z5346,Z1244,Z1244⟩,⟨(R u56 Z2066 56),(R Z6280 u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u49 Z2902 49),Z7071,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,Z7272,(R u1 Z36 1)⟩,⟨(R u95 Z756 95),(R (R Z4836 u62 62) u126 126),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨Z1431,(R (R Z5641 u62 62) u126 126),Z1431,Z1431⟩,⟨(R u107 Z2276 107),(R Z6548 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z192,Z3557,Z7407,Z192⟩,⟨Z992,Z5013,Z992,Z992⟩,⟨Z1755,Z5918,Z1755,Z1755⟩,⟨(R u49 Z2499 49),Z6800,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z357,Z3774,Z7586,Z357⟩,⟨Z1136,(R Z5164 u78 78),Z1136,Z1136⟩,⟨Z1976,Z6124,Z1976,Z1976⟩,⟨(R u113 Z2712 113),Z6956,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4560,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1293 93),(R (R Z5388 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2099 u120 120),Z6328,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2986,Z7112,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3405,(R Z7308 u16 16),(R u65 Z68 65)⟩,⟨(R Z825 u78 78),(R (R Z4881 u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u95 (R u93 Z1504 93) 95),(R (R Z5707 u62 62) u126 126),(R u95 (R u93 Z1504 93) 95),(R u95 (R u93 Z1504 93) 95)⟩,⟨(R u109 Z2317 109),Z6638,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z244,Z3614,Z7435,Z244⟩,⟨(R u116 Z1031 116),(R (R Z5059 u78 78) u87 87),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u43 Z1793 43),(R Z5990 u92 92),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2518 113),Z6852,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z384,Z3866,(R Z7643 u92 92),Z384⟩,⟨Z1155,Z5207,Z1155,Z1155⟩,⟨Z1995,Z6176,Z1995,Z1995⟩,⟨(R (R Z2781 u120 120) u126 126),Z6979,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4648,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1321,(R Z5430 u87 87),Z1321,Z1321⟩,⟨Z2197,Z6378,Z2197,Z2197⟩,⟨(R u107 Z3037 107),(R Z7175 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3460,(R (R Z7333 u16 16) u92 92),(R u65 Z128 65)⟩,⟨Z906,(R Z4918 u78 78),Z906,Z906⟩,⟨Z1556,Z5780,Z1556,Z1556⟩,⟨(R u45 Z2336 45),Z6718,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z286,Z3660,Z7468,Z286⟩,⟨Z1098,(R Z5087 u78 78),Z1098,Z1098⟩,⟨(R u116 Z1869 116),(R Z6040 u16 16),(R u116 Z1869 116),(R u116 Z1869 116)⟩,⟨(R u113 Z2554 113),Z6904,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z400,Z4076,(R Z7691 u92 92),Z400⟩,⟨Z1209,(R (R Z5275 u62 62) u126 126),Z1209,Z1209⟩,⟨Z2044,(R Z6234 u16 16),Z2044,Z2044⟩,⟨(R (R Z2835 u87 87) u120 120),Z7023,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z602,(R (R Z4749 u62 62) u126 126),Z602,Z602⟩,⟨Z1353,(R (R Z5497 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u43 Z2225 43),Z6436,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3211,Z7199,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,Z7239,(R u65 Z23 65)⟩,⟨(R Z694 u16 16),Z4794,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1418,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1418,Z1418⟩,⟨(R u43 Z2247 43),(R Z6494 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z178,Z3521,(R Z7368 u16 16),Z178⟩,⟨Z958,(R (R (R Z4977 u62 62) u87 87) u126 126),Z958,Z958⟩,⟨(R u95 Z1654 95),(R (R Z5841 u62 62) u126 126),(R u95 Z1654 95),(R u95 Z1654 95)⟩,⟨Z2483,(R (R Z6769 u16 16) u92 92),Z2483,Z2483⟩⟩,⟨⟨Z335,Z3721,Z7554,Z335⟩,⟨Z1124,(R Z5132 u78 78),Z1124,Z1124⟩,⟨Z1955,Z6092,Z1955,Z1955⟩,⟨(R u116 Z2670 116),Z6933,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z478,Z4338,Z7779,Z478⟩,⟨(R (R Z1251 u87 87) u120 120),Z5357,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2076,Z6294,Z2076,Z2076⟩,⟨(R u113 Z2928 113),(R Z7085 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,Z7288,(R u1 Z40 1)⟩,⟨Z772,Z4859,Z772,Z772⟩,⟨Z1435,(R (R Z5650 u62 62) u126 126),Z1435,Z1435⟩,⟨(R u45 Z2300 45),(R Z6560 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z199 1),Z3572,Z7414,(R u1 Z199 1)⟩,⟨Z1000,Z5018,Z1000,Z1000⟩,⟨Z1772,Z5960,Z1772,Z1772⟩,⟨(R u113 Z2506 113),Z6812,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z365,Z3817,Z7598,Z365⟩,⟨Z1140,(R Z5177 u78 78),Z1140,Z1140⟩,⟨Z1983,Z6134,Z1983,Z1983⟩,⟨(R u113 Z2719 113),Z6962,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4580,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1309,(R (R Z5401 u62 62) u126 126),Z1309,Z1309⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6340,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2994 u126 126),Z7125,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨Z87,Z3418,(R Z7316 u16 16),Z87⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4892 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1517 93),Z5758,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2321 109),Z6658,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z261,Z3618,Z7441,Z261⟩,⟨(R Z1063 u29 29),(R Z5066 u78 78),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u107 Z1827 107),Z6002,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,Z6870,Z2522,Z2522⟩⟩,⟨⟨Z388,Z3884,Z7653,Z388⟩,⟨Z1164,(R Z5225 u87 87),Z1164,Z1164⟩,⟨Z2018,Z6188,Z2018,Z2018⟩,⟨(R Z2785 u126 126),Z6988,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z565,(R (R Z4701 u62 62) u126 126),Z565,Z565⟩,⟨Z1325,(R (R Z5452 u62 62) u126 126),Z1325,Z1325⟩,⟨Z2201,Z6392,Z2201,Z2201⟩,⟨Z3056,(R Z7179 u16 16),Z3056,Z3056⟩⟩⟩,⟨⟨⟨Z149,Z3465,(R Z7340 u16 16),Z149⟩,⟨Z921,Z4928,Z921,Z921⟩,⟨(R u95 (R u93 Z1602 93) 95),(R (R Z5788 u62 62) u126 126),(R u95 (R u93 Z1602 93) 95),(R u95 (R u93 Z1602 93) 95)⟩,⟨(R u109 Z2360 109),Z6727,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3675,Z7486,(R Z295 u78 78)⟩,⟨Z1102,(R (R Z5102 u78 78) u87 87),Z1102,Z1102⟩,⟨(R u116 Z1877 116),Z6048,(R u116 Z1877 116),(R u116 Z1877 116)⟩,⟨(R u113 Z2558 113),Z6908,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z405,(R (R Z4115 u62 62) u126 126),Z7701,Z405⟩,⟨(R u56 Z1214 56),(R (R Z5301 u62 62) u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2049,(R Z6242 u16 16),Z2049,Z2049⟩,⟨(R Z2839 u87 87),Z7044,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z613,(R Z4759 u78 78),Z613,Z613⟩,⟨(R Z1357 u92 92),(R (R (R Z5519 u62 62) u87 87) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2229 107),Z6450,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u95 Z3250 95),Z7206,(R u95 Z3250 95),(R u95 Z3250 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3326,(R Z7248 u92 92),(R u65 Z27 65)⟩,⟨Z724,(R (R Z4811 u62 62) u126 126),Z724,Z724⟩,⟨Z1422,Z5608,Z1422,Z1422⟩,⟨(R u43 Z2252 43),Z6506,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z184,Z3540,(R Z7384 u16 16),Z184⟩,⟨(R Z983 u87 87),Z4988,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5852 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),(R Z6776 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z348,Z3756,Z7569,Z348⟩,⟨Z1128,(R Z5149 u78 78),Z1128,Z1128⟩,⟨Z1964,Z6104,Z1964,Z1964⟩,⟨(R (R u116 Z2677 116) u120 120),Z6937,(R (R u116 Z2677 116) u120 120),(R (R u116 Z2677 116) u120 120)⟩⟩,⟨⟨Z485,(R (R (R Z4416 u62 62) u87 87) u126 126),Z7792,Z485⟩,⟨Z1257,Z5374,Z1257,Z1257⟩,⟨Z2082,Z6302,Z2082,Z2082⟩,⟨Z2960,Z7092,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3382,(R Z7296 u16 16),(R u1 Z44 1)⟩,⟨Z811,Z4865,Z811,Z811⟩,⟨(R u95 (R u93 Z1493 93) 95),Z5669,(R u95 (R u93 Z1493 93) 95),(R u95 (R u93 Z1493 93) 95)⟩,⟨(R u45 Z2308 45),Z6578,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3582,Z7421,(R u65 Z221 65)⟩,⟨Z1016,Z5030,Z1016,Z1016⟩,⟨Z1778,Z5972,Z1778,Z1778⟩,⟨(R u113 Z2510 113),Z6823,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z376,Z3830,Z7603,Z376⟩,⟨Z1144,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1144,Z1144⟩,⟨Z1987,Z6154,Z1987,Z1987⟩,⟨Z2731,Z6968,Z2731,Z2731⟩⟩,⟨⟨(R u43 Z522 43),Z4590,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1313,(R (R Z5410 u62 62) u126 126),Z1313,Z1313⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6354,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2998 u126 126),Z7139,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3434,(R (R Z7322 u16 16) u92 92),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4903 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1533,Z5765,Z1533,Z1533⟩,⟨(R u109 Z2325 109),Z6690,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z268,Z3635,(R Z7449 u92 92),Z268⟩,⟨(R Z1068 u29 29),(R Z5075 u78 78),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1841,Z6016,Z1841,Z1841⟩,⟨(R u49 Z2530 49),(R Z6885 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z392,Z3988,Z7658,Z392⟩,⟨(R Z1173 u31 31),Z5242,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2025,Z6198,Z2025,Z2025⟩,⟨(R u56 Z2795 56),(R Z6999 u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4724 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1339,Z5475,Z1339,Z1339⟩,⟨Z2205,Z6406,Z2205,Z2205⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7186 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3491,(R Z7347 u16 16),Z160⟩,⟨Z926,Z4942,Z926,Z926⟩,⟨(R u95 (R u93 Z1610 93) 95),Z5797,(R u95 (R u93 Z1610 93) 95),(R u95 (R u93 Z1610 93) 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6736,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3683,(R Z7502 u92 92),(R Z299 u78 78)⟩,⟨Z1106,(R (R Z5108 u78 78) u87 87),Z1106,Z1106⟩,⟨(R u116 Z1883 116),Z6056,(R u116 Z1883 116),(R u116 Z1883 116)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z6917 u16 16),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z429,(R Z4143 u78 78),Z7730,Z429⟩,⟨Z1218,(R (R Z5312 u62 62) u126 126),Z1218,Z1218⟩,⟨(R u56 Z2055 56),(R Z6252 u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z7056 u16 16),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z617 u92 92),(R (R (R Z4766 u62 62) u78 78) u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1364,(R Z5545 u87 87),Z1364,Z1364⟩,⟨(R u107 Z2234 107),Z6458,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R Z7217 u92 92),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3274 64),(R Z7228 u92 92),(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4776,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1401,(R Z5567 u87 87),Z1401,Z1401⟩,⟨(R u107 Z2239 107),Z6472,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z165,Z3500,(R (R Z7356 u16 16) u92 92),Z165⟩,⟨Z933,Z4951,Z933,Z933⟩,⟨Z1625,(R (R Z5816 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6757,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z320,Z3708,(R Z7527 u92 92),Z320⟩,⟨Z1111,(R Z5117 u78 78),Z1111,Z1111⟩,⟨(R u109 Z1924 109),Z6068,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2616 113),(R Z6923 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,(R (R Z4246 u62 62) u126 126),(R Z7739 u92 92),Z459⟩,⟨Z1238,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1238,Z1238⟩,⟨Z2062,(R Z6266 u16 16),Z2062,Z2062⟩,⟨(R u56 Z2856 56),(R Z7065 u16 16),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,Z7261,(R u65 Z32 65)⟩,⟨Z752,(R Z4825 u87 87),Z752,Z752⟩,⟨Z1427,(R (R Z5623 u62 62) u126 126),Z1427,Z1427⟩,⟨(R u107 Z2273 107),(R Z6534 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z189,Z3547,Z7399,Z189⟩,⟨Z989,Z4996,Z989,Z989⟩,⟨Z1742,(R (R Z5868 u62 62) u126 126),Z1742,Z1742⟩,⟨(R u49 Z2495 49),Z6789,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z353,Z3765,Z7576,Z353⟩,⟨Z1133,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1133,Z1133⟩,⟨Z1972,Z6118,Z1972,Z1972⟩,⟨(R u49 Z2688 49),Z6947,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z500,(R (R Z4506 u62 62) u126 126),Z500,Z500⟩,⟨(R u93 Z1281 93),(R (R Z5380 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2093,Z6314,Z2093,Z2093⟩,⟨(R Z2972 u62 62),Z7107,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3395,(R Z7303 u16 16),(R u65 Z65 65)⟩,⟨Z822,(R (R Z4874 u62 62) u126 126),Z822,Z822⟩,⟨(R u93 Z1500 93),(R (R Z5696 u62 62) u126 126),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2314 109),Z6592,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3602,Z7430,(R u65 Z232 65)⟩,⟨(R u116 Z1025 116),(R (R Z5054 u62 62) u126 126),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1784,Z5982,Z1784,Z1784⟩,⟨(R u113 Z2515 113),(R Z6844 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z381,Z3849,Z7634,Z381⟩,⟨Z1151,Z5203,Z1151,Z1151⟩,⟨Z1992,Z6164,Z1992,Z1992⟩,⟨(R Z2759 u62 62),Z6975,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u107 Z548 107),Z4628,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1318,(R Z5423 u87 87),Z1318,Z1318⟩,⟨Z2176,Z6366,Z2176,Z2176⟩,⟨(R u107 Z3031 107),Z7161,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3454,(R Z7329 u16 16),(R u65 Z125 65)⟩,⟨Z894,(R Z4911 u78 78),Z894,Z894⟩,⟨(R u93 Z1546 93),(R (R Z5772 u62 62) u126 126),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 Z2330 45),Z6713,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z277,Z3653,Z7457,Z277⟩,⟨Z1095,(R Z5082 u78 78),Z1095,Z1095⟩,⟨(R Z1862 u52 52),Z6034,(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6895,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z397,(R (R Z4042 u62 62) u126 126),Z7682,Z397⟩,⟨Z1206,Z5270,Z1206,Z1206⟩,⟨Z2038,Z6220,Z2038,Z2038⟩,⟨Z2827,Z7007,Z2827,Z2827⟩⟩,⟨⟨Z592,(R Z4737 u87 87),Z592,Z592⟩,⟨Z1350,Z5487,Z1350,Z1350⟩,⟨(R u43 Z2216 43),Z6422,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7193,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u56 Z3284 56) 64),Z7235,(R u65 Z20 65)⟩,⟨Z688,Z4789,Z688,Z688⟩,⟨Z1415,(R Z5576 u87 87),Z1415,Z1415⟩,⟨(R u43 Z2244 43),Z6484,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z174,Z3506,(R Z7364 u16 16),Z174⟩,⟨Z953,Z4960,Z953,Z953⟩,⟨(R u64 Z1643 64),(R (R Z5830 u62 62) u126 126),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2476,(R Z6764 u16 16),Z2476,Z2476⟩⟩,⟨⟨Z330,Z3716,Z7546,Z330⟩,⟨Z1115,(R Z5129 u78 78),Z1115,Z1115⟩,⟨Z1939,Z6086,Z1939,Z1939⟩,⟨(R u116 Z2664 116),(R Z6929 u16 16),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z472,Z4280,(R Z7766 u92 92),Z472⟩,⟨(R Z1248 u87 87),(R (R Z5350 u62 62) u126 126),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2067,(R Z6282 u16 16),Z2067,Z2067⟩,⟨(R u49 Z2911 49),Z7073,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,Z7279,(R u1 Z37 1)⟩,⟨(R u95 Z758 95),Z4837,(R u95 Z758 95),(R u95 Z758 95)⟩,⟨Z1432,Z5644,Z1432,Z1432⟩,⟨(R u107 Z2277 107),(R Z6554 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z193,Z3559,Z7411,Z193⟩,⟨Z994,Z5014,Z994,Z994⟩,⟨Z1756,Z5954,Z1756,Z1756⟩,⟨(R u49 Z2500 49),Z6802,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z359,Z3810,(R Z7588 u92 92),Z359⟩,⟨Z1137,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1137,Z1137⟩,⟨Z1979,Z6126,Z1979,Z1979⟩,⟨(R u113 Z2713 113),Z6959,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4566,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1304,Z5391,Z1304,Z1304⟩,⟨(R Z2100 u120 120),Z6334,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2987,Z7114,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3412,(R Z7309 u16 16),(R u65 Z69 65)⟩,⟨(R Z826 u78 78),Z4882,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u95 (R u93 Z1505 93) 95),Z5753,(R u95 (R u93 Z1505 93) 95),(R u95 (R u93 Z1505 93) 95)⟩,⟨(R u109 Z2318 109),Z6640,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z247,Z3615,Z7437,Z247⟩,⟨(R u116 Z1034 116),(R Z5063 u78 78),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u107 Z1815 107),(R Z5992 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),Z6853,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z385,Z3868,(R Z7648 u92 92),Z385⟩,⟨Z1158,Z5214,Z1158,Z1158⟩,⟨Z1996,Z6178,Z1996,Z1996⟩,⟨(R (R Z2782 u120 120) u126 126),Z6980,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4668 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1322,Z5435,Z1322,Z1322⟩,⟨Z2198,Z6386,Z2198,Z2198⟩,⟨(R u107 Z3042 107),(R Z7176 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3462,(R Z7334 u16 16),(R u65 Z130 65)⟩,⟨Z907,(R (R (R Z4919 u62 62) u78 78) u126 126),Z907,Z907⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R Z5781 u62 62) u126 126),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u45 Z2338 45),Z6719,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z289,Z3671,Z7475,Z289⟩,⟨Z1099,(R (R Z5088 u78 78) u87 87),Z1099,Z1099⟩,⟨(R u116 Z1873 116),Z6042,(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨(R u113 Z2555 113),Z6905,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z401,Z4088,(R Z7693 u92 92),Z401⟩,⟨(R u56 Z1210 56),(R (R Z5283 u62 62) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2046,(R Z6236 u16 16),Z2046,Z2046⟩,⟨(R (R Z2836 u87 87) u120 120),Z7024,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z606,(R (R Z4754 u78 78) u87 87),Z606,Z606⟩,⟨(R Z1354 u92 92),(R (R Z5501 u62 62) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2226 107),Z6438,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 Z3212 64),Z7200,(R u64 Z3212 64),(R u64 Z3212 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3322,Z7242,(R u65 Z24 65)⟩,⟨(R Z695 u16 16),(R (R Z4797 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1419,Z5588,Z1419,Z1419⟩,⟨(R u43 Z2249 43),(R Z6496 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z179,Z3522,(R Z7377 u16 16),Z179⟩,⟨Z959,Z4979,Z959,Z959⟩,⟨(R u95 Z1659 95),Z5842,(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨(R Z2484 u128 128),(R Z6770 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z341,Z3724,Z7561,Z341⟩,⟨Z1125,(R Z5135 u78 78),Z1125,Z1125⟩,⟨Z1956,Z6094,Z1956,Z1956⟩,⟨(R u116 Z2674 116),Z6934,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z480,(R (R Z4362 u62 62) u126 126),Z7783,Z480⟩,⟨(R (R Z1252 u87 87) u120 120),Z5358,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2077,Z6296,Z2077,Z2077⟩,⟨Z2942,Z7086,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3376,(R Z7293 u16 16),(R u1 Z41 1)⟩,⟨Z808,Z4860,Z808,Z808⟩,⟨Z1437,Z5651,Z1437,Z1437⟩,⟨(R u45 Z2301 45),(R Z6562 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3575,Z7417,(R u1 Z200 1)⟩,⟨Z1001,(R (R Z5019 u62 62) u126 126),Z1001,Z1001⟩,⟨Z1773,Z5962,Z1773,Z1773⟩,⟨(R u113 Z2507 113),Z6814,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z366,Z3823,Z7599,Z366⟩,⟨Z1141,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1141,Z1141⟩,⟨Z1984,Z6136,Z1984,Z1984⟩,⟨(R u113 Z2720 113),Z6964,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4582 u62 62) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1310,Z5402,Z1310,Z1310⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6342,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2995 u126 126),(R Z7128 u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z3420,(R Z7317 u16 16),Z88⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4896 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1519,(R (R Z5759 u62 62) u126 126),Z1519,Z1519⟩,⟨(R u109 Z2322 109),Z6662,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z262,Z3620,Z7442,Z262⟩,⟨(R Z1064 u29 29),(R Z5067 u78 78),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R u107 Z1828 107),Z6006,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2527 49),Z6871,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z389,Z3885,Z7654,Z389⟩,⟨Z1167,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1167,Z1167⟩,⟨Z2020,Z6190,Z2020,Z2020⟩,⟨(R (R Z2786 u120 120) u126 126),Z6990,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z573,(R (R Z4702 u62 62) u126 126),Z573,Z573⟩,⟨Z1326,Z5465,Z1326,Z1326⟩,⟨Z2202,Z6394,Z2202,Z2202⟩,⟨(R u64 Z3065 64),(R Z7182 u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨Z151,Z3467,(R Z7341 u16 16),Z151⟩,⟨Z922,(R (R Z4935 u62 62) u126 126),Z922,Z922⟩,⟨(R u95 Z1604 95),Z5789,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6728,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z296,Z3679,Z7489,Z296⟩,⟨Z1103,(R (R Z5105 u78 78) u87 87),Z1103,Z1103⟩,⟨(R u116 Z1879 116),Z6050,(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨Z2575,Z6913,Z2575,Z2575⟩⟩,⟨⟨Z406,(R (R Z4116 u62 62) u126 126),Z7703,Z406⟩,⟨Z1215,Z5302,Z1215,Z1215⟩,⟨Z2050,(R Z6244 u16 16),Z2050,Z2050⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7050,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4760 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1359 u92 92),(R (R (R Z5530 u62 62) u87 87) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2230 107),Z6452,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u95 Z3252 95),Z7209,(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3327,(R Z7251 u92 92),(R u65 Z28 65)⟩,⟨(R Z746 u16 16),(R Z4816 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1423,Z5609,Z1423,Z1423⟩,⟨(R u107 Z2269 107),Z6510,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z185,Z3542,(R Z7385 u16 16),Z185⟩,⟨(R Z984 u87 87),(R (R Z4989 u62 62) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5855 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2491 49),Z6780,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3758,Z7571,(R Z349 u87 87)⟩,⟨Z1129,(R Z5150 u78 78),Z1129,Z1129⟩,⟨Z1965,(R Z6108 u16 16),Z1965,Z1965⟩,⟨(R (R u116 Z2679 116) u120 120),Z6940,(R (R u116 Z2679 116) u120 120),(R (R u116 Z2679 116) u120 120)⟩⟩,⟨⟨Z488,Z4422,Z7794,Z488⟩,⟨(R Z1275 u29 29),Z5375,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2084,Z6304,Z2084,Z2084⟩,⟨Z2962,Z7095,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3388,(R (R Z7297 u16 16) u92 92),(R u1 Z45 1)⟩,⟨Z812,(R (R Z4866 u62 62) u126 126),Z812,Z812⟩,⟨(R u95 (R u93 Z1494 93) 95),(R (R Z5670 u62 62) u126 126),(R u95 (R u93 Z1494 93) 95),(R u95 (R u93 Z1494 93) 95)⟩,⟨(R u45 Z2309 45),Z6580,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3585,Z7423,(R u65 Z225 65)⟩,⟨Z1018,(R (R Z5034 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1779,Z5974,Z1779,Z1779⟩,⟨(R u113 Z2511 113),Z6825,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3842,Z7612,(R Z377 u16 16)⟩,⟨Z1145,(R Z5194 u87 87),Z1145,Z1145⟩,⟨Z1988,Z6156,Z1988,Z1988⟩,⟨Z2734,Z6969,Z2734,Z2734⟩⟩,⟨⟨(R u43 Z531 43),Z4592,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1314,(R (R Z5415 u62 62) u126 126),Z1314,Z1314⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6356,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2999,Z7141,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3436,(R Z7323 u16 16),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4905 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1536,(R (R Z5766 u62 62) u126 126),Z1536,Z1536⟩,⟨(R u109 Z2326 109),Z6692,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z270,Z3637,(R Z7450 u92 92),Z270⟩,⟨(R u93 Z1076 93),(R Z5076 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,Z6018,Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z6887,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z393,Z4010,Z7667,Z393⟩,⟨Z1201,(R (R Z5245 u62 62) u126 126),Z1201,Z1201⟩,⟨Z2026,Z6206,Z2026,Z2026⟩,⟨(R u56 Z2796 56),Z7002,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4730 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1340,(R (R Z5479 u62 62) u126 126),Z1340,Z1340⟩,⟨Z2206,(R Z6410 u92 92),Z2206,Z2206⟩,⟨(R u45 Z3117 45),Z7189,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨Z161,Z3493,(R Z7349 u16 16),Z161⟩,⟨Z927,Z4944,Z927,Z927⟩,⟨(R u95 (R u93 Z1611 93) 95),(R (R Z5800 u62 62) u126 126),(R u95 (R u93 Z1611 93) 95),(R u95 (R u93 Z1611 93) 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6739,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z300,Z3684,Z7503,Z300⟩,⟨Z1107,(R (R Z5109 u78 78) u87 87),Z1107,Z1107⟩,⟨Z1885,Z6058,Z1885,Z1885⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6919 u16 16),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4152 u78 78),(R Z7734 u92 92),(R u65 Z434 65)⟩,⟨(R u56 Z1219 56),(R (R Z5325 u62 62) u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2056,(R (R Z6254 u16 16) u92 92),Z2056,Z2056⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7057 u16 16),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z618,(R Z4767 u78 78),Z618,Z618⟩,⟨(R Z1383 u31 31),(R Z5548 u87 87),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2235 107),Z6460,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3270 64),Z7218,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38227 ok38227)
