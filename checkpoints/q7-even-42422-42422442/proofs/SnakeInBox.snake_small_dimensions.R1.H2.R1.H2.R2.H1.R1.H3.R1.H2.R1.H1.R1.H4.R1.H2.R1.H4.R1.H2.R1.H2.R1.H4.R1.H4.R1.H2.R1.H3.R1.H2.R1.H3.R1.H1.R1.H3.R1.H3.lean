import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s35087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114783975) (lf 6789194527430081380360) (lf 57349)) (node (lf 88255274414891845003001860) (lf 107212585271320) (lf 129756331606096) (lf 88255274414891845003001860)) (node (lf 1564855) (lf 1008889885857579032) (lf 1564855) (lf 1564855)) (node (lf 16711884953) (lf 1144050653250650164) (lf 16711884953) (lf 16711884953))) (node (node (lf 110511187370119) (lf 3219847) (lf 8707601870102859120652) (lf 110511187370119)) (node (lf 59926672416781) (lf 136350381572148) (lf 6789194543922755797030) (lf 59926672416781)) (node (lf 57729259970569) (lf 918821190502875166) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892547) (lf 8855446071655795523656) (lf 1892547) (lf 1892547))) (node (node (lf 44531361898505) (lf 3424567) (lf 7231970431693979353102) (lf 44531361898505)) (node (lf 16174686381) (lf 123156242071648) (lf 9003056039848619868208) (lf 16174686381)) (node (lf 8707854109071898083468) (lf 1144014369366392872) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1117020816129425608) (lf 14966423564) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10330573011789929414664) (lf 3309929) (lf 97867541135396) (lf 10330573011789929414664)) (node (lf 31339772813353) (lf 9150422809263519252496) (lf 31339772813353) (lf 31339772813353)) (node (lf 696403) (lf 8265069181109560524844) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 950360688390766642) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 7158066364012550996100) (lf 136905641238745) (lf 8781496930589865377800) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 107213926793256) (lf 6567806592340562624548) (lf 26940786663461)) (node (lf 12819308721) (lf 837753101896597528) (lf 12819308721) (lf 12819308721)) (node (lf 1728715) (lf 1008906380411404342) (lf 1728715) (lf 1728715))) (node (node (lf 11476770955) (lf 3375377) (lf 9002776796880513089548) (lf 11476770955)) (node (lf 130304007577765) (lf 1116999922186387510) (lf 8781496947082539794470) (lf 130304007577765)) (node (lf 119311039013001) (lf 8855337962174994251806) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693605) (lf 8855446073854818779212) (lf 7315693605) (lf 7315693605))) (node (node (lf 114908697043081) (lf 3260741) (lf 129752305074196) (lf 114908697043081)) (node (lf 133603213631667) (lf 8855121781696298680336) (lf 9003074055346641010738) (lf 133603213631667)) (node (lf 1712209) (lf 954875276826345512) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 1062972117538930708) (lf 1941613) (lf 1941613))) (node (node (lf 1269787) (lf 3277173) (lf 129753513033766) (lf 1269787)) (node (lf 136351858475160) (lf 9371864802941729341456) (lf 136351858475160) (lf 136351858475160)) (node (lf 8117540287063797563540) (lf 9372026947921477763116) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507191877809) (lf 1062952873400983612) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 10000375941) (lf 17114816747) (lf 6936615359831718608908) (lf 10000375941)) (node (lf 31339370061833) (lf 13087244328) (lf 8707655926492527198244) (lf 31339370061833)) (node (lf 97926681115941660810297348) (lf 8855392002071987912728) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843421) (lf 9150503897146556252218) (lf 1843421) (lf 1843421))) (node (node (lf 13758472331) (lf 3440927) (lf 7674692288364302270476) (lf 13758472331)) (node (lf 11879637135) (lf 107214866972730) (lf 8707691958588081111082) (lf 11879637135)) (node (lf 15772278987) (lf 1080950780309930014) (lf 15772278987) (lf 15772278987)) (node (lf 7449944167) (lf 9372026966613175435342) (lf 7449944167) (lf 7449944167))) (node (node (lf 7748434236364146507923) (lf 3539279) (lf 8560036929110215540756) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 918813493921382416) (lf 8707800054874742849596) (lf 33538930286629)) (node (lf 62127843418129) (lf 1144046255204073512) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855504637150434525356) (lf 15839518828) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14832607381) (lf 3383707) (lf 103365904662576) (lf 14832607381)) (node (lf 105015911276715) (lf 1080943083728535568) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777863) (lf 1144016568389681204) (lf 1777863) (lf 1777863)) (node (lf 16443662515) (lf 81372987424776) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13355835527) (lf 1148555360443547838) (lf 104463000387596) (lf 13355835527)) (node (lf 1417261) (lf 94568939749420) (lf 9002839860469435924516) (lf 1417261)) (node (lf 5302198343) (lf 954849988058611742) (lf 5302198343) (lf 5302198343)) (node (lf 123709958095064) (lf 9372026955618059157562) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 87420906365063) (lf 3162411) (lf 101164599672846) (lf 87420906365063)) (node (lf 1071961176731369638) (lf 1144026468625399884) (lf 8560118009296671146032) (lf 1071961176731369638)) (node (lf 130306155323595) (lf 1144008871808172072) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500509225) (lf 1117015861212676192) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3691192343) (lf 3490139) (lf 6936804515414115024916) (lf 3691192343)) (node (lf 34638441930775) (lf 954842291477315600) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709085556937) (lf 7600896322462261133356) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192058063) (lf 1098994318561935396) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 999903581552459918) (lf 1116982327450206224) (lf 107764488110136) (lf 999903581552459918)) (node (lf 12685107373) (lf 918817891967893528) (lf 12685107373) (lf 12685107373)) (node (lf 5973385241) (lf 1117005965339246644) (lf 5973385241) (lf 5973385241)) (node (lf 136355885498580) (lf 6567779555349635563528) (lf 136355885498580) (lf 136355885498580))))) (node (node (node (node (lf 1204357) (lf 2039929) (lf 8707655911099364409352) (lf 1204357)) (node (lf 1026915284114751620) (lf 878301993499017246) (lf 134155988795496) (lf 1026915284114751620)) (node (lf 2089151) (lf 1143997876691959832) (lf 2089151) (lf 2089151)) (node (lf 680011) (lf 837769594571014198) (lf 680011) (lf 680011))) (node (node (lf 110511187435657) (lf 3285391) (lf 6567788564747913576460) (lf 110511187435657)) (node (lf 59927477723149) (lf 139648916504628) (lf 8707655927592038826022) (lf 59927477723149)) (node (lf 99135754527527676485877768) (lf 1116979577059967006) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925283) (lf 1117002667073142856) (lf 1925283) (lf 1925283))) (node (node (lf 44533509398541) (lf 3277113) (lf 8781496933888400261134) (lf 44533509398541)) (node (lf 11879686289) (lf 131954482577520) (lf 7010591508201761865778) (lf 11879686289)) (node (lf 61028197556239) (lf 1080966172666970152) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449976939) (lf 950356287794053132) (lf 7449976939) (lf 7449976939))) (node (node (lf 10330573028832560971784) (lf 3244397) (lf 107763145932836) (lf 10330573028832560971784)) (node (lf 66524279136297) (lf 7600959357463881646096) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728659) (lf 9371873825534146887724) (lf 1728659) (lf 1728659)) (node (lf 62129722695761) (lf 1004407182454145074) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 2483101701) (lf 1121531563521933528) (lf 8560172030501967134728) (lf 2483101701)) (node (lf 31339370061863) (lf 107214866432040) (lf 7674611236765148987428) (lf 31339370061863)) (node (lf 12752224440) (lf 8855337958876459368472) (lf 12752224440) (lf 12752224440)) (node (lf 1663131) (lf 9372026953419035902006) (lf 1663131) (lf 1663131))) (node (node (lf 13624270987) (lf 3227925) (lf 7010555458514021908492) (lf 13624270987)) (node (lf 130303739076749) (lf 1144021519950659638) (lf 6789194546121779052586) (lf 130303739076749)) (node (lf 7969930299079227113608) (lf 7822338308443889827870) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906709733) (lf 9372026965513663807564) (lf 15906709733) (lf 15906709733))) (node (node (lf 936845489248256140) (lf 3408201) (lf 6493992585651732906004) (lf 936845489248256140)) (node (lf 1089973376418857106) (lf 711647908646338576) (lf 8781505964177399201848) (lf 1089973376418857106)) (node (lf 44535523155985) (lf 112158508154920) (lf 44535523155985) (lf 44535523155985)) (node (lf 68726792233005) (lf 14966620196) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1269899) (lf 3375481) (lf 97867943788586) (lf 1269899)) (node (lf 33539064487979) (lf 927820696397660176) (lf 33539064487979) (lf 33539064487979)) (node (lf 729171) (lf 837769590141796404) (lf 729171) (lf 729171)) (node (lf 132506789224625) (lf 1099008066416705644) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 13221666949) (lf 1144052310303654074) (lf 6272559594774731063308) (lf 13221666949)) (node (lf 1400875) (lf 878301994438541356) (lf 6936777502612443775012) (lf 1400875)) (node (lf 112713432342661) (lf 9150593950447406153752) (lf 112713432342661) (lf 112713432342661)) (node (lf 794719) (lf 8855364999165921312826) (lf 794719) (lf 794719))) (node (node (lf 112711552868493) (lf 3178789) (lf 9002857861673805905932) (lf 112711552868493)) (node (lf 16040468623) (lf 1008916280780783688) (lf 8707718980185845383210) (lf 16040468623)) (node (lf 1679437) (lf 1144001175227432990) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 8855446078252865290324) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980840614172431630340) (lf 3424597) (lf 8707628896098669903892) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 1080943082922639376) (lf 8781695117560772362300) (lf 64325255864357)) (node (lf 62128917192721) (lf 918828887084269612) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 950356289404665892) (lf 1957999) (lf 1957999))) (node (node (lf 120958896783508) (lf 878288798419763216) (lf 127555160834096) (lf 120958896783508)) (node (lf 7010609527555859234970) (lf 1143993478646038544) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023635) (lf 1080973869248479284) (lf 2023635) (lf 2023635)) (node (lf 2007157) (lf 93467615510536) (lf 2007157) (lf 2007157)))) (node (node (node (lf 40133315338247) (lf 8523849849) (lf 129751768203276) (lf 40133315338247)) (node (lf 59926672416811) (lf 107214597963828) (lf 8560136017098110894116) (lf 59926672416811)) (node (lf 13490512007) (lf 1144001175226744862) (lf 13490512007) (lf 13490512007)) (node (lf 876645) (lf 7600977402648716738632) (lf 876645) (lf 876645))) (node (node (lf 13892722831) (lf 3178801) (lf 127552879132686) (lf 13892722831)) (node (lf 1071961176328683662) (lf 1117005970372755534) (lf 7231970450385677025328) (lf 1071961176328683662)) (node (lf 130306155323589) (lf 113254932578344) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205487591464) (lf 9372063014101892137072) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10671562903) (lf 3408225) (lf 9002839851673342902292) (lf 10671562903)) (node (lf 93696104730989123407757334) (lf 79173159125008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556881) (lf 837764097012875308) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194319) (lf 950362886608748582) (lf 16175194319) (lf 16175194319))) (node (node (lf 319523) (lf 1144021517400522768) (lf 104466221613116) (lf 319523)) (node (lf 1564735) (lf 1080947480969150488) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 1080980466318344244) (lf 8120901705) (lf 8120901705)) (node (lf 2023543) (lf 8707601867903835865096) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1204359) (lf 8121131113) (lf 6936804508817045258248) (lf 1204359)) (node (lf 56628540137479) (lf 954870333990141982) (lf 6567788577942053109796) (lf 56628540137479)) (node (lf 140200551866551) (lf 9371765728147973521432) (lf 140200551866551) (lf 140200551866551)) (node (lf 104576584825608356753915930) (lf 9150503894947532996662) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 900803497552822404) (lf 3547567) (lf 8707610877302113878028) (lf 900803497552822404)) (node (lf 103915460059301) (lf 900827140072210486) (lf 6936804525309719674918) (lf 103915460059301)) (node (lf 128107132035271) (lf 8264961087021922041886) (lf 128107132035271) (lf 128107132035271)) (node (lf 8929278100447367282850) (lf 8265069198701746569292) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10035389090457605750792) (lf 3178813) (lf 91269397528596) (lf 10035389090457605750792)) (node (lf 1466419) (lf 139651063988348) (lf 7010609522600271380530) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 918844280247222312) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 1004406080392364044) (lf 16846266603) (lf 16846266603))) (node (node (lf 119307280490633) (lf 3211631) (lf 130852890460196) (lf 119307280490633)) (node (lf 66524279119897) (lf 9150485859658302554128) (lf 66524279119897) (lf 66524279119897)) (node (lf 102762089264516544363790356) (lf 954857687324721196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584161873) (lf 1044957721445335096) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 4630618117) (lf 1121531562716496056) (lf 8707800026287440527368) (lf 4630618117)) (node (lf 57728185999399) (lf 116561319460904) (lf 9002776810074652622884) (lf 57728185999399)) (node (lf 565315) (lf 7822338305145354944536) (lf 565315) (lf 565315)) (node (lf 6510321749) (lf 7527172404258653405242) (lf 6510321749) (lf 6510321749))) (node (node (lf 1155085) (lf 3375385) (lf 9002803818478277361676) (lf 1155085)) (node (lf 8707709976289488486540) (lf 954870335869190202) (lf 7674638261661448142890) (lf 8707709976289488486540)) (node (lf 8560262142083443753096) (lf 927828392979054622) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443613413) (lf 8855392031758801862734) (lf 16443613413) (lf 16443613413))) (node (node (lf 1543675923) (lf 3391821) (lf 7010501419716539875348) (lf 1543675923)) (node (lf 31339638579221) (lf 7822131135164449013776) (lf 8560145037491505184828) (lf 31339638579221)) (node (lf 62128917192783) (lf 1117009263874179112) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016824868412175078228012) (lf 14966718512) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12550660251) (lf 3187075) (lf 107763548586026) (lf 12550660251)) (node (lf 94905178124558541550600218) (lf 9150539902853831098384) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 729111) (lf 1116992771199516724) (lf 729111) (lf 729111)) (node (lf 1085498367650955440) (lf 6493884492663606050824) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 2617319431) (lf 68727329366077) (lf 8559955859918876213260) (lf 2617319431)) (node (lf 10994736873683535806474) (lf 918841537910636588) (lf 8707664933691781955620) (lf 10994736873683535806474)) (node (lf 117111747289221) (lf 1080947481775046680) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843423) (lf 9150539925943575281722) (lf 1843423) (lf 1843423))) (node (node (lf 7527046280383705464964) (lf 3309861) (lf 9002893890470824935436) (lf 7527046280383705464964)) (node (lf 12819193999) (lf 1144024269602144328) (lf 9003074050948594499626) (lf 12819193999)) (node (lf 59929625468997) (lf 900814488306286632) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781927) (lf 1080980467123880020) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108257235091) (lf 3359063) (lf 8707655917696434176020) (lf 117108257235091)) (node (lf 64325524299797) (lf 7527046280379342618640) (lf 8707800059272789360708) (lf 64325524299797)) (node (lf 132505178595533) (lf 94566321913900) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503584177088541573222) (lf 950360687451242532) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1302559) (lf 878304191582781456) (lf 101167015591986) (lf 1302559)) (node (lf 9224218816401005428890) (lf 7379409281792660979736) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2023623) (lf 954875276826345524) (lf 2023623) (lf 2023623)) (node (lf 68727329169461) (lf 107761266884616) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 40133852274697) (lf 8523817057) (lf 6272631652368769122316) (lf 40133852274697)) (node (lf 33538124898317) (lf 112163272884276) (lf 8707718976887310499876) (lf 33538124898317)) (node (lf 8486430125394151096454) (lf 7527046288075924013086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 106994141370981130044981282) (lf 7822347338732888768584) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13892706439) (lf 3162419) (lf 6567779558648170446862) (lf 13892706439)) (node (lf 62125695672337) (lf 1080980471888609364) (lf 8781496952580097933360) (lf 62125695672337)) (node (lf 130306155323533) (lf 136347495333928) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835915977) (lf 1004392885984198664) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12282159251) (lf 3514795) (lf 8707709960891962720276) (lf 12282159251)) (node (lf 135802102669479) (lf 8264961079325340647440) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178546321) (lf 9150485875051465343020) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718415) (lf 1004406082405629994) (lf 17114718415) (lf 17114718415))) (node (node (lf 1368227) (lf 900827138058944536) (lf 129754989428796) (lf 1368227)) (node (lf 69823216672799) (lf 7600833261072361553944) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564368585) (lf 1080987063388209204) (lf 14564368585) (lf 14564368585)) (node (lf 8523800631) (lf 6936723444023752441864) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1335435) (lf 113643491687329514818043960) (lf 7231970428395444469768) (lf 1335435)) (node (lf 10847144912192639614982) (lf 89620801880094) (lf 8560036937906308562980) (lf 10847144912192639614982)) (node (lf 17114325175) (lf 7822257240352062128152) (lf 17114325175) (lf 17114325175)) (node (lf 1810587) (lf 8855392018564662329398) (lf 1810587) (lf 1810587))) (node (node (lf 2885787659) (lf 3244301) (lf 6936741460621285212172) (lf 2885787659)) (node (lf 130304812884139) (lf 1008906383028650038) (lf 7231970444888118886438) (lf 130304812884139)) (node (lf 114912455598217) (lf 7527109338470707314718) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258181) (lf 8855392030659290234956) (lf 7047258181) (lf 7047258181))) (node (node (lf 114908697059469) (lf 3547567) (lf 101165002326036) (lf 114908697059469)) (node (lf 32439284424723) (lf 7526956208386795044880) (lf 8560145031993947045938) (lf 32439284424723)) (node (lf 8191291231262545068174) (lf 1080973869248479272) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943819) (lf 1004406080526581774) (lf 16040943819) (lf 16040943819))) (node (node (lf 972878684850667668) (lf 3342703) (lf 97867675353126) (lf 972878684850667668)) (node (lf 12416639129) (lf 8265060158517142978576) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771093) (lf 1008900882853265452) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107217) (lf 1044951124644003900) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 9463472261) (lf 8389615675) (lf 9003056017858387312648) (lf 9463472261)) (node (lf 57727649128485) (lf 131954482479144) (lf 7010555471708161441828) (lf 57727649128485)) (node (lf 1613893) (lf 9371864807339775852568) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 900822188377571386) (lf 8389369941) (lf 8389369941))) (node (node (lf 9887797121270128132100) (lf 3490073) (lf 8560117989505461846028) (lf 9887797121270128132100)) (node (lf 12819243179) (lf 1080971125435793466) (lf 6789203553321033809962) (lf 12819243179)) (node (lf 5302214667) (lf 8855446048566051340318) (lf 5302214667) (lf 5302214667)) (node (lf 16443547813) (lf 8855446074954330406990) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403094675) (lf 3359055) (lf 8707601874500905631764) (lf 10403094675)) (node (lf 64325524299827) (lf 774698303698042896) (lf 8707746011679214305340) (lf 64325524299827)) (node (lf 62127843418185) (lf 123153624596520) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823917) (lf 14966816828) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12684845205) (lf 3416479) (lf 130853293113386) (lf 12684845205)) (node (lf 103916399648939) (lf 9150593946049359642640) (lf 103916399648939) (lf 103916399648939)) (node (lf 581655) (lf 1008908577555300404) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 78074452492296) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11208302727) (lf 8523735103) (lf 93467883945996) (lf 11208302727)) (node (lf 12550758539) (lf 1008913530458210348) (lf 7010591500505180471332) (lf 12550758539)) (node (lf 8412634141899923931268) (lf 1143997876692549656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 1008908579434659898) (lf 1843297) (lf 1843297))) (node (node (lf 9961593089371192508422) (lf 3227943) (lf 6936642382528994508814) (lf 9961593089371192508422)) (node (lf 16040583335) (lf 1008918479804039244) (lf 8707664940288851722288) (lf 16040583335)) (node (lf 100344237589254090412032012) (lf 1008900880973791272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500755017) (lf 1144030862041382996) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14295408773) (lf 3539287) (lf 7010564470111323176980) (lf 14295408773)) (node (lf 1499191) (lf 774698309066784784) (lf 9003074085033454960744) (lf 1499191)) (node (lf 114912858284177) (lf 9150404810258172526636) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735787) (lf 855774094724415524) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10551960982613777367054) (lf 1008913528579162128) (lf 129754318340146) (lf 10551960982613777367054)) (node (lf 68723570860077) (lf 774702701744554008) (lf 68723570860077) (lf 68723570860077)) (node (lf 1777753) (lf 112158508154932) (lf 1777753) (lf 1777753)) (node (lf 136905641320661) (lf 134149546344456) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 79791760605864921497911300) (lf 8389533793) (lf 6936714439023520940044) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 123156241842228) (lf 9003056033251550101540) (lf 26941055082509)) (node (lf 57729259986953) (lf 9150359766565317345310) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876163) (lf 9371873840927309676616) (lf 1876163) (lf 1876163))) (node (node (lf 9346855575561) (lf 3506485) (lf 6936741461720796839950) (lf 9346855575561)) (node (lf 1369155862660481040) (lf 1080987066810892384) (lf 8707746005082144538672) (lf 1369155862660481040)) (node (lf 8117504253868195217548) (lf 954863182198259752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803273) (lf 936823494854443016) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 6715326495144419672198) (lf 3309923) (lf 9003074038853966594068) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 7379535378184181071888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855378520966094717072) (lf 8855355984270085161004) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584211053) (lf 1004406082808283184) (lf 7584211053) (lf 7584211053))) (node (node (lf 29140078370853) (lf 1080953530968047640) (lf 114362363281476) (lf 29140078370853)) (node (lf 12819325111) (lf 774702707113295896) (lf 12819325111) (lf 12819325111)) (node (lf 16711950553) (lf 1117024657037197364) (lf 16711950553) (lf 16711950553)) (node (lf 16712130791) (lf 7674611221371986198536) (lf 16712130791) (lf 16712130791)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17114783927) (lf 6936768480020026228744) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 1144021517937393688) (lf 130855843250256) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 1080947480969248792) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 139646433460276) (lf 778333) (lf 778333))) (node (node (lf 84122371432581) (lf 3227907) (lf 8781388846397831544844) (lf 84122371432581)) (node (lf 33538124849165) (lf 136352529055796) (lf 6936768496512700645414) (lf 33538124849165)) (node (lf 57729796874249) (lf 954849988058710046) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892515) (lf 9150666034429723279432) (lf 1892515) (lf 1892515))) (node (node (lf 44533509398543) (lf 3506487) (lf 7674692289463813898254) (lf 44533509398543)) (node (lf 1450129) (lf 123158389555296) (lf 8781713125362212110384) (lf 1450129)) (node (lf 1695823) (lf 900822184887795752) (lf 1695823) (lf 1695823)) (node (lf 1117024664621465800) (lf 950349690724188172) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10330573028832560988180) (lf 3342697) (lf 101166076067876) (lf 10330573028832560988180)) (node (lf 31339772813337) (lf 837748703850086416) (lf 31339772813337) (lf 31339772813337)) (node (lf 1745107) (lf 8855364991469339918380) (lf 1745107) (lf 1745107)) (node (lf 7584211025) (lf 1004403883919212594) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 1089541) (lf 136905641238713) (lf 9002857859474782650376) (lf 1089541)) (node (lf 31338833174565) (lf 13086654504) (lf 6789167521225479897124) (lf 31338833174565)) (node (lf 12685090993) (lf 9371783742546483036184) (lf 12685090993) (lf 12685090993)) (node (lf 2056403) (lf 9371954895824997842998) (lf 2056403) (lf 2056403))) (node (node (lf 13624254603) (lf 3457297) (lf 6567833600744187363340) (lf 13624254603)) (node (lf 130304007577741) (lf 100066497888310) (lf 8707908129171172032550) (lf 130304007577741)) (node (lf 128107132035209) (lf 9150485867354883948574) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564549) (lf 1008918475039309900) (lf 7852564549) (lf 7852564549))) (node (node (lf 114910844559501) (lf 3293509) (lf 134150351650836) (lf 114910844559501)) (node (lf 837769598262853778) (lf 9150269686876188377104) (lf 8560136028093227171896) (lf 837769598262853778)) (node (lf 44535523156041) (lf 1008918473160097832) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930637) (lf 11006533668) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3959676955) (lf 3309941) (lf 130853024677926) (lf 3959676955)) (node (lf 1531963) (lf 8265069165716397735952) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406036) (lf 1116987273910353964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 1062972120223285308) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 11074117765) (lf 17114816699) (lf 8707502790911056789516) (lf 11074117765)) (node (lf 57728186064937) (lf 139648916504616) (lf 8781442902787499622436) (lf 57728186064937)) (node (lf 97926681115943859833552900) (lf 9150539907251877609496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14832804045) (lf 918836586887086138) (lf 14832804045) (lf 14832804045))) (node (node (lf 9731940485) (lf 3473695) (lf 8560136003903971360780) (lf 9731940485)) (node (lf 16040468647) (lf 1144021520219095098) (lf 7674692304856976687146) (lf 16040468647)) (node (lf 13893197963) (lf 9372026940224896368670) (lf 13893197963) (lf 13893197963)) (node (lf 7047274535) (lf 1117005965608026190) (lf 7047274535) (lf 7047274535))) (node (node (lf 1220629) (lf 3244369) (lf 6494019607249497178132) (lf 1220629)) (node (lf 33538930286613) (lf 927820693310341136) (lf 8781587031169715273788) (lf 33538930286613)) (node (lf 62128917192777) (lf 136347764326440) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994218401956012) (lf 16376389748) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14832607373) (lf 3408255) (lf 104465416306736) (lf 14832607373)) (node (lf 105015911211163) (lf 9372026932528314974224) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023641) (lf 918844280247222324) (lf 2023641) (lf 2023641)) (node (lf 16577880243) (lf 7674512142180183867400) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11208417415) (lf 1148555359906676926) (lf 107761535320076) (lf 11208417415)) (node (lf 26941055131685) (lf 107213927448620) (lf 7010609514903689986084) (lf 26941055131685)) (node (lf 6912794631) (lf 1008893184392364062) (lf 6912794631) (lf 6912794631)) (node (lf 123709958095056) (lf 1116994970491748410) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9731956871) (lf 3195179) (lf 103363622961166) (lf 9731956871)) (node (lf 1071953479747289230) (lf 954876383787122766) (lf 8707691961886615994416) (lf 1071953479747289230)) (node (lf 114912724082829) (lf 102258474123304) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751488355205487820872) (lf 9372063005305799114848) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3691241495) (lf 3539291) (lf 7010591491709087449108) (lf 3691241495)) (node (lf 34638307680295) (lf 1008885487811067920) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178579145) (lf 8264979109117012951084) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 1099000915631702052) (lf 16175194343) (lf 16175194343))) (node (node (lf 999903581552427150) (lf 1116999919636250640) (lf 127555697705016) (lf 999903581552427150)) (node (lf 1548475) (lf 927825091356852248) (lf 1548475) (lf 1548475)) (node (lf 6510288969) (lf 113258019799092) (lf 6510288969) (lf 6510288969)) (node (lf 1117027414004498644) (lf 6789140484234552836104) (lf 1117027414004498644) (lf 1117027414004498644))))) (node (node (node (node (lf 1335429) (lf 8121147509) (lf 6936777487219280986120) (lf 1335429)) (node (lf 125355399856260) (lf 878304192522305566) (lf 130857722298476) (lf 125355399856260)) (node (lf 17114325151) (lf 8855256894083166552088) (lf 17114325151) (lf 17114325151)) (node (lf 679963) (lf 8855337975369133785142) (lf 679963) (lf 679963))) (node (node (lf 684626317392527492) (lf 3293443) (lf 6789149493632830849036) (lf 684626317392527492)) (node (lf 97318390292645) (lf 139651063988276) (lf 6936777503711955402790) (lf 97318390292645)) (node (lf 99135754527527676485861384) (lf 86869740519454) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990851) (lf 9372062992111659581512) (lf 1990851) (lf 1990851))) (node (node (lf 44533509398537) (lf 3359035) (lf 9002857862773317533710) (lf 44533509398537)) (node (lf 16174686381) (lf 1144046259834699888) (lf 7674674294856513683506) (lf 16174686381)) (node (lf 61028197523471) (lf 1116994970222805032) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315742763) (lf 1004399483322499084) (lf 7315742763) (lf 7315742763))) (node (node (lf 84122774184073) (lf 3309933) (lf 114360215797796) (lf 84122774184073)) (node (lf 66524279136281) (lf 7822320286348798918672) (lf 66524279136281) (lf 66524279136281)) (node (lf 1744981) (lf 8265096202707324796972) (lf 1744981) (lf 1744981)) (node (lf 62129722695729) (lf 1062972119552196658) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 4630585349) (lf 1121531563521933496) (lf 8707745983091911983112) (lf 4630585349)) (node (lf 26940786663433) (lf 109964249595944) (lf 8560054952304818077732) (lf 26940786663433)) (node (lf 12752224432) (lf 9150485864056349065240) (lf 12752224432) (lf 12752224432)) (node (lf 2056347) (lf 1116992771468492854) (lf 2056347) (lf 2056347))) (node (node (lf 11476885643) (lf 3277077) (lf 7231916387398939181068) (lf 11476885643)) (node (lf 6936768500368374268044) (lf 900827140340645946) (lf 6936768498711723900970) (lf 6936768500368374268044)) (node (lf 8560226109437932765320) (lf 9150503881753393463326) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443580645) (lf 1117004866096398412) (lf 16443580645) (lf 16443580645))) (node (node (lf 936845489248256136) (lf 3424585) (lf 6567779561946705330196) (lf 936845489248256136)) (node (lf 8929061901273685835922) (lf 711647909451644944) (lf 8560172056890246201400) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 1144026463994478632) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824881924623630630988) (lf 14161362986) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1532059) (lf 3408249) (lf 101166478721066) (lf 1532059)) (node (lf 34638576115755) (lf 9371873810140984098832) (lf 34638576115755) (lf 34638576115755)) (node (lf 778329) (lf 927841584031383604) (lf 778329) (lf 778329)) (node (lf 1085498367919587504) (lf 76974940848136) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 13221798021) (lf 8389566573) (lf 6493920523659648335884) (lf 13221798021)) (node (lf 58827831877675) (lf 878304193461829676) (lf 7010564478907416199204) (lf 58827831877675)) (node (lf 125908377215173) (lf 1008889887736987672) (lf 125908377215173) (lf 125908377215173)) (node (lf 778319) (lf 927843786141843514) (lf 778319) (lf 778319))) (node (node (lf 11610988677) (lf 3195173) (lf 8707718963693170966540) (lf 11610988677)) (node (lf 12819194023) (lf 1080973874818842696) (lf 8707746001783609655338) (lf 12819194023)) (node (lf 59928551710789) (lf 94561490010152) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 9150593983432754987092) (lf 15638257863) (lf 15638257863))) (node (node (lf 10182981059645083369476) (lf 3473749) (lf 6567833605142233874452) (lf 10182981059645083369476)) (node (lf 64325255864341) (lf 1116971880478474256) (lf 9003056046445689634876) (lf 64325255864341)) (node (lf 101553901283135817486237712) (lf 1008900880973856812) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826572574799) (lf 1004399484933111844) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 120958896783500) (lf 89619861766160) (lf 129754184122416) (lf 120958896783500)) (node (lf 9224227824150620029098) (lf 711652306692849688) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728663) (lf 1117002666804314164) (lf 1728663) (lf 1728663)) (node (lf 68727597867093) (lf 96766150443016) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 40133852209159) (lf 8523849841) (lf 130851279847436) (lf 40133852209159)) (node (lf 33538124898341) (lf 102265520603188) (lf 8707709969688055742500) (lf 33538124898341)) (node (lf 15503843527) (lf 774706000816341022) (lf 15503843527) (lf 15503843527)) (node (lf 827427) (lf 7822338331533634011208) (lf 827427) (lf 827427))) (node (node (lf 10671480971) (lf 3211569) (lf 129751902421006) (lf 10671480971)) (node (lf 1450033) (lf 113262784905294) (lf 7674692308155511570480) (lf 1450033)) (node (lf 114912724033677) (lf 116553870114856) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751488355205353373736) (lf 1144046255204171888) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10268893319) (lf 3440993) (lf 7231970434992514236436) (lf 10268893319)) (node (lf 105015777091763) (lf 1143993478645448720) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178579089) (lf 9371783753541599313964) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718443) (lf 1004406082137194534) (lf 17114718443) (lf 17114718443))) (node (node (lf 352291) (lf 878288798956634136) (lf 107764756545596) (lf 352291)) (node (lf 34638576148511) (lf 1116976278524985368) (lf 34638576148511) (lf 34638576148511)) (node (lf 5973286937) (lf 1117009263874179124) (lf 5973286937) (lf 5973286937)) (node (lf 8523817079) (lf 9002749773083725561864) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 1335431) (lf 8121131065) (lf 7674674271766769500168) (lf 1335431)) (node (lf 10847144912192706764834) (lf 1008913529518686238) (lf 6789149506826970382372) (lf 10847144912192706764834)) (node (lf 12819325087) (lf 7379535382582227583000) (lf 12819325087) (lf 12819325087)) (node (lf 1810643) (lf 9371864823832450269238) (lf 1810643) (lf 1810643))) (node (node (lf 900803498022609030) (lf 3293449) (lf 6494019602851450667020) (lf 900803498022609030)) (node (lf 95119232770189) (lf 918841538581725238) (lf 7674674288259443916838) (lf 95119232770189)) (node (lf 114912455614601) (lf 8855256897381701435422) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876069) (lf 8855365009061525962828) (lf 1876069) (lf 1876069))) (node (node (lf 10035389090457605734408) (lf 3244349) (lf 93468420816916) (lf 10035389090457605734408)) (node (lf 32439284441139) (lf 684626310882066448) (lf 8560136024794692288562) (lf 32439284441139)) (node (lf 100949364644900102929432590) (lf 927851479636181032) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 9530138638) (lf 15906726091) (lf 15906726091))) (node (node (lf 119309428007049) (lf 3244399) (lf 134151425392676) (lf 119309428007049)) (node (lf 66524279021593) (lf 900799098633388048) (lf 66524279021593) (lf 66524279021593)) (node (lf 102762974726248130400632852) (lf 9371900847131911159852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584161841) (lf 1062972119954849848) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 2483200005) (lf 1121530463204868280) (lf 8781587002582412951560) (lf 2483200005)) (node (lf 57727112241161) (lf 123156241842216) (lf 6567833613938326896676) (lf 57727112241161)) (node (lf 1614019) (lf 8855355973274968883224) (lf 1614019) (lf 1614019)) (node (lf 6510321741) (lf 7600959380553625829434) (lf 6510321741) (lf 6510321741))) (node (node (lf 42334217674763) (lf 3408153) (lf 8560090967907697573900) (lf 42334217674763)) (node (lf 8707709974640019669132) (lf 1008908582051905594) (lf 8560081977201117233194) (lf 8707709974640019669132)) (node (lf 1663051) (lf 8855392005370522796062) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 9150539936938691559502) (lf 15906676933) (lf 15906676933))) (node (node (lf 1812111379) (lf 3440973) (lf 7231862348601457147924) (lf 1812111379)) (node (lf 64325255864371) (lf 8855148803294062952464) (lf 8707718990081450033212) (lf 64325255864371)) (node (lf 53331750412305) (lf 116556554731560) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057873101) (lf 14161428530) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12550627475) (lf 3219847) (lf 114360618450986) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 954842294161932304) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 680007) (lf 100063880069172) (lf 680007) (lf 680007)) (node (lf 1085497268139327664) (lf 6936606350433440595976) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 2617368583) (lf 114852565098911132447113276) (lf 8707529812508821061644) (lf 2617368583)) (node (lf 90068884532266470469812234) (lf 927848737165393964) (lf 8781451909986754379812) (lf 90068884532266470469812234)) (node (lf 125907840311429) (lf 9372026936926361485336) (lf 125907840311429) (lf 125907840311429)) (node (lf 1827023) (lf 9371900854828492554298) (lf 1827023) (lf 1827023))) (node (node (lf 1171471) (lf 3326245) (lf 8707908114877520871436) (lf 1171471)) (node (lf 16040583339) (lf 927853686511222860) (lf 6789203556619568693296) (lf 16040583339)) (node (lf 51132458639373) (lf 918828887084204072) (lf 51132458639373) (lf 51132458639373)) (node (lf 15503777959) (lf 9372026969911710318676) (lf 15503777959) (lf 15503777959))) (node (node (lf 14295408787) (lf 3408215) (lf 9002803822876323872788) (lf 14295408787)) (node (lf 64324987297813) (lf 8264916043329066860560) (lf 8707908145663846449220) (lf 64324987297813)) (node (lf 114912858316945) (lf 1144008871808237612) (lf 114912858316945) (lf 114912858316945)) (node (lf 13503521126143666995278) (lf 1004403882979688484) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10551960965571011592206) (lf 900827137522073616) (lf 103366038880306) (lf 10551960965571011592206)) (node (lf 1548349) (lf 8855148807692109463576) (lf 1548349) (lf 1548349)) (node (lf 1630359) (lf 1008918473160097844) (lf 1630359) (lf 1630359)) (node (lf 112434528969722038816768052) (lf 114358336749576) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 40134926016521) (lf 8523751521) (lf 6493992581253686394892) (lf 40134926016521)) (node (lf 59927477723179) (lf 113260637044788) (lf 8781505953182282924068) (lf 59927477723179)) (node (lf 1646665) (lf 7822194193255813709854) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 8855365006862502707272) (lf 1892581) (lf 1892581))) (node (node (lf 13892837519) (lf 3227955) (lf 6936714440123032567822) (lf 13892837519)) (node (lf 62125695639569) (lf 1117009268907638868) (lf 9002857881465015205936) (lf 62125695639569)) (node (lf 130305886822541) (lf 8321925160) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803301) (lf 1004399483054063624) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10671546503) (lf 3539297) (lf 9002857866071852417044) (lf 10671546503)) (node (lf 7010591510958326464662) (lf 8855256889685120040976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132506252353681) (lf 900814491796176940) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762366017742) (lf 1004400585250062384) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1400995) (lf 918841536568459288) (lf 130854501072956) (lf 1400995)) (node (lf 1432213954964701238) (lf 8264916047727113371672) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 16711885013) (lf 1117015860944044084) (lf 16711885013) (lf 16711885013)) (node (lf 7986798647) (lf 7674593206973476683784) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1597579) (lf 136905775554793) (lf 7674692286165279014920) (lf 1597579)) (node (lf 15503646887) (lf 107212987924510) (lf 8707610890496253411364) (lf 15503646887)) (node (lf 17114325151) (lf 8264979098121896673304) (lf 17114325151) (lf 17114325151)) (node (lf 1827019) (lf 9150539923744552026166) (lf 1827019) (lf 1827019))) (node (node (lf 2885804043) (lf 3293453) (lf 7010528436916257636364) (lf 2885804043)) (node (lf 130303739125901) (lf 1008913531129298998) (lf 7674692302657953431590) (lf 130303739125901)) (node (lf 128107668906181) (lf 8264979101420431556638) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258149) (lf 9150539935839179931724) (lf 7047258149) (lf 7047258149))) (node (node (lf 97316511015049) (lf 3178821) (lf 103364025614356) (lf 97316511015049)) (node (lf 92484965266054652776169490) (lf 7600743184681767469072) (lf 8707718984583891894322) (lf 92484965266054652776169490)) (node (lf 8781650092566125297806) (lf 1117002666804314152) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943787) (lf 14161182740) (lf 16040943787) (lf 16040943787))) (node (node (lf 7969822186296669536392) (lf 3482023) (lf 103365233573926) (lf 7969822186296669536392)) (node (lf 16711622839) (lf 8855355968876922372112) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206549) (lf 9371954890327439704108) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192107185) (lf 1044957721713770556) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 10000343173) (lf 8523833459) (lf 9003074032256896827400) (lf 10000343173)) (node (lf 31338833158153) (lf 136350381572136) (lf 7231916400593078714404) (lf 31338833158153)) (node (lf 46734412161093) (lf 8855364980474223640600) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369933) (lf 7822338323837052616762) (lf 8389369933) (lf 8389369933))) (node (node (lf 9887797121270329483268) (lf 3522841) (lf 8707691942095406694412) (lf 9887797121270329483268)) (node (lf 11879669903) (lf 1116994973108994106) (lf 8707664936990316838954) (lf 11879669903)) (node (lf 13893214411) (lf 1008893186271871006) (lf 13893214411) (lf 13893214411)) (node (lf 15369543845) (lf 1008919574550937678) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013707411) (lf 3408207) (lf 9002749779680795328532) (lf 12013707411)) (node (lf 29140480991253) (lf 79168327188496) (lf 8781532987974186729532) (lf 29140480991253)) (node (lf 44535388905489) (lf 1144037459110920232) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057627309) (lf 12751364158) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12684845197) (lf 3441021) (lf 134151828045866) (lf 12684845197)) (node (lf 138001394393267) (lf 1008885489690476560) (lf 138001394393267) (lf 138001394393267)) (node (lf 103367511432038938879508502) (lf 1080966172666970164) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 111830139851395719213236274) (lf 6936615357632695353352) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 13355786375) (lf 69826975227967) (lf 96766418878476) (lf 13355786375)) (node (lf 15772115115) (lf 1080958479508570156) (lf 7674674287159932289060) (lf 15772115115)) (node (lf 8412670170696942895236) (lf 774706000279437342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517712) (lf 9371954898024021098554) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 87420906365067) (lf 3260711) (lf 90169483231246) (lf 87420906365067)) (node (lf 16040386703) (lf 1080976073842098252) (lf 9002812845468741419056) (lf 16040386703)) (node (lf 100344827885064449117683724) (lf 1080958476085461032) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66528037642313) (lf 9150666047623862812768) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 954846693886673028) (lf 3359067) (lf 7674647256766074994708) (lf 954846693886673028)) (node (lf 34638441930803) (lf 9371720687753653223440) (lf 34638441930803) (lf 34638441930803)) (node (lf 132506252353743) (lf 819749698503360556) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090831) (lf 1044957720103157796) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 86441664369572064459407374) (lf 1080943082922598416) (lf 134152364916786) (lf 86441664369572064459407374)) (node (lf 68723570810925) (lf 83566373699608) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510288981) (lf 1144026463994478644) (lf 6510288981) (lf 6510288981)) (node (lf 136905641205973) (lf 6125057697579801018376) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 79791760605869319544422404) (lf 8121098337) (lf 7010501415318493364236) (lf 79791760605869319544422404)) (node (lf 59926672416805) (lf 123158389325876) (lf 8781713118765142343716) (lf 59926672416805)) (node (lf 57729796874309) (lf 774706005648179230) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876131) (lf 8855392028460266979400) (lf 1876131) (lf 1876131))) (node (node (lf 26939175854093) (lf 3522869) (lf 6936768483318561112078) (lf 26939175854093)) (node (lf 1369155862660448272) (lf 1080987068958376032) (lf 9002893910262034235440) (lf 1369155862660448272)) (node (lf 8707800064226900869260) (lf 1008906378532012072) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579048063176) (lf 936823495659749384) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1253401) (lf 3178857) (lf 91270471270436) (lf 1253401)) (node (lf 9076653869361651826838) (lf 7822257235954015617040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8855446076609906966672) (lf 9150503889449974857772) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946257) (lf 1044957720908464176) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29140078338053) (lf 1080971123154092056) (lf 127556503011396) (lf 29140078338053)) (node (lf 1564859) (lf 9371720692151699734552) (lf 1564859) (lf 1564859)) (node (lf 15101272217) (lf 131949717749812) (lf 15101272217) (lf 15101272217)) (node (lf 16712130743) (lf 8560054936911655288840) (lf 16712130743) (lf 16712130743)))))) (node (node (node (node (node (lf 1106053) (lf 16577781943) (lf 7674638242969750470664) (lf 1106053)) (node (lf 94569074278532) (lf 878296495940796446) (lf 129757942218856) (lf 94569074278532)) (node (lf 17114325175) (lf 1116976278525083672) (lf 17114325175) (lf 17114325175)) (node (lf 761931) (lf 8264979114614571089974) (lf 761931) (lf 761931))) (node (node (lf 110510650499205) (lf 3252619) (lf 9002749775282748817420) (lf 110510650499205)) (node (lf 59927477723173) (lf 10939760692) (lf 7674638259462424887334) (lf 59927477723173)) (node (lf 99135754527527676485877828) (lf 1008893184392462366) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990891) (lf 1080973870054113352) (lf 1990891) (lf 1990891))) (node (node (lf 26939175837705) (lf 3522871) (lf 8560136005003482988558) (lf 26939175837705)) (node (lf 1974449) (lf 1144037463741677664) (lf 9003074054247129382960) (lf 1974449)) (node (lf 44535523139599) (lf 954865381221548072) (lf 44535523139599) (lf 44535523139599)) (node (lf 1117024664621449416) (lf 1004392886252634124) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 84628054252196339615170568) (lf 3178861) (lf 103365099356196) (lf 84628054252196339615170568)) (node (lf 66524279136309) (lf 9371783738148436525072) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728707) (lf 9150512896649229615148) (lf 1728707) (lf 1728707)) (node (lf 7584210993) (lf 1004406082942500914) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 872488965) (lf 136905641107641) (lf 7674701293364533772296) (lf 872488965)) (node (lf 22542605918217) (lf 107214597963816) (lf 6936741473815424745508) (lf 22542605918217)) (node (lf 104466222612656) (lf 7600959361861928157208) (lf 104466222612656) (lf 104466222612656)) (node (lf 1728667) (lf 9150666024534118629430) (lf 1728667) (lf 1728667))) (node (node (lf 10403045515) (lf 3522833) (lf 6789194529629104635916) (lf 10403045515)) (node (lf 103915460010125) (lf 107214598537270) (lf 9003056034351061729318) (lf 103915460010125)) (node (lf 128107668906121) (lf 900806795214782494) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852564517) (lf 9150666036628746534988) (lf 7852564517) (lf 7852564517))) (node (node (lf 792713258540826760) (lf 3342661) (lf 6125057704176870785044) (lf 792713258540826760)) (node (lf 1089973376620322978) (lf 684626316519211024) (lf 8707709980683172020280) (lf 1089973376620322978)) (node (lf 53331750412365) (lf 1080976068271767592) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930605) (lf 14161313828) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1302683) (lf 3342709) (lf 134151559610406) (lf 1302683)) (node (lf 34638710399027) (lf 8855364976076177129488) (lf 34638710399027) (lf 34638710399027)) (node (lf 9002984002601856041108) (lf 9372062976718496792620) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856689) (lf 1098994320172548156) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 13221601413) (lf 16846315707) (lf 81373255860236) (lf 13221601413)) (node (lf 57727649128457) (lf 139651063988264) (lf 9002803831672416895012) (lf 57727649128457)) (node (lf 117111747322053) (lf 954846692208443416) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810645) (lf 9371864826031473524794) (lf 1810645) (lf 1810645))) (node (node (lf 11611021453) (lf 3490079) (lf 8707709956493916209164) (lf 11611021453)) (node (lf 12819243151) (lf 918844288233209928) (lf 8560136020396645777450) (lf 12819243151)) (node (lf 15772246155) (lf 1116979577328959518) (lf 15772246155) (lf 15772246155)) (node (lf 7449927719) (lf 9372062995410194464846) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801155093) (lf 3375445) (lf 6567806583544469602324) (lf 46732801155093)) (node (lf 64325524332597) (lf 954842291477217296) (lf 9002947960054632546364) (lf 64325524332597)) (node (lf 53331750363153) (lf 1144050653250650152) (lf 53331750363153) (lf 53331750363153)) (node (lf 1067481769849749676) (lf 1004393987374891044) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 103364428988556) (lf 3441023) (lf 107763951239216) (lf 103364428988556)) (node (lf 138001528610987) (lf 1116971880747565072) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777815) (lf 954873077803057204) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 90169080578056) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13356032135) (lf 1148553160883421374) (lf 114358605185036) (lf 13356032135)) (node (lf 33538393350187) (lf 1144008874291871788) (lf 7231970443788607258660) (lf 33538393350187)) (node (lf 13893181639) (lf 1116979577059868702) (lf 13893181639) (lf 13893181639)) (node (lf 123709958062288) (lf 9372062984415078187066) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 113809185431687) (lf 3244331) (lf 104463134605326) (lf 113809185431687)) (node (lf 1071961176731369614) (lf 1008919579315667022) (lf 9002839867066505691184) (lf 1071961176731369614)) (node (lf 112713566560397) (lf 109955995041832) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807751488355205487820840) (lf 1144037459111149664) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3691175943) (lf 3318163) (lf 7674674278363839266836) (lf 3691175943)) (node (lf 65425170161703) (lf 1080943082922737680) (lf 65425170161703) (lf 65425170161703)) (node (lf 114912724066449) (lf 8855274919476792344620) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735759) (lf 1004399485067329574) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 8191210140077751713934) (lf 89619862355984) (lf 129754720993336) (lf 8191210140077751713934)) (node (lf 12685107373) (lf 954846689523728408) (lf 12685107373) (lf 12685107373)) (node (lf 8120967257) (lf 1144027563506122804) (lf 8120967257) (lf 8120967257)) (node (lf 134706416615636) (lf 6936714436824497684488) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 1597573) (lf 8121147497) (lf 7674647250169005228040) (lf 1597573)) (node (lf 1026915284114751620) (lf 900827138461597726) (lf 134156257230956) (lf 1026915284114751620)) (node (lf 12819325111) (lf 9150404799263056248856) (lf 12819325111) (lf 12819325111)) (node (lf 614427) (lf 7822338321638029361206) (lf 614427) (lf 614427))) (node (node (lf 7379382255801213173892) (lf 3318163) (lf 6936723446222775697420) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 837769597188259894) (lf 8560090982201348735014) (lf 97318390292621)) (node (lf 128106595147973) (lf 1144001175226843166) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990819) (lf 1144024264971616328) (lf 1990819) (lf 1990819))) (node (node (lf 10035389073414974177288) (lf 3391803) (lf 8781587005880947834894) (lf 10035389073414974177288)) (node (lf 132503030833297) (lf 136352529088632) (lf 8707691962986127622194) (lf 132503030833297)) (node (lf 100949364644900102929465414) (lf 102262903357480) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960491) (lf 1004403881369075724) (lf 7449960491) (lf 7449960491))) (node (node (lf 101715094462601) (lf 3342701) (lf 127554355527716) (lf 101715094462601)) (node (lf 31339638497305) (lf 8265042144118633463824) (lf 31339638497305) (lf 31339638497305)) (node (lf 64327135043605) (lf 8855392013067104190508) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194641) (lf 1098994319501459506) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 1409392645) (lf 1121531563521802424) (lf 9002893888271801679880) (lf 1409392645)) (node (lf 57727649128487) (lf 112163272884264) (lf 8707628904894762926116) (lf 57727649128487)) (node (lf 12752191664) (lf 900803496679899160) (lf 12752191664) (lf 12752191664)) (node (lf 9224371956932425629850) (lf 9372062982216054931510) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13624500363) (lf 3293461) (lf 8560081960708442816524) (lf 13624500363)) (node (lf 8707709976289488486564) (lf 918841538850160698) (lf 7010555475006696325162) (lf 8707709976289488486564)) (node (lf 8560262138234951729288) (lf 918821193724297246) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241477) (lf 9372062994310682837068) (lf 15638241477) (lf 15638241477))) (node (node (lf 936845489248239752) (lf 3457353) (lf 6789140490831622602772) (lf 936845489248239752)) (node (lf 33538930286643) (lf 6862900443329807499280) (lf 9003056044246666379320) (lf 33538930286643)) (node (lf 62127843434569) (lf 113258019799080) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016824881924623630630956) (lf 14966669354) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10671579283) (lf 3449251) (lf 103365502009386) (lf 10671579283)) (node (lf 34638576050203) (lf 8265096187314162008080) (lf 34638576050203) (lf 34638576050203)) (node (lf 729159) (lf 1008906378532012084) (lf 729159) (lf 729159)) (node (lf 8892402629997261095088) (lf 6051162634893771505672) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1105927) (lf 8389566525) (lf 6936642381429482881036) (lf 1105927)) (node (lf 10994520700901422022666) (lf 918828887084204067) (lf 7674647265562168016932) (lf 10994520700901422022666)) (node (lf 117111478853765) (lf 9371954879332323426328) (lf 117111478853765) (lf 117111478853765)) (node (lf 1040479) (lf 8265096210403906191418) (lf 1040479) (lf 1040479))) (node (node (lf 13758472325) (lf 3227941) (lf 8560172032700990390284) (lf 13758472325)) (node (lf 11476983951) (lf 1117002671837872200) (lf 8707908131370195288106) (lf 11476983951)) (node (lf 42336231399437) (lf 819749693805658152) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 1008922873085821012) (lf 15638257831) (lf 15638257831))) (node (node (lf 10182981059645284720644) (lf 3490133) (lf 6789194534027151147028) (lf 10182981059645284720644)) (node (lf 33538661720085) (lf 79173159026704) (lf 8781713131959281877052) (lf 33538661720085)) (node (lf 114912858317001) (lf 1080958476085526572) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438324303) (lf 950357388916310052) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 990895282450497676) (lf 107212047810576) (lf 130853695766576) (lf 990895282450497676)) (node (lf 9224227824150620029082) (lf 711652307498156056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023647) (lf 109959484866612) (lf 2023647) (lf 2023647)) (node (lf 68727597867061) (lf 101164197019656) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 40133852209157) (lf 8523849825) (lf 134149814779916) (lf 40133852209157)) (node (lf 24741897609229) (lf 109962102112308) (lf 8781496945983028166692) (lf 24741897609229)) (node (lf 13893165191) (lf 6862963501421172195358) (lf 13893165191) (lf 13893165191)) (node (lf 876647) (lf 8855355999663247949896) (lf 876647) (lf 876647))) (node (node (lf 13892706443) (lf 3244337) (lf 130851414065166) (lf 13892706443)) (node (lf 26941055115281) (lf 1144027568137027662) (lf 8560136023695180660784) (lf 26941055115281)) (node (lf 130306960662733) (lf 123151745187880) (lf 130306960662733) (lf 130306960662733)) (node (lf 136905372803303) (lf 1144050653250683000) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12282175639) (lf 3473761) (lf 7674692292762348781588) (lf 12282175639)) (node (lf 101717107957927) (lf 6863008529720864587792) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353737) (lf 8265042159511796252716) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452495) (lf 1044957720237375526) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 417827) (lf 107212584583192) (lf 114361826410556) (lf 417827)) (node (lf 69823216705591) (lf 83571205537816) (lf 69823216705591) (lf 69823216705591)) (node (lf 8120901657) (lf 116556554731572) (lf 8120901657) (lf 8120901657)) (node (lf 8121147495) (lf 6494001586253917896712) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 1597575) (lf 66528306077753) (lf 8560117987306438590472) (lf 1597575)) (node (lf 10847144904496058220550) (lf 1080971123556745246) (lf 6936723459416915230756) (lf 10847144904496058220550)) (node (lf 17114325179) (lf 7527109335172172431384) (lf 17114325179) (lf 17114325179)) (node (lf 1810635) (lf 8855364996966898057270) (lf 1810635) (lf 1810635))) (node (node (lf 900803498022609028) (lf 3326217) (lf 6567806579146423091212) (lf 900803498022609028)) (node (lf 130303739125925) (lf 927848737836482614) (lf 8560118003799113007142) (lf 130303739125925)) (node (lf 128106595147913) (lf 819742001921966110) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726437) (lf 927853681746493516) (lf 7315726437) (lf 7315726437))) (node (node (lf 79724190736521) (lf 3277119) (lf 96766955749396) (lf 79724190736521)) (node (lf 32439150206995) (lf 6862873421732043227152) (lf 8707709977384637136946) (lf 32439150206995)) (node (lf 131405666967695) (lf 954873077803057192) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726059) (lf 14966439950) (lf 15906726059) (lf 15906726059))) (node (node (lf 828746454143238280) (lf 3260783) (lf 93469628776486) (lf 828746454143238280)) (node (lf 11511025036863824265240) (lf 9371846788543219826704) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 102762974708232082422267924) (lf 8855446056262632734764) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7583965233) (lf 1098994319904112696) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 4630683653) (lf 2056315) (lf 9002947931467330224136) (lf 4630683653)) (node (lf 31339370061861) (lf 123158389325864) (lf 6789194542823244169252) (lf 31339370061861)) (node (lf 1630403) (lf 9150503878454858579992) (lf 1630403) (lf 1630403)) (node (lf 8389402717) (lf 8265042167208377647162) (lf 8389402717) (lf 8389402717))) (node (node (lf 42334217707533) (lf 3424537) (lf 8707664920497642422284) (lf 42334217707533)) (node (lf 8707709976289488437388) (lf 1008913531397734458) (lf 8707655929791062081578) (lf 8707709976289488437388)) (node (lf 5302231115) (lf 9150539910550412492830) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 954876379022393422) (lf 15906676901) (lf 15906676901))) (node (node (lf 3422724115) (lf 3457357) (lf 7674584206371291693076) (lf 3422724115)) (node (lf 33538661834789) (lf 9150296708473952649232) (lf 7674728343549600366652) (lf 33538661834789)) (node (lf 62127843434513) (lf 1080987063388209192) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057873069) (lf 14966734898) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12550627467) (lf 3375485) (lf 127554758180906) (lf 12550627467)) (node (lf 105016045559987) (lf 9371900831738748370960) (lf 105016045559987) (lf 105016045559987)) (node (lf 679959) (lf 1144014369366392884) (lf 679959) (lf 679959)) (node (lf 1990771) (lf 7674476113383164837896) (lf 1990771) (lf 1990771)))) (node (node (node (lf 9597689991) (lf 2089087) (lf 90169349013516) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 954870334929666092) (lf 9002812838871671652388) (lf 10994736881380117200906)) (node (lf 8412670172896167502018) (lf 1116976278794076184) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2089183) (lf 8855446063959214129210) (lf 2089183) (lf 2089183))) (node (node (lf 43432789811215) (lf 3162407) (lf 9003056020057410568204) (lf 43432789811215)) (node (lf 16040419471) (lf 954875282128011340) (lf 7010564485504485965872) (lf 16040419471)) (node (lf 59928551661581) (lf 927836086473162792) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 1117009264142909524) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268876933) (lf 3424599) (lf 6789203541226405904404) (lf 10268876933)) (node (lf 93091568025198314593337364) (lf 8855211853688846254096) (lf 9003074065242245660740) (lf 93091568025198314593337364)) (node (lf 123709085573321) (lf 8264961094718503436332) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503584177088541573198) (lf 950362886474530852) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10551960982613777399830) (lf 954852740864573456) (lf 104465550524466) (lf 10551960982613777399830)) (node (lf 33539064504365) (lf 9150296712871999160344) (lf 33539064504365) (lf 33539064504365)) (node (lf 2023575) (lf 1080976068271767604) (lf 2023575) (lf 2023575)) (node (lf 112434676543674628493180980) (lf 127552476479496) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 40134926082057) (lf 8389599345) (lf 6567779557548658819084) (lf 40134926082057)) (node (lf 59926403964941) (lf 113262784528436) (lf 9002866882067200196644) (lf 59926403964941)) (node (lf 57729259987013) (lf 8264916051025648255006) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 9150512912042392404040) (lf 1925349) (lf 1925349))) (node (node (lf 7600770206283894702214) (lf 3375413) (lf 6936723447322287325198) (lf 7600770206283894702214)) (node (lf 1369155862660481064) (lf 116561319788628) (lf 8707718983484380266544) (lf 1369155862660481064)) (node (lf 130306960629901) (lf 139646432870440) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789388489) (lf 1004406080123928584) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12282224791) (lf 3162467) (lf 9002866873271107174420) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 819734305340571664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8855446076609906966728) (lf 9371846803936382615596) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1974385) (lf 1004403883784994864) (lf 1974385) (lf 1974385))) (node (node (lf 1466531) (lf 954870333587488792) (lf 134153036005436) (lf 1466531)) (node (lf 1432213954964701214) (lf 8855211858086892765208) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 14564368537) (lf 123153624596532) (lf 14564368537) (lf 14564368537)) (node (lf 16712130803) (lf 8560036922513145774088) (lf 16712130803) (lf 16712130803))))) (node (node (node (node (lf 1335443) (lf 136905775554745) (lf 8560136001704948105224) (lf 1335443)) (node (lf 127005875298439) (lf 1144021518340046878) (lf 9002758795676143108132) (lf 127005875298439)) (node (lf 12819341497) (lf 8855274908481676066840) (lf 12819341497) (lf 12819341497)) (node (lf 2056415) (lf 8855446061760190873654) (lf 2056415) (lf 2056415))) (node (node (lf 9597722763) (lf 3326221) (lf 7231889365801174908940) (lf 9597722763)) (node (lf 103915728511141) (lf 1080963977066709046) (lf 8560136018197622521894) (lf 103915728511141)) (node (lf 128106595131529) (lf 8855274911780210950174) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852630117) (lf 954875279510765644) (lf 7852630117) (lf 7852630117))) (node (node (lf 114908697059465) (lf 3195205) (lf 107762072190996) (lf 114908697059465)) (node (lf 92487031301390908245950482) (lf 7822104113566684741648) (lf 8781505960878864318514) (lf 92487031301390908245950482)) (node (lf 8781650092566125265038) (lf 109959484866600) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846250155) (lf 950349691261059092) (lf 16846250155) (lf 16846250155))) (node (node (lf 972878684850667656) (lf 3424627) (lf 107763280150566) (lf 972878684850667656)) (node (lf 136901614297241) (lf 9150503874056812068880) (lf 136901614297241) (lf 136901614297241)) (node (lf 134704470204565) (lf 9150666019036560490540) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 1062952873400885308) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 11074084997) (lf 8523833403) (lf 78074720927756) (lf 11074084997)) (node (lf 57728185999397) (lf 136352529055784) (lf 7674638258362913259556) (lf 57728185999397)) (node (lf 55531042054213) (lf 9150512885654113337368) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305045) (lf 8265060181606887161914) (lf 15101305045) (lf 15101305045))) (node (node (lf 9731940491) (lf 3359007) (lf 9002839847275296391180) (lf 9731940491)) (node (lf 16040468651) (lf 1116999922454822970) (lf 9002812842170206535722) (lf 16040468651)) (node (lf 15772262603) (lf 9371954882630858309662) (lf 15772262603) (lf 15772262603)) (node (lf 9003074085041038983332) (lf 9150666037728258162766) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013723795) (lf 3440975) (lf 6567788569145960087572) (lf 12013723795)) (node (lf 64324987412517) (lf 837748699420753936) (lf 9002893916859104002108) (lf 64324987412517)) (node (lf 62128917192781) (lf 1117024657037197352) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218402152652) (lf 14966882372) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12684796045) (lf 3506557) (lf 97868346441776) (lf 12684796045)) (node (lf 103916399583387) (lf 9371954874934276915216) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777875) (lf 1116994970222805044) (lf 1777875) (lf 1777875)) (node (lf 16577896691) (lf 7010402333927667777544) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10134610055) (lf 115457101795695841518534718) (lf 97865930522636) (lf 10134610055)) (node (lf 15771984011) (lf 1080971124496269356) (lf 8560118002699601379364) (lf 15771984011)) (node (lf 8412670172895966150788) (lf 86864908582942) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714764496) (lf 9150666026733141884986) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9731956875) (lf 3309863) (lf 96766553096206) (lf 9731956875)) (node (lf 16040583311) (lf 1117004870861127756) (lf 6936804530807277813808) (lf 16040583311)) (node (lf 100344827939109294114947084) (lf 1116987273641295912) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642281) (lf 1080987064193646688) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1237015) (lf 3391835) (lf 8707664924895688933396) (lf 1237015)) (node (lf 31339772796967) (lf 918813493921480720) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573265) (lf 9371765739143089799212) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194347) (lf 1062965521542905892) (lf 16175194347) (lf 16175194347))) (node (node (lf 999886538786652302) (lf 1080943082922860560) (lf 103366441533496) (lf 999886538786652302)) (node (lf 1423171021246464044) (lf 819738698689347608) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 5973385289) (lf 1008919572671742004) (lf 5973385289) (lf 5973385289)) (node (lf 1117027414004498644) (lf 6272631650169745866760) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 84122371432583) (lf 3162371) (lf 7231862344203410636812) (lf 84122371432583)) (node (lf 33538393350157) (lf 131952334995508) (lf 9003074047650059616292) (lf 33538393350157)) (node (lf 44535120437257) (lf 9371720695450234617886) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925351) (lf 9150539933640156676168) (lf 1925351) (lf 1925351))) (node (node (lf 44531361898509) (lf 3359031) (lf 6936777490517815869454) (lf 44531361898509)) (node (lf 11216124826914660876304) (lf 1117015863829921888) (lf 8707908134668730171440) (lf 11216124826914660876304)) (node (lf 8707854109071898132620) (lf 1080963973643681832) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117024664621465828) (lf 1044957718224109576) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 31337759285257) (lf 3211625) (lf 93469494558756) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 8264979093723850162192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8855446076609906933904) (lf 918828890305691692) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946225) (lf 1062965522348212272) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 55528894341157) (lf 1116999920173121560) (lf 129755526299716) (lf 55528894341157)) (node (lf 12819325087) (lf 900803493190074392) (lf 12819325087) (lf 12819325087)) (node (lf 16711885001) (lf 1144046255204073524) (lf 16711885001) (lf 16711885001)) (node (lf 17114783987) (lf 8707628889501600137224) (lf 17114783987) (lf 17114783987)))))) (node (node (node (node (node (lf 1138821) (lf 9372063017957968363702) (lf 8560081958509419560968) (lf 1138821)) (node (lf 125355869642914) (lf 819744752982736926) (lf 130857453863016) (lf 125355869642914)) (node (lf 1564831) (lf 83571205636120) (lf 1564831) (lf 1564831)) (node (lf 761883) (lf 8855274924974350483510) (lf 761883) (lf 761883))) (node (node (lf 110511187370117) (lf 3260675) (lf 6494001588452941152268) (lf 110511187370117)) (node (lf 59926403915789) (lf 13087244340) (lf 8560081975002093977638) (lf 59926403915789)) (node (lf 99135164195684672269221896) (lf 1080950779504132126) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925315) (lf 9372026963314640552008) (lf 1925315) (lf 1925315))) (node (node (lf 44531361882121) (lf 3178809) (lf 8707709957593427836942) (lf 44531361882121)) (node (lf 16174686353) (lf 1117024662070427760) (lf 6936804531906789441586) (lf 16174686353)) (node (lf 61028331806735) (lf 1008908577555300392) (lf 61028331806735) (lf 61028331806735)) (node (lf 1925227) (lf 1004396184787566604) (lf 1925227) (lf 1925227))) (node (node (lf 10330573028832560988168) (lf 3195245) (lf 104464611000356) (lf 10330573028832560988168)) (node (lf 31339772715033) (lf 7527172381168909221904) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990867) (lf 927836089560449068) (lf 1990867) (lf 1990867)) (node (lf 7584194665) (lf 950363986925699122) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 1409359877) (lf 136904835801273) (lf 7674728314962298044424) (lf 1409359877)) (node (lf 57727112241189) (lf 102265520603176) (lf 7010528450110397169700) (lf 57727112241189)) (node (lf 104466222612656) (lf 7822320290746845429784) (lf 104466222612656) (lf 104466222612656)) (node (lf 2056395) (lf 1080963974449463350) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 3178773) (lf 6936768482219049484300) (lf 11476787339)) (node (lf 130304812884133) (lf 1144014371850010678) (lf 6567833617236861780010) (lf 130304812884133)) (node (lf 8560262142083443769540) (lf 9371846796239801221150) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6778560549) (lf 1080976069077368908) (lf 6778560549) (lf 6778560549))) (node (node (lf 7674638247921714299016) (lf 3375433) (lf 6272631656766815633428) (lf 7674638247921714299016)) (node (lf 1089971177395601554) (lf 9371630615761105649680) (lf 9002857885863061717048) (lf 1089971177395601554)) (node (lf 62127843434573) (lf 1117004865827602472) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722466349) (lf 11006631972) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1269907) (lf 3252619) (lf 96768432144426) (lf 1269907)) (node (lf 34638710399019) (lf 9150512881256066826256) (lf 34638710399019) (lf 34638710399019)) (node (lf 9003002017000365523092) (lf 1144008871808827436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057660081) (lf 1099000917242314812) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 11074183301) (lf 16846250171) (lf 6051198665889813790732) (lf 11074183301)) (node (lf 57728185999369) (lf 107213926858796) (lf 6789203550022498926628) (lf 57728185999369)) (node (lf 125907840344261) (lf 8855446045267516456984) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810637) (lf 8265069188806141919290) (lf 1810637) (lf 1810637))) (node (node (lf 13758505101) (lf 3522847) (lf 8781496932788888633356) (lf 13758505101)) (node (lf 16040583345) (lf 927851487487967304) (lf 8707709972986590625834) (lf 16040583345)) (node (lf 8634004080183119200394) (lf 9372062969021915398174) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040927463) (lf 1144027563506499662) (lf 16040927463) (lf 16040927463))) (node (node (lf 10182836929063844724740) (lf 3391829) (lf 6789167512429386874900) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 1008885487810969616) (lf 8707908141265799938108) (lf 31339638464533)) (node (lf 62127843385361) (lf 139646433460264) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080994217999302828) (lf 1004396186398179364) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 120956615032972) (lf 3539327) (lf 114361021104176) (lf 120956615032972)) (node (lf 138001260109995) (lf 9372062961325334003728) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728711) (lf 1008916274136809524) (lf 1728711) (lf 1728711)) (node (lf 9224480056519836713138) (lf 91268592222216) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1122313) (lf 9408965512754617893054) (lf 127552744914956) (lf 1122313)) (node (lf 26941055131661) (lf 1144021519279570988) (lf 7674692301558441803812) (lf 26941055131661)) (node (lf 15503794375) (lf 86869740421150) (lf 15503794375) (lf 15503794375)) (node (lf 843877) (lf 1144016568390221882) (lf 843877) (lf 843877))) (node (node (lf 10671497359) (lf 3309867) (lf 107761669537806) (lf 10671497359)) (node (lf 1071961176731336846) (lf 1080977173353726030) (lf 7010609521500759752752) (lf 1071961176731336846)) (node (lf 130305886871693) (lf 112155286732840) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807456308923179341512744) (lf 1117024657305698416) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268893331) (lf 3375457) (lf 8707691946493453205524) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 1116971880478572560) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353741) (lf 9150422824656682041388) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114734831) (lf 1004403883113906214) (lf 17114734831) (lf 17114734831))) (node (node (lf 303139) (lf 107212048400400) (lf 134152767569976) (lf 303139)) (node (lf 1548461) (lf 1008889885857480728) (lf 1548461) (lf 1548461)) (node (lf 6510288921) (lf 1008922871206674484) (lf 6510288921) (lf 6510288921)) (node (lf 136355885383892) (lf 8560027915313891016712) (lf 136355885383892) (lf 136355885383892))))) (node (node (node (node (lf 1138823) (lf 66528440295481) (lf 9002812823478508863496) (lf 1138823)) (node (lf 1368103) (lf 918841536971112478) (lf 6494001601647080685604) (lf 1368103)) (node (lf 105015911309471) (lf 819738703387082776) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007643) (lf 8855355989767643299894) (lf 1007643) (lf 1007643))) (node (node (lf 900799099506311300) (lf 3350935) (lf 8560036924712169029644) (lf 900799099506311300)) (node (lf 130304007577771) (lf 878304194132918326) (lf 9002812839971183280166) (lf 130304007577771)) (node (lf 110514274869385) (lf 6863008537417445982238) (lf 110514274869385) (lf 110514274869385)) (node (lf 1597603) (lf 7822347340931912024140) (lf 1597603) (lf 1597603))) (node (node (lf 10035389090457605750796) (lf 3506491) (lf 90169885884436) (lf 10035389090457605750796)) (node (lf 16174686353) (lf 1144050657881211000) (lf 9002839868166017318962) (lf 16174686353)) (node (lf 100948774286038799349235726) (lf 1144016568389681192) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 950362884863918092) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715094446217) (lf 3162479) (lf 129753378816036) (lf 101715094446217)) (node (lf 66524279119913) (lf 8855337954478412857360) (lf 66524279119913) (lf 66524279119913)) (node (lf 102762974726248130400632900) (lf 9150539918246993887276) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194609) (lf 1099000916571226162) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 2483134469) (lf 9187586568371679461560) (lf 8560226073697495678984) (lf 2483134469)) (node (lf 31338833174537) (lf 113262784528424) (lf 8781415881189735350308) (lf 31338833174537)) (node (lf 12617973936) (lf 9371846792941266337816) (lf 12617973936) (lf 12617973936)) (node (lf 1810525) (lf 1144014369366966326) (lf 1810525) (lf 1810525))) (node (node (lf 7453250302387237781643) (lf 3326229) (lf 8707655913298387664908) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 927848738104918074) (lf 7231916403891613597738) (lf 8707655931444491223180)) (node (lf 8560262142083443769480) (lf 9371864810638310735902) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 1144026463994871884) (lf 15638241445) (lf 15638241445))) (node (node (lf 1204243) (lf 3375437) (lf 6936714443421567451156) (lf 1204243)) (node (lf 31339638579237) (lf 7526983229984559317008) (lf 9003074058645175894072) (lf 31339638579237)) (node (lf 44535523123217) (lf 1080980466318344232) (lf 44535523123217) (lf 44535523123217)) (node (lf 110016382146554406048989228) (lf 14161412144) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671579275) (lf 3539321) (lf 104465013653546) (lf 10671579275)) (node (lf 94905178124558541550665754) (lf 8855391997673941401616) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974937) (lf 1080963973643681844) (lf 974937) (lf 974937)) (node (lf 1085498367919390896) (lf 6124949611188743929864) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1006706695) (lf 8389500989) (lf 7231790286609372577804) (lf 1006706695)) (node (lf 10994736881380184383522) (lf 918828892922937388) (lf 8560090981101837107236) (lf 10994736881380184383522)) (node (lf 125908377247941) (lf 9150666008041444212760) (lf 125908377247941) (lf 125908377247941)) (node (lf 778271) (lf 8855392020763685584954) (lf 778271) (lf 778271))) (node (node (lf 13758734477) (lf 3260709) (lf 8707745985290935238668) (lf 13758734477)) (node (lf 16040419495) (lf 109964250021960) (lf 9003056036550084984874) (lf 16040419495)) (node (lf 59928820162629) (lf 837764092583575592) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911015) (lf 9150666041026793046100) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268876947) (lf 3539285) (lf 6936768486617095995412) (lf 10268876947)) (node (lf 64325524299813) (lf 1143993478645350416) (lf 9003074060844199149628) (lf 64325524299813)) (node (lf 123709085573325) (lf 1116987273641361452) (lf 123709085573325) (lf 123709085573325)) (node (lf 110621361578709332567834702) (lf 1004400584444756004) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 120958896734348) (lf 878301992559493136) (lf 134152230699056) (lf 120958896734348)) (node (lf 9224227824150619963546) (lf 6862900447727854010392) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826967) (lf 1144024264971190324) (lf 1826967) (lf 1826967)) (node (lf 66528305913909) (lf 103363220307976) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 22541666230281) (lf 8523817073) (lf 6125057699778824273932) (lf 22541666230281)) (node (lf 59926403964965) (lf 109964249595956) (lf 9002857874867945439268) (lf 59926403964965)) (node (lf 15503777927) (lf 7379472335485979164702) (lf 15503777927) (lf 15503777927)) (node (lf 942183) (lf 918844283468480584) (lf 942183) (lf 942183))) (node (node (lf 10671480967) (lf 3326257) (lf 134149948997646) (lf 10671480967)) (node (lf 62125695672361) (lf 1008922877850550356) (lf 8707709976285125509168) (lf 62125695672361)) (node (lf 121510062301325) (lf 131948911951912) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789404873) (lf 950349690455752712) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671546515) (lf 3490145) (lf 8560136008302017871892) (lf 10671546515)) (node (lf 101717107859607) (lf 7822239221555506102288) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085524113) (lf 8855337969871575646252) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718439) (lf 1004399485335765034) (lf 17114718439) (lf 17114718439))) (node (node (lf 1351843) (lf 878304192119652376) (lf 127555966140476) (lf 1351843)) (node (lf 69823216705567) (lf 1143997876691861528) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272277) (lf 1144030862041055284) (lf 15101272277) (lf 15101272277)) (node (lf 8121147447) (lf 6789149491433807593480) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 1204363) (lf 8121032761) (lf 7010609499510527197192) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 1116999920575774750) (lf 7674593222366639472676) (lf 88859811120682653817520134)) (node (lf 140200551866527) (lf 7600896311467144855576) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056413) (lf 927841587118587958) (lf 2056413) (lf 2056413))) (node (node (lf 1138699) (lf 3178765) (lf 6789167508031340363788) (lf 1138699)) (node (lf 103915460059277) (lf 954870335600754742) (lf 7010609516003201613862) (lf 103915460059277)) (node (lf 128107132035269) (lf 7379535385880762466334) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852597349) (lf 8265096220299510841420) (lf 7852597349) (lf 7852597349))) (node (node (lf 97316511015053) (lf 3350935) (lf 97866467393556) (lf 97316511015053)) (node (lf 63225878454323) (lf 7379382255796850196496) (lf 9002857882564526833714) (lf 63225878454323)) (node (lf 8781650092566125297862) (lf 1008916274136809512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846282987) (lf 950362884998135822) (lf 16846282987) (lf 16846282987))) (node (node (lf 972861642219094152) (lf 3285391) (lf 96768163708966) (lf 972861642219094152)) (node (lf 11511308765289750364200) (lf 7600977371862391160848) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 134704738771141) (lf 9150593961442522431532) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 1099000916973879352) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 4630814725) (lf 8523849851) (lf 8707908112678497615880) (lf 4630814725)) (node (lf 26940786647049) (lf 131952334995496) (lf 6936768495413189017636) (lf 26940786647049)) (node (lf 1663171) (lf 918817895189413912) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 8855337977568157040698) (lf 6241820749) (lf 6241820749))) (node (node (lf 9887797105876965343236) (lf 3473689) (lf 9002812825677532119052) (lf 9887797105876965343236)) (node (lf 11879669927) (lf 1080966176089964602) (lf 9002803834970951778346) (lf 11879669927)) (node (lf 7181295691) (lf 954849990743326750) (lf 7181295691) (lf 7181295691)) (node (lf 16443547845) (lf 9371900865823608832078) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 3490125) (lf 8560027921910960783380) (lf 10134659219)) (node (lf 33538661834773) (lf 711647914283483152) (lf 8560172059089269456956) (lf 33538661834773)) (node (lf 53331750395977) (lf 1117015860944044072) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823949) (lf 14161510460) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10403094669) (lf 3391869) (lf 129753781469226) (lf 10403094669)) (node (lf 105016045559979) (lf 8855446040869469945872) (lf 105016045559979) (lf 105016045559979)) (node (lf 974919) (lf 918836583665713204) (lf 974919) (lf 974919)) (node (lf 8255348851) (lf 8559919828922833928200) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 10134560903) (lf 8523800687) (lf 91268860657676) (lf 10134560903)) (node (lf 12550774955) (lf 1008900885470511148) (lf 6936804524210208047140) (lf 12550774955)) (node (lf 7822338331541218279556) (lf 9372062965723380514840) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826975) (lf 9150593969139103825978) (lf 1826975) (lf 1826975))) (node (node (lf 43432789794823) (lf 3211559) (lf 9003074034455920082956) (lf 43432789794823)) (node (lf 12819161231) (lf 954875284275494988) (lf 7231925414389403238448) (lf 12819161231)) (node (lf 100344827939109294114947140) (lf 954857684640038952) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 9372062998708729348180) (lf 1908841) (lf 1908841))) (node (node (lf 14295441557) (lf 3473751) (lf 6936777493816350752788) (lf 14295441557)) (node (lf 93091568025198314593222676) (lf 9150359758868735950864) (lf 9003074071839315427408) (lf 93091568025198314593222676)) (node (lf 132505178595529) (lf 8855256905078282829868) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503584177088541540430) (lf 1004406082002976804) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10551960982613777399822) (lf 954870333050617872) (lf 127555295051826) (lf 10551960982613777399822)) (node (lf 68723570860085) (lf 711652312329994264) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076798002143725928598) (lf 1117004865827602484) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 112434676557187076642734132) (lf 129751499767816) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 79791760533807327459983364) (lf 8389599329) (lf 6789140486433576091660) (lf 79791760533807327459983364)) (node (lf 33538393350181) (lf 116561319460916) (lf 8707908128071660404772) (lf 33538393350181)) (node (lf 40136939708425) (lf 8855211861385427648542) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990885) (lf 927851482723237960) (lf 1990885) (lf 1990885))) (node (node (lf 1187857) (lf 3391797) (lf 7010510423617259749390) (lf 1187857)) (node (lf 11216124826914660876304) (lf 1144030866671910996) (lf 9002866888664269963312) (lf 11216124826914660876304)) (node (lf 8707854109071898132676) (lf 918834384642424872) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835899593) (lf 882780299325898760) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12282159239) (lf 3228003) (lf 8707800032884510294036) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 9371765723749927010320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8265082710607389065360) (lf 7822338316140471222316) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856946281) (lf 950362887279837232) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1351717) (lf 1008913529116033048) (lf 129755123646526) (lf 1351717)) (node (lf 1432213954964668446) (lf 9150359763266782461976) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 15101272265) (lf 1144037459110920244) (lf 15101272265) (lf 15101272265)) (node (lf 17114800375) (lf 6936741458422261956616) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 1597587) (lf 136905775456441) (lf 8707709954294892953608) (lf 1597587)) (node (lf 1035927981061849222) (lf 94568939094056) (lf 6494019616045590200356) (lf 1035927981061849222)) (node (lf 12819341489) (lf 9150422813661565763608) (lf 12819341489) (lf 12819341489)) (node (lf 1826971) (lf 9150593966940080570422) (lf 1826971) (lf 1826971))) (node (node (lf 10403029131) (lf 3293455) (lf 8707628891700623392780) (lf 10403029131)) (node (lf 97318390243469) (lf 1080971125167358006) (lf 8707709970787567370278) (lf 97318390243469)) (node (lf 128107668971721) (lf 9371783745845017919518) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693637) (lf 9371900864724097204300) (lf 7315693637) (lf 7315693637))) (node (node (lf 97316510998665) (lf 3227973) (lf 127553281785876) (lf 97316510998665)) (node (lf 92487031319405306755432466) (lf 8264825971336519286800) (lf 9002866889763781591090) (lf 92487031319405306755432466)) (node (lf 8781650092016033906830) (lf 1144024264971190312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15772246187) (lf 1004392886789505044) (lf 15772246187) (lf 15772246187))) (node (node (lf 972878684850651272) (lf 3228021) (lf 127554489745446) (lf 972878684850651272)) (node (lf 16711622809) (lf 918813497142902800) (lf 16711622809) (lf 16711622809)) (node (lf 9003002018649834406084) (lf 1080958476891324460) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074417) (lf 1062965523153518652) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 13221568645) (lf 17114816755) (lf 6567680478356856487948) (lf 13221568645)) (node (lf 57727112224777) (lf 10939760680) (lf 8560081973902582349860) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 927825094444171288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305037) (lf 8855355991966666555450) (lf 15101305037) (lf 15101305037))) (node (node (lf 11610988683) (lf 3408159) (lf 7231970430594467725324) (lf 11610988683)) (node (lf 12819243175) (lf 102265521143866) (lf 6936804527508742930474) (lf 12819243175)) (node (lf 13758980235) (lf 9150666011339979096094) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 1080977168588996686) (lf 1892455) (lf 1892455))) (node (node (lf 12013756563) (lf 3457359) (lf 6936723450620822208532) (lf 12013756563)) (node (lf 64324987412501) (lf 900799095143464976) (lf 8560226102284798001212) (lf 64324987412501)) (node (lf 53331750395921) (lf 131949717749800) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080994218402152620) (lf 15839420524) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14832279693) (lf 3359103) (lf 101166881374256) (lf 14832279693)) (node (lf 138001394393259) (lf 9150666003643397701648) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827033) (lf 102262903357492) (lf 1827033) (lf 1827033)) (node (lf 16846332147) (lf 7674485120582419595272) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 11208351879) (lf 1148555360443678942) (lf 103363488743436) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 1116999921515298860) (lf 8707691955289546227748) (lf 8633913990596238000266)) (node (lf 1630279) (lf 900806791724859422) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764496) (lf 1080966173472718906) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 113809185431691) (lf 3326247) (lf 97866064740366) (lf 113809185431691)) (node (lf 855780697633505422) (lf 112163273277516) (lf 7674674293757002055728) (lf 855780697633505422)) (node (lf 100344827939109294114897932) (lf 94566321848360) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129453998121) (lf 9372026976508780085344) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2080579607) (lf 3440987) (lf 9002812830075578630164) (lf 2080579607)) (node (lf 34638441930791) (lf 927820693310439440) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595473) (lf 7527109346167288709164) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735783) (lf 1062972118612672548) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 999903581552459926) (lf 1080971122617221136) (lf 104465953177656) (lf 999903581552459926)) (node (lf 1423205656064065580) (lf 837753097467265048) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 8120901717) (lf 1080977167783411764) (lf 8120901717) (lf 8120901717)) (node (lf 136355885498596) (lf 6493992579054663139336) (lf 136355885498596) (lf 136355885498596)))) (node (node (node (lf 110510650499207) (lf 3187075) (lf 8560027917512914272268) (lf 110510650499207)) (node (lf 59927477755949) (lf 131954482479156) (lf 6936741474914936373286) (lf 59927477755949)) (node (lf 48933166948361) (lf 819741997224329246) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990887) (lf 954873080487510088) (lf 1990887) (lf 1990887))) (node (node (lf 26939175854089) (lf 3408183) (lf 7010591488410552565774) (lf 26939175854089)) (node (lf 1450157) (lf 1117015865977405536) (lf 8781695110963702595632) (lf 1450157)) (node (lf 8707854107422429315212) (lf 100063880069160) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080992019110461640) (lf 14161117196) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10330428896601853558792) (lf 3228009) (lf 96768029491236) (lf 10330428896601853558792)) (node (lf 1515577) (lf 8855274904083629555728) (lf 1515577) (lf 1515577)) (node (lf 8855446076609772716176) (lf 9371864818334892130348) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584211049) (lf 1062972119417978928) (lf 7584211049) (lf 7584211049))) (node (node (lf 88255274378863047984037892) (lf 89620399226904) (lf 134153572876356) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 954846689523826712) (lf 17114325179) (lf 17114325179)) (node (lf 14564270233) (lf 136347764326452) (lf 14564270233) (lf 14564270233)) (node (lf 16577880247) (lf 6567833598545164107784) (lf 16577880247) (lf 16577880247)))))))
set_option maxRecDepth 524288 in
private def p35087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xea480693b70012082a109c2a91f6a0a9c80d8ff903d60f7405cc1ef049e084c1d1824d04c2094c105800911c640d405c93b7052a0a9c8068ff90752406a471c1ef04a6082c0238fc300863ed4011824d04c22934813824f06a2406c14882a71ff240c44c5809909aa4ee41284253849a0984127821303de1ad435c8253206a3fe44c68fb5054a406c1d48345201a238c809498d849a098435a82531ff20a2c80286af205e40c43c5898b0d26293481387ad8062026426a93c10e5d0936145900503de081c10286b5008640c412687ac930b07bc9d548e387460e9c812836b064a0c8c3e0813b206a0d447e148d582764eda44dc88f131922064d888d4849f07ac7fc81ef049e094c35a8295040d093e0f6900d03d63fe40f78261049e0812129c0b90f5a226c81a4213851640140f7821304c2081c10286b5008640c4126c2811f69084e5269027051640140f782530d6a081c10582a705520a54004800d0046011c80d8fb51ff23f0c04c835106860cdc81a9013201a1f04193835906da09347f988e111c621fc44088d704261f7c1168823205d094e526902703de40c405c903513161eb444d8ff904a6082c01180431f6a026426a93ba84a702e481a87ad11363fe44c590310d3a2934813828b200a1abc817878b04a63ed4152901b10a24dac4c2887f11c20932129c09909aa4eb41294a4d83de012c9e147ada0620a2c80281ef275e081c10290270d5e010c8178fb509f61e2c26a8d7916a2293416d87ac931702e481a9031051640140f787090e1640cc7fc889b275e081481380431f6a13ec16a84d516a1226e0f7829120360ce41a8900d1f86011c09d820b0cee095c19440b9a0620a2c0f786b9040e082c00480230086012c0238fb5204e13ec7e1888d01721c2c7fc829120360cdc8068257276d22369e99030817340c434f84d508621ae414581ef0e5e26244c58885111a247c44d84430b16051405c80991ff20a4480d8343066e404c80687c1273a0c9c411839d0f6630ca9e9c78f20094f4644288d8a79f1c44389862c849b0984145824d20094ed60e0862ca7630bd435fc8d5136223a210ec691004208743488021100a05dc1bd424f80863ed4003828b200a07bc13e8281203640c41dc93b4849b09341278fb50e160aa4818424d8132099c126421384261afc36293b10d2240cc26a870f20614f364d988e2863704d418d43dd813209c41ee824d0a022442106c1ef04194f2e0f78206a79310cc02586bb08b14f1e342873ea78b10cc02586bb08b54ed638a825e915b17cc2d24897911a22b2398c1ef0d5e081a280c9b111c10a2e14593b489f7140430a84fa851707bc150829d053e0a2c818901b1f6a3fe444b8731204e4f0e35d820aa78302e44c5896511354efe2f893bd8c8a168a9ddc25327734ee447048999132293e4d3891e8e630a7c7da8031054240c426a869f08620a7480d828b1ff2225c04c870b03d609840f7820b0cee1ae481a88510e6226144c4887f110a238448f825308860e8c1d4858d201a293c7e153b990fe4ec244bc0990e1607ac13081ef0012008c0258047204e3f0c218869f09aa02e444b889910fe2214470891f04a6110c1d183a90b1a403481a93b78f820ca29dac1ef275e409c9d98207008e3f0c0218fb50046002421881ef0cee1a4c35786b50d7240bc818903509aa1634221891b123e21fc44288d512ea22649da8ff9013209d405c53b5857a0aec15b90331f7e3fcc38486c100a607a433882190f720d64193900ca76707bc10253af83de012c35d8208919b26244d388cc8e3f1a840198202815b1c7c056825e949f04ec1944a4d9fe61b5c175822d1a921b0c5268a4f0012008c0218fb516a24ecc7fc82d5275d4ece04c93b110fe23544708213049a0d6418983a3064640329d8c89701714ebe81987810f6235e24bbc88512ee19c29d6c72f11c226c44c253ab86460c94004867704192d467da82eb1f7e049c07d8b508e8f18f42f7865e8e871d0c33a8746a75307ac0298214a74f22849d2c9c111794e8e35b8454a73b1f043f15399a7464e749cc85390a462e929d1d3a327322e3c2938b88a7474e8c73685291ce54e8e2a085351cd14e860fa81a703560ca29cfcb6717621f445e2539d8a8e14ec2978e92a7372d9c60280711b954e665cb8b9b0a5a2e1a9cbc0510d8608529caccdd0dbe35c29c9c5bf0b7a06a4056862ca7230c340628128925b266c496538f8ca217dc2b7865e8e0b03849bd47038e0a19cc381538d8ca2160c2f785d69fcf08b41108fe6a71719449c4c5f90cc14dee0d281dc8937194c9bd448d893612342eb5387908e211434844b1835e0082255c4b10b8212aa9c2c4330b3a1adc22e47198e321c5c3165383834e06a401053818bfe0672375c9690dd326e44a346678dd6199c37444d9896a13629bfc4c30a3d4df632984650976153428c537b88ca14729bcc84310c54dde32885610c7e19729bac4bb09ed4dce42187c506514dc67f690010462401a9b7c18726db22f44e088b087970e740cfc601033906560cf85c503290ef61de80ab04bd0f261e5862b07914dae385872ca6d306c40ef536786260d9a9b2c161028a0612301ca8315021a422d5c5810b56180c2c95363834a077a051c16303a9027e04f80a30c594d86344867526bf011c106535d82760c9a9adc1e703fd) (ReplayFast.packedGroup 6 0x40bc2148ccf07360fac66653f390a20fa49f18ce10fee19544a3886110ca10ac31582c903c1214666f93e319c240bc4a38ccb199e287c1eb91e9080a3334189885123a54fc63ac875f0d214fbe3008198a7db0e0c1b353eb9382259a201c657080605d40ef500d8c024032382c1730e094fa60d780db03b940d62f085812069241648c8904a7cf1fec9f2c5fd0df220c29f1d38919b24f864368cde937f27044df53df8df21eca9eec15703914f6e0c3834303014f5612d8690a783103c0ba9368a777086c1be494799be4f544a353ab882236da4a3d3c118b6251c66b864519be332c2f983d3143e28841f193ab199e33649eb8ccd27760e6c3fd87d90be61014418886110ca1b1c3158ff2a7af068c41c864f02c60c4c1f583af121a26e445f81d4a783251c66b864519be17cc0d293d70baa4eac66c93c12776337c3ec8a1f144221947f9875f10f2336a9ebc94719ae19142f993632782198466c53c1a782337a9dcc155029e00829c4c6510c824e22802c465095d26de4dc89b6928f4f5c66f83e3199e18e4665858107a61f2480285d90c0217e44128bd919b205142c98947137222fc43c8cdb27b6316c0d293b8a7b719240d1815f03aa0fa49ecc30508594f5e66f93d58ca219549dd8cd8a00b337c31c83e3199e332c2c083d30f924eac66c86490bb64f0c62d900503462f640a2815f0b26251c4dc88bf116625a40ea81d30306060432d83e906fe040459c93d3860610b29e1d3ab19b206949dc8bd902d24d8c9e0c40b277721b467053b98bb618e42c081450b2625344b888f910da338420581df02ea33341c193ad86260d529d5c6410cc14e762459385928e4dae4dc8928a6bf18041cf9024929326b44a450358b26060c819c947137222ca817c8430fee409e32a83ff10c140960b48198a0271fdc32a86ed0d2221043ac885ea00b0e7c300886d19c21fdc802500d82da0662802c3e3199e20e40d18ccb0b160f4c327865510621aac3f2883f10c20fa42028ccd06260ebc48689b9117e028a7fcc0d502213fce2c187db0e321a42462c97111893f0e0b6880306ed1d1e32887469f7f17cc4164fb58bce196a0ffc03703fd3bee2f886450b413be632184450b411b4e36986d10bad36de421880310c12d7634b88110dc901960f886d300c904fe3428689027e0ca245cc971117121fe35b887e96a31aa437e49a58d561bf24d1c1f301420a5c12f43df851e0f7a4d0c2610e7d267e42c877f0ea1236646c8859134e264c3a8498d837613d24c5c71501420a6c12f424f849e232a4c4c6b10e8925fe055862c91ab07d446a42518e1a026c128492383ea0c8a489cb49168e21e45a6491182b619140e548f383ea1f0419348f192ca248a472c8811191238e0fa8677064d238633b86850e8913d627384f50c5922ee272862c91530a3412f488f8eee223a44bc4310b1a1102448c8cb049e0bd2447c7090e59223635586fe910b1e5c37f487f8b3a1f9a032c065043d21f6024938490a31f04192483387ca0ac2415c88f13491f5641585c310651ede4d3897e836b1c3c39f41b3836a06cc01044d390aa1d42266c9c11351117643e800287bf1c5439f428b8d6a1cfa129c9a71311084e35f82fa84134f3c3a24207886613cc22e413388621a8c2c68442817307bc9af409983de0264130820701320a2c80286b520620a0413f8fb5040a406a04cc2532036084c81a80990412008c0218fb50096409c0238fc3109a02e2098c9b111e102e605c8efb1df20f7c2c686a30862244c44288a9123e267c0a5814d0882110c3ea8131026617ac26984cd0f6e18444b181870faf224445d466b8faa052c44b89a28cd307bc35a820a854b23cc4d388e484130a2c0f7820b0d5e1ad481787b3042640d4129901b2062214414590050f1602e46fd409984a6084c81a82091f6a0a943eb86690cd61a8c81393af052a3fe404c825111c221fc488901b206a02e442683de8faf094c80d8213206a21343eb406180c2175a3ebc2a50d6a07bc3eb820a911310cc22e47d784a6406c10990350172012c02390271f8616341ef8913110a267c40987d687bb01942eb42a5949a094c80d8213206a40c415282091f6a02e40f7902707ba3f0c023820a8f5b1b1c37e43dd89aa00c421888510d3a16341ef8443149e244a104c1ef00860824154820b054b40c405c828b200a1abc817878b04861ecc6774209851640140f782090d5e1ad481790310f16090c3d98cda829304d43dc81ed1236248443f888911e222ac4d0831d0fa60e2c0a44253842640d405c828b200a293481386a304a61abc35a902f20621e2c1028fb509f613546a4829107ba3fe2102c1ef00860a9410243dd8e161eb2129c213206a293481386a3086207bc103820b05220a941538023008e3fe47da90311f8607ac04c870b09aa1634128844311c226c448d421383de1ae4109825320360a4410342538426093414a829304a6095c7da90310172293481384fb09aa36da129c213049a0a4c7da829520621ae405c828b200a07bc1d18a4d0416409c27d800909aa4edc80683a5204a0b447df812701f62d72127c9b311d5093635c93ca84271ae40f782070d720a2c0f78213049a3fe410990310e160a2c44681eb054a29347da90270132135434f93ad04a1093615880430415084e7fc86b903de0a9c80d82130746)) (q (ReplayFast.packedGroup 6 0x24564cb89149213265c48448ab932e22aa338c9b10ce111764d8845c92c326c44c747bb933a1eea338c9750ce1257e4bc86708c23258c308495d92be18424adc9610c2125664ad861092af257430845bb92ae16ea4aac9590b75254e4aa85ba910f254c2dd4003910e000a441c8830005085e0f48216a923058c0eac64f03a9523e2f3865b8c92196aa46c01706514ffe2f8864327fd522e0d2945982d2077a32fc6510cbd50c63009458a01b0e74806432383ea0c8a77dc5831df504ce01a813284a307ac12847058cae1c129bdc65726f54ede0fa93b6a6f319549bc537f8ca64dfa9b9c1f526e5082e0f7820a88ab10cc22a445b8866116a3e3c5870f8d0ef60f983bc828316240a0421f83e2087a331c6510cc5198632886608cbb194432e45a78b06169a2d0c5830b4116962c185a4898f10dc26344578866115a22cc43308b1146632985188ccb19443324471886a11c212fc1f304bd146e329851a8a2f194c28b451d8ca6147228fc6530a3d219e32a886690bf195442f48638caa218a194c1f506510cae0fa832a864f07d4193432583ea0c929aec1f526b90f2e0b683ca83c7195c0f141dd8cae07720efc65703bd078632b81e090c3195443048658caa2192207c40f2861262e0f9898a815b07cc05653778bee4ddaa44c0c3017a521e01093b902ce065aa42c641282b1944a0a5483807e13e2a40c0c70395079632b81e4a6c7195c9b1547f8e464792a3ec647018e071aa3dc1d30c1a143aa3cc01102b551de0b08fb4a8eb515c2434fb58bce19240c38a1f1f69501e0af9406a8e700e40455455828a5152a38c645018605640e3546f8c8a07240e5815902a651b605e8020a8d70d2c1a99256a8d3019c2455467921a22fa9f4c65727d1247e24a85d684a7094c48f4937937a25c449b5465929a26f2a31c46109b2121c9b5d36b126103869c2848481b7036c0708020a8c318fc2a784f6a8bf193c0af81d4a8bb14aca28492b935a24aaa2dc249041e1d2417054598ff60e7441854578312249a2c8c5810b2151563e79034a8a71b743708d6ea8a31184244544f8ff60e74416544d8fee20b2a25c43b0909222e00189651115060e0af8182a89302242b8812aa88f01bc0c340a38c9e0fc405153ab8caa4eaa9fbc46527ed511649688b6929b25c44a649398226229648c88a48313270449c417f831216c40bf54418caa51029ffc58327fd3be62c18ef8a8871b842f4807308c214bc24454418ece218aa1fc5c5287b1754416543b8ff21bb441454398bae20a437c8470a86f19543fb8860a6e34a1c1239370a86b019c25754338aae126aa18c65702ea06c40f24db78926175a1bac3f90ca236da1b9c3730baa0dd2a17c15f206950b60ab942b82da17d40cc53c18cae4f025ecc65117b150a60449380a84f4e0c0e35425818e04b2a11c08300fa00829eec30f085d4efe1f593a38346336a66fc583277d33762ff819899b70d9c66cc3af11fe24364dc890c99af160421d858e99a700e406848fd938223f2668c6410cae2f662fd8660967319149ee4a218ed65082266c4cd11f9167e2cf8cdd1442337c43b887519b2336c32886410cc619842b9941d0ace17bc2fd8b39012633446698cd717b201c421d87cb1fa24e8c7ec4951938225442dd54218ffa2004348541f8caa4fac20585d510c14ef62c193bca83b19442b685f70cb9506e0a181c8927f266c49f541980e2061aa0bc7ef070a4d9aa0ac5730cc5335620586571086335443053d5a70e4f52a09c3f907c61092a08c1a50805503e2c3862ca7ab10341e683cf06424f52a06c6cd0dfd502e04f8020a81303ac01054038abe14729f0c7fb10594da60388180999f195c6674ce18bc6151432d4cd58b9a1754667c3fd26d1231e48c88c68cbf18fc2b4865e8b3f4e2466c859f27c23382666c8c106ce24064d6890098b7060c50fc96b116b26b445a48518ff21fd4348459f90a21fdc8178ccf0b3e334c50f882d0b82171430085f30bf217f45ec8cd719b233443188cd50c92332c6668c5b0346057c0ea88bd1f69335632a85210a8614ac66d8cd509764fde3b28516999b332c62d865507d20fac432842d27c63332665c65527ed287e8178ccf0fee1954428837f073e0e6c6658bd9199a287c41485c50be617e466b8cd9028a4f0c62d93f78816218431581dea78705849fb4a1f90a2167c6698ccb073e2f6441393c3073633340b0837f205e333c9c48a1f19b2316c9fbc3eb280d4f0e0a181452805287e8178ccf0fee19544288a1f1442102c9fb8cd719be0f5c3e893c2a7d719542059362917b4fac45e54078bce19240d193f503a9167e9c48cd90c661fdc32a8851143e2884204859f10c22194668876f0bfa501437b8828a80b210441f86908b3f1fdc32a88510812218443286170c461d243b3877119be336c66a87230a72192c25a84610a1a24e44e0892f09ae10e421d8cd70be6167a456c5831159500e66b85a38b06190c2d154018b06168a9ffc4450b3d4ff606386470aa612ec27c53fb8d521cfa9fcc5830b3d25be4b8896e864704ec19153f78b06195443088650c2e210441f86c70b3e1ab434853f5a6da060a9f9c65508361d9c432409582e611a42eb40938126001404a50138de6404a442c6c70d5222129f1c2c306f5251e3b5876f0d2121469f98c5b10a20fa49f18ce1128e) (ReplayFast.packedGroup 6 0x566473388711cb1566643488771cb5564eac9959b2b324aac1419092ab37098c13c827721315666135826d214d564eac9923720e609c490f5593ab2641c413e9224ab2f098c13d8277258d5656135826f25dd564e133826520f1564613182792141563e09b8178a8f30014a3c558d808e50be35c820c993f327c4378c9c9357001c00b815a88f318c4a1744758b0211d44a2894f0dd225443eb89ab030a11e440c54a3819e0ad24e2c15f27ea517a4d7c0e9025526a60388fb48b5718dc25a80e10f0e528a2cac461138911d62c085ab0b2a26a40c288b10fae25444d78474935311dc240895113522062a6bc07129ad142e285885cab1718dc2c94491893e12442eb46c98d961b242eb557d8c62164aa4fc63709ba527c2c9557b86262dc2333c8110ccd3e9eabe8fa7067255eaac4c6b52b112416482894eab130aa4106557da3ea55f48ed459188761642ac3c7cf16d156163e0935cab071784a6487292b0325244dd8852aabf18e4aaf557f8876546aabec335232555ee1a791809f4f3e9c8e955798ab6198a7d3c33d23093e16abc8fa71eae0cf47c25579aaf23e3c1a78f4eaaf30ce419a8f62aaef095c1e755758082056aab9c94d11f1159e2b38662a75b0f5c9d655718f9e1f346225531828a457a81ed03d1f72041486e4efb835654c2226c44d02b23beaab7c76710c94f9e1cd93e6aadb22f4aa4556b8bfa1be4253555f82c21f44aaf5569800e0232ab3c401084d4f861cd93e0aacb1774a51428b8e2a0a2aa9ed5292a79558e2ad87690f615586a5e8512aabf0e0c81a555d8c2a19729edc8bf1182243445a818183024f6c0c38331075d511e1c99446aab71da42a8851aaab30164a395557828a3522aaac4370c59365eaaa8d96aaa355445fc4d979b32366c4348d96aaab55546d388711b45555643b886d1b49554e1ff876726f111d623a8818aaa321b45fd554f8aa21ec2aa6c30507f6109aaa5cd5b10da3572aa4c6310cb5551e3b28516aa8b10243b88864aa871b1ca025541873654fe4308865289a20c4420883f0d8e1aac348553d9b3221d46cb552990f654a2a9dc6b52a73010c10655378d6254d63878690aa671024430553190860f32a70c0d529c21442a97c25b079d043606a810caa5b03540e9552b8c8e18b2a6dc1a329b554a643c8da2aa4f01bc4e0552580de18d44e055238d661162a90c4710bad547e06a94a6aa3b163ca4f84deaa3718dc26c949f0b1d546621d9062aa2f20e44ac54e5a9ca074aa8ac67f0fbd544e35b8454aa2312fc27f550fa706008406081c6aa1b1efc3ef550b82d6023a433c84310cd54260b6819caa0f119428b550582d6065aa81c089032954062e185d5032d53fe0228456a9fb17540cc54fb808a1adc22d54f981aa075aa7bc4610a1903960728020a9eb012422d54f388b61acc27e54f181d603bc01054c188c253029bac55126e91c160b493e90e0a4ee2a77c7f710bd1f1e19087c6a9db1aec44454eb8a7e196aa74c5d50339539e2c986e912d2196aa72c5b90a1d538e1f581a32921521e0b59486a9c318340e954df88ca15ea670c5ef19c153762e8851ea73b10ec31b939d0b21536e1f7945ea9b3011422c54d782be03540c094d5916a52b2a69c09d01a1534632081caa99f17540ef54cd88c20354a56892b09114fde0a293f72991532e2fb8660a99318e40a287d10b25531e31384fea98b17c43ed844b27f1530e02a808ca98303544cb54bf90862182a5ec93f118552ee0a29034a97340cc0bf425984b20f3aa5bc09f01a152d62dd892d091152ce260875b0a2d52c6320941ca95f00ec046448b89164e169c2858ea95b230449e8996a95700e4068800f011952a62328518a94f118428754a5807e115a4cfc6b10e7d05de0bb899ea84f191c0639426a94710ec2c894a189ae527e49a894a81c318dc21d80e10b21527606181cea6d712149b584d6a9371904a1354998c821982a4bc16f0041525621d91fc938b254c4e2885ca9271adc22c47e78976145a3f0c7e70cee1f82a3dc5f90cc951de320866285fb4d6c12782fc92bf1834287488b9116257aa35c80310c1500e3568458a7ef40cc0c053978e36097a286c4b50a194d96270862c9fe71d2c2864fe788ca129a670c63d0cc127061c39476937300ec01f85a09367016c2eb49b1889e4fe24d6c6b10d6620a44d3c5d1094d267e0b88020933b149c391899b89ae14340c4892e93331f647f949978c9651ea0a4c3330291263e360899e930f17849b2498386a251aa4bcc55727ed25d6329940292e3192467041ff8d4e07fa04ac6570129223e34a888e915307cc454431b84563f9a0f6c1ed0635246611993968e3f079c38f41d78c9e075a18ec1ed06390c7e0f6831e842b07a410a421983d2086212ac1eb04a910fe218843e888310c422044438862110a2cac5810b29080e0f382028a1f192c28745938b02164a2c7c5810b1d076e32781da83a7193c0e941d98c9e076242ec64d10b9144e32585128a1b192c28645118c961442100c1e7040123ee48c88fa92b725c44ad4883934e220a48ec9b31239232e4d988ca92cb26cc4c34935933624d2451c99b11451eee4d687ba92a726b44a949579372255a498c9b9126123de4dc88f692b327044ac490b9382242a48bc9171331258e48b8982924b245c492489f92ca227a449c9651125))) (q (q (ReplayFast.packedGroup 6 0x8a41108f52ad631ee409a831cad5f1b34b56c059043d5aae1228ef0ad531c2439756a79eae3de41108f6aad4b00ec04756a3ad4621b44348d36ad47350c4388d38ad4334dc4368d44ad3f2394b4b569d80a25a4ab4dc051042d5a6636086e6ad2f014cb4947bb8f762572b4ac6c70ca6195438787970ee55a4e3628214ad2321c476e55498bb65522b47cb4f168e21b45a6568d842a5a2e373968992c6237ab43c05501e95a0eb418f911eea08e47a956858c0220c21a1c343068e49bab41d6831ef608f47a55683846a090c7ad532da4c24cb411c92e4ad0317f430080909133062cac740b7913202dab3fc02926b559f6466872e805f00bc9ad567b89324f22b3cc0530d8659de17b86bf042959d6b3a9155069a491ab3ac337066a44b2b38c4072b8d4c2e06281c48cbf17ec32f516588c214ac2875135a26a459492d833b26154936b388e6d0a563a4a8adc347066248ca89ad13522b60d1c9265135865e0cc489a5673ace60d1c1989250ace7497c19d930c9cd314f429885431cd159c629285371ce559be387873c8ec3015c0c5965e88d71d842358516acdb1274356803f08b50436294810caa3b1774a8e41398d521ac441440a58272029401048bd8b5a16e432d88bd03a959ae0ab86450bea1684a0086b728e2071ca3e80bd08b20224a438196a40f429c91b828725dd473601f86ad093a11623c5d20b239a1e2c9035669852a58aab33d66707020e0c5f55667980a0e1c678566582ae1682b1bc30f085524ce29b89329fdb33bc36d8ce49fb73fb411c822d048a3f6a7f6d637047e089c7f65637ac6e3f7ab31d245050642c2959d2b3258a49a413192eca5674acc132827724554ace91f826b256542ce8599269218609e497650b3a16642b413b907ea1670a0c13e923ea0a342cc9ae9050acc311cc21f54539faa467c112918ca72b167ca2993951b39597e01d8090a3af46048cc822723ad5926b2f9649213209bc83c564984ea5922b2fd0c524d609b4963565dacba09c4141922cacbb427c1359080acb7089c1169236acb35964b2d927104fe498ab2dc27704f64ccab2cd23925ea0a1497356578d6a0832827c033006e00bc827472b8f0e1a543955655acaa595c565853d1589595e2a1853715b5595657d8ac90a5a2b92a73c5db29cd594e4528972aca3538cab6c5db2ad9593e1898a48ac9b0c24215564ba0b209ac82a5649850e4892b23c043276559166a783131acd590e6de83eb1911590638d89a2ac7f253c47d8356ac7b48c493e8269248958ee842927d0502491267bc33b067a07e48bc8cfd0e4e33dab1cc26f224158de119920ea443477c1979186a12b4254910826f04da42d2910d25104ea41d284ad2bb24420a1c84a52a7a54e58dc96c826324a158de134826f24654a9e95d92a704f64882b1ac1f92c670e049235631ac6258cc92a834b225558ce1a4834722bd58c6987915506a6491ab17d62f20ea098c851562f84da099c919562da12a4a9c13c9220ac571ad49e5562983620f2415d81e0ac4f0124010562590ee2a1ab11c3e70855144628896218c0a196ab0fc86310ca2004a0245158f6614543d5561d808e169ab0dc04700961682b0cc64527f13526b0c87250e463522b0ccdd90e4e3542b0bc6452b415856700886d1bfd584e455814a8c13230c49f88c10c9e035423089530c12143ab08c1ab0395583e35887deac1b21d46f8560b864a1f143e18860a8130c9c77d4619abb618649b181a503c205640b99408ac131f7c35b85a0ac0f21a46fb560589860082b01c51d0a36174c31481e49df317c477c560190ea37d2affc40b085557f602080450b4152763228159293957ee0d281ca81b7576c06d546fa70651ba06dc0db0963576c0f181e102e612c2afcd42110c9562606e80e30041186632293632bb606942e2817303c2071c2d0809d008a00820e7c0432b1107160e28619039d50962b29424abef5014510c8611442218a4d4c545135157d61f1842aa04f210c81355f392c6234a499c43b08c218c449955f18c4e13daaf7c1b103c157b62e285d3095957ae13d9226abd321c443b8c58abcf1a143f153d787ae4f5aaf2d467075d51b6061946cabc7032c01055e18ae204b2aefc1a307ae20e466c55dd87d6058ca0b81a3120623140ed55db82de4d8a482c905282d57664398c4eabaf303c1898c20abab1b9c03c88931301574e28a857aaba3312c43d8c50ab9f21c443d8c52ab9b31344378c46ab97505cad3d5a729c540d60a29034ab93189c431549782e6525a7f9c539096a11847f943e187c210aaae3c0e703c156be31f95aeab8b0f4c2154cd986260fac66c9416ab87177c2f48c26ab8356ec33095bf8b86171466555bd9d0e56e64348e84ab6f56e4adb55bb8c32185c20594cf2b6956e6434886f178156de5e48875178556d6205886092671364a8d89331256204424245678c7e159aad9c5f70ade1992a5ac64b08c252d2ad8c92d0b7556be2b48662ab5b03cc0f0541782c6505aaafc1452abd56ae3428740ab53069c263862ca6230c4c1f583d72621569e4628902ab4b55840ed55a3834e0722ad0c1ab07c60722a8ec63708765472ab9c1452245505e1f59416a06b18e481a53f582c64fd4a4854d788c2535a1aac5932ae60d52acfd0b104da4adaacec61710c1566eab993ac9bcf1f343e58de6ab33) (ReplayFast.packedGroup 6 0x97c499c679001a098410684332cca1a1c345868f0d023dc462d8a5112662c0c57d87d1061e29543a296e32c7924ce21996651ee2294452382610d0e19e44998b0d160e1f447ed830f14aa2b343a28add2c7a1ca429b951d04f24c12499c26108661a1c33c87cf10ee21c45848b111fb60c3c8688acf15d629543a28adf2c7a10ec499827925f5295621984370c8e031c2b584f894a32bd4579887715dd292e31886391ee22c0a523c5db0bbe177457f8acd296215ba502ca870d0e1a2c34086791ee229ec43b8603265221b454543af828610ccb32830314a20f4c1f381b914aa292c5238a632ce220e431c87d1140a068c7b88a590bb63e142c9842d128a0fa4200890b2c9e0eba7c2c1a307320e7c5248cd914bd2946181868700363e14528825f018a10ac18182d1024a5c260c7842e9f0b003433c820a94a30c0c345801f065229440db82ab1f4e291a528c3030866599434386791f0a191c0df82ab14c629545288a4b148e1d143e883d7267b4cf49a784d521913e16181868b003e0ca40e59709018a19e4006820d1ece3e145235709860610dc343868b0b0a18b44249707881210aab82c0b103895c0e2f99618ae035c04391872914b95c0656d872514a15b7632396dcaccb1914b325461886610dca3056ff8bde18f49fc456f886610d434086790bee15bc37e84a6a19f10ec39490ceadfb294c533874b14b950f6a1e93eeadf718fc33056f9873e1fdcb4256f788661a2c33c85f52deb1f7c9fc56f3909218b2b6ec433086e031c27f556dac6245a4197913a9fb715c4b6e431b9fb655b418d9219046e3fd2b78c433086a17fc25655edabda4e02b77c585086a209440e85d6addb0c2421756eb80de3ed2b74c1f72c920a14b2e43c3878618b2b72c53b2a395b8e0fc8a34adc353e4960827b255153e6131826f25c52b4e200842a958f0fbca7c4ac5958a149429b8ac6958b2b4c2958ac4accb17d4b3256dd886610d4b28c0890bfe12a2868c55f2c6943368688811219958d621b84352a8d55b67ed9007247e0894943556b886610d4ab5522f83464a2a8aac5492ca1316e917887310f21a44b6f87750866003400f91d71622316c9f595bb283e50440d285c502d256845439373154a071c0e485a114022b04189838313460f9c57a814522aa0834531873f08464a9a62dc6550866007c58687f7205e0ca462d93138be619142d04c5b94362a1c57a87e50bb618c498986010bfa2804567814502be150ca739549222e0ccc62d5313a62655b2b19c5f30b4155b62c2801f086a00542eb882d073e05e28ebc87310f2475aa98c6010b0a10d43fd816d0bad475e348800d003e2c3458891d70fca056c994c39f0c0251328ebc691003e40bc19486550fee10cc2c284350be619140ab85d727f2475c1cd8405085a21941618372a3af28048178ac10fee2a1c006801f002a2a940bc83130706102c0d291d110ca078441182db0416475c520531d873e4fba989c39b10594a2eab681d4a1bf035486f5273a22e0cf4887522f8d2248bc53d52538e7e0f6439292c6a45f5b9434896df15fe003400f820b2dc62ad4194928b083e108c929922f24e62a6c18982ff14b258d451a5273886e10d41b987fb10ca2c143a582c12db9494e211841f001a082c17f82c314b228d41b981f915360c4cb19522f956a003400f801b002a49cc17f8f6d14b228d40fc922f0756494a939d32924e60cbc98e528b803e0ca455a96df15fe4a2c210931308022a6a989cab506260bfc52c83d5260e0e0451a528b801a082c219801508520e6c1cf821f146a2a6c18996e1160a1fdc581953110c20f5c2f98617251649249fc822710464c4ab71d02f2dc55b9634896df15fe003400f96e507360e7c193820b153629ec3ba8433001a007c00d8015160621ac58287f7205e102455a886108560c4c30b95310be616841f381bd0e7e3db484a8a58aa632c0c4fb8a7b001a007c57787e502b61f44a9856e787f610aa89ed14b2256088489e56e5885a1024b71cb052dc321ac58156df90f621d458156dd8a3e2b92454c0a111515b6e06f84c30a3159beb37873d0e22217ab6cc55d0cc55b5e31e85a0adab167422d56d38d8e1c5c34856d18bf25a8e3fb953e9ee319045ec4f67ad463d9c7b882771e8d3d9e1328f66ad473de47a5826b1edd59de1fd898a9a8b195432896a32cee351443b8d3aad9f3bd47bc56cd90de367a7bfc005001e03427adcf5b2d9a09dc1428f7ead9b3d2c13f8f5e840f01143598206ad971d8c3ae869096ef2e141f58b76acef19543289559ad46351a7d1cedb1dce3e464368ee89233014cb3b41e983d2246277ec11f2ab13bce77e8ef29edb07cc12f868700413d9e1318f569eb73e8c7bc827b1ead3d167b38f451eb6088c7b64f45846208f47a24f679ece3e441138f52ad933ca479882631e595b1e3579538ad8b3ca47a0827b1e615b0e7ba82811f253c46b618f0b1e2209dc78256c3ad863d2c13e8f56ad8709e41418f78ad83068ca2f56bf8d5e5af601e820cad7719f43a056ab8a0e2e9277acef5046e3d5a77ed6ab1dfa08dc7ad56ab84725aaab5cc6cf043d308e4368c229ef7128c04742a5962221c458141ed854a07b2779cf4b1de608fc7bd56b78d9a087ab5ac05900aa0b8ab59c0d51e293d96b598f751e96088c7b256b3ad663d1411a8f66ad67)) (q (ReplayFast.packedGroup 6 0x5e5699594a5202925764a9895c87170e441c58db2af270bbc8e557918cea19f437e578f808e082abc6c4a30e055e2e0239656af1319d433b8848af0f01140e6578582760ca2996d32d1161116624c89b908b15e0e2f6815f030956ae33b95aaaf0302b4316577f8e2a097abbec1ef03e60aaa26fc3e70e85136e26d860509bd5deebbd83ef07d6388abbdce5b07e23812b90c3ff2e421982a01c7750dba3fb224bc49728050f461e783d107f24d72bbcc7150e795dde185842eaeeb0f5c8fa57738b8617141bb57718f7e21225bbc6750d0a1f7a5b6cb7707de0fc45b6576f80aa022aa35c40528d55db68f2976ba24205f47eb576996c60bcc676417186e60dec0b88328aecf0bbc97e5765851a0392bb1c15f2a595d86b39916722725d7e197915caebb200c43242a385461d0abadc5bf0c595d6632a80ad014218b4420825eaeaf1ac435985a6aeab30041eb8c1a9413193c5045753abbe341aba8c3e307fe58da072c0a101a1037e06f80e4ae9f0c3c216574d8d72082aba5c3d71c095c5e112835699bf191466f9716ae93230445a939cae8f11b428f57458c8a18b2ba1c25705c95d063b480e90a355cfe0fc926eae7b101421553bd8c8a58249de573b814e0b9ab9cc3ff08555cde35d9538ae6b0ffc9bc522f87d648bab99c6150c520722b98c3e726155cbeab88c06ae5b05143e7958aae570c2c213572992160ec239ac7350d21000eb098002ae4f0c1421557258e5202d426e537f8aae4dfaae3c1a526c6078404e95c6ae472a7454f8020a9bf12b4a6f84aaae43170ca5f571f80b2023a49cc9730a7e24e2b8ec51b0a3e11942bf4d19969201c468c571b8f961f346f4571987b24ccab8bd3c90b4d5b5eaf79488abcf17d4af3446988d25b5ab8ac30308495c4e0d580c507ca072a9abc6db0dba2cfa9a8c4b501aa074ca5e850ea2ef4d5c8bb858d26a1515631b9454ae23054c0ac8020ae1f1c9c3948e5eaaeb0724aba81caae1b4904aca92b4aaef105442181ab07ca55da98ac1a9017e072a95dd2bb25924c6c1d49332a5774c5496383a525754c561d583a726295c2e21a85850bad56a600b85892b515aee5a886a92d755c06b3285f52926579aa43c5c5290d58fe15c82b706f558f62de85cb032d4c06b1e930104f6098c9685301a60a09bc95b52cfa6024d6413492cea5f358fcac552cba162163482552afa55e0a0413392caa55f4be413a92aeadeb19d433e87008283059c0a056f18b7a172c0cc54fd8b8653f2b76c6170c56071a4d7c3070abe26bab71d053208e09ec82556d9a5d24bcc2c6914e8c07022430196f0adaf12bc25486ad11115b5602a8039011d2e8e2ff966502ae12640cb45278a8214f42938ba2acf317a431d843b0f964e169c28484aa2f14e436d924ca6ff1da4a834a098346545a076c0ed26fd281e5038a090041593e50c8a1b004157be0b58081032d579e0ab93bc8827104caf754a98cea579a2acc0e90ab252a23fec8030ffa0c9a32ec5f70aaa1972b02c14501c1164631b8590ab8f05cc09b8020a88f08b4b3c50358fa240d266cc1a319b14fde2f093f6a73b17b4a23524d8bba4e72070c5dd01c126b635489ac9cd339a492654e78c62539a1a1c34b068556561319594930f0e0c4c34a698caa29a2ae1c6412db1532635b96d49133015c44c5481807a4ecaa1ec5ed2b854fa62f094c892f319544bc41ff83ce07fa996d3a528bd4bee0b48ccea3af17bcb6b50d18a3a146c2369604900320043fe940527e2218a247c05b091e11c24cdc4b51335267625a863b13393ea60b4819d27d2508a67bc4330d1619e432296f4952f12d48b24a698b0a10d430087f70bad29460d295c694970694b384a498d0e1a2c34786810cf2316c4388b0a875f179c2f08aee871310ccb32868b0cf21f941c48a49075e28a2524c3e327ba10ccb32868b0cf21f9497d8388940b191ca404389860610bc21683e30802291c7c284332cca1a2c33c87e507122812523c3e72dd9288eb808a6315be1c9c5844933948e29dc3e58a868c071a0433c87011fb61bf21c4c4332cca1a2c33c87e5075e3f6c3408a290e021a1c00d825f001a08341878603126629dc5438a6914461f2c1c4932c92673dc421996650d1619e43f2893314c621dc52c4a478f9e1f3457a46038cf210ccb32868b0fca1a1c3408a5f1266180a514c6012879281633c800d041a1a2c00f8329075e1a1c3408a290c062af45028aa094530ebc33c800d041a29440ca80672a0610ccb328a2914ee2a1c5388a2314de291c52587cb152d28a61d78679001a0834528819500ce540c345801f065210ccb32963114920c4c5608ab1155a2aac51487cd148e292c54bc53908761b842454a498d0e19e43a28a97154a292467b87d12e0249f2528c68b003e0ca455c8a7f153e28161899630875f10ccb32800d086e1a1c3458585003e006c33c8329075e098412f820d140a29441cf93890c024ca44248f850e8a43441ed91d72c9e5b8c31697011f163d7c19e8fa8adc707040df9648ac9f06e40db9648a5f7180434086790faa20b42ea94290dfd475e21b8585061e10bc41681b90382173431650d18c020e7c40481430d0e1a2c34786810cf22bd458185db15be475c3ea882d16121b5c37c85d5159e067429b806727393e1634386792dba295439f4a51940a1a1c00d83af04c2) (q (ReplayFast.packedGroup 6 0x60d2c51c8230d56545438058a1828a1102c4fc291279562763428328804b009434a84d5090210fa8b4c2952cad45868b09169069e44b2c4dc39f2d0962669b98860a1db1d2c87640f181e25d1ac4bd66d09fd625640195448de31bdc3789404b06b07640eb85b13069624ea18882d0d56623ac1ec189274a60f2288c8c30a2224fc2d68512b12321e460e54e181aa4e940c4895f07d221943a494e093631f6c2f989b0aafb316c58349ad8bfa26b2a20c40928811ffe2ed957c8f8f1ffc3e345918bba1642b6ac1152da957be2ff95eea87350eca1c44758bd611d22d5c52d0b5518262978608a8df5274a3754c18a5e5302245c5dd0915518e2919462949319645244e738a9215147395803b00613e20c0c071030158863fb9798a9bb3b3c9f48df8982321e472e4c09a9ba2192563cc1127ae302245ec3ef034603542998ac7117a5882c44c5e3311116de2db885cb113151406a9888b11f1f043f2588d80de340aab3c39b2acd622e3e88e50b1131184b1058878e7613fa417d66d007e116c35b882e906714cc4af430184ae0c04419586db0da3162c42c3cd0f8220a24cbc7370f65219e29980d50bc625c423089672c4206244cb4415882a219ac41c2b10cd20aaac40c28120f161fe00f800d02b52d165a280711a2961862ce9860b0fb0ed41bd587b8d621f92c3cc437086613fac3bcb4b00e2346ac3ac5890b0e0c9a2a9c7710aa561ce5df8879178961c6604886d180d61bec378e0310f237f2c37c87310da37eac36c87310da3142c35cc5710da3152c34d86910f221cc62c586998a221b462955d9abb2315ac33d37d059260eac32c3cf0c5a0aec15e85c70a3d3e46c3288791f21619677388731dd95d1e25d9746b0bf01bcc2f58638a92549ac30c99f09fd617e1c38186b0830e6caa6495f83124e9406a85b983b2075c2dc895ea7ab1034c2093d4b06f1794c1b585d8b8a0df2c2dc72909b95b6eb6d8020aaab1614aaa58598a56361abe9d7d31d69615e9c1862cb0ab13fc27d84bb0af9614e33c868b0fc5614635b84feb09f117caa3455381d2154cc26c4bb0a35612e4558920b09315242998e14b08f11442d0584589764dfaaadc0d30976556ac21c4f109ce145ac20c21b05cd60fe48e897cb07b0354a70d4e10b72144ac1dc4bb0a9a541ac1cc071022160de1c88182ac43230c9d2893f12ce588428758318a6618cc32d8967274a0624c1854eb8c6653aa235c551097611ac32984652966503c39b844726e9503e3489387281d60d6303865ab067200c2028864b06312d4a72c0d529c960be0e994e10c0e06244b3948eb05b0354c15c1d30a23230c9d2893f12ce1442aa3c4bb0aa2551ac14c4bb12f1609e2af954688f3051423c582588ca25d2a2ac39128a9608eac48124b04318a40e3540b8b9605aca05581f8e920b8aa74c5c329d109660d9825900414eee20693bab01f02c4c07480190022182c0ec26f2359606e16881150555532602494c8b0330a1c8e55817922e237aa49c5a129265002ba1c40d2e85605652682b4b027011c9d9581183ea07c41be580f824a04b406985210a1d6036115969cb01707d40f983c892eb03a43b48974b01324b44b6430d8e760c3415a448788c2148c243580780be087ac02c6b30d624fe2a22c185288a5142c01c6b30e7d12be2b884ae9ce319f439f45439ce2150c2958eb09ce339ec2988e70affb06acbfe5801880a5d3abffc71507795ff61f18a04a907191c314948327055fee31481caaff3057c9b781d2a8cf519c1d857f7825204b406e805500415fd62b5812cafe7057c0b18c0eafe300a410057ef818e04a2bf6cbb3172610ec5cf54f3a9e613e2bf5c56b02515fa639487231aad5f9e0d18ac68c2b55e43b2855b0c2a185c28b85d110bd5f9660b8523182553de29194f6afc71114b3257db811250921f2c3e52fb55f86a3c94aeaa0b59ac2fa81572cca06a40d384510042508ca824e6dafc239b43708d24afc31b7436d8d10afbf24744c8444f889e5bfabeec6472fb7033c0e54c25afb614d42a38c24afb72c5c2968b1aafb330a461d852f16415f5e0af9034afab15c43d957d38f9e378abe8d6652e02055c01f8194af9f10ec2ef86370b1d5f360a08020af871d9c3b88eb8af0f5994b80864502ae5e1a6f3d7c31bce37d2be5c7210f5d52f606a84b529790a4e14980e4af930984a5b44119006104443357c78d661152be2c5ff02ae1134af7966508665f12985c3e526155f169c1966aaf87379c3e78eccaf83156c3a357bf88c20382a25c53928955ef63b4851aa97b0764a5e85290a1d547e29d84b52a3d5e9696e828d257d5c4e3209712ae375e94b8d8dfa9bdf1f346f757bb91420442bdcc46129a95ede35986a9094d5ed640184192add16ce32784b501aa14a49a881d30b66255c45f57b18c2e5ec20bbc0bd018605da9fac15f27ea524419b8ccc92b323c4220450d896a06244ac85b30a195ece33d868d0fbd5ec631581ccaf5f01d40c357ad80865d32a8ac6732a295eae993834d24c15ea633c868b0fbd5e9e33b8806af4b5c6c3e78ed0af471b4c10f57a18cf21a0437e56f38d161a1c21b96f2af3f19e434086fa898710dc26193b89bdf1f2c6f7579d860a10babcdc28f0e855e66204956eabc30dec1b987ff06512f9604495e0963b2f940398b1caf2f115ca7f80490389) (ReplayFast.packedGroup 6 0x6406056871512fe097ac45c87718f54e362bd93ff0af9320e19793208ac336f4c458e6288a363942b085fb0fc25ea40ab84510d1a4ef25d1d9011905123e2c3832888a317ecb3281571746123c22896ed271a065a1f2c1ab07c9641e0aa80c3038d2e8e32098e50bf6599467b81572bce57f49de84eb31ba1a343df938d174564163e88e9ab20764046444c839906322a541c93315056406c808cc50fa232d2c80c7cd0f9e32da44ad05b01f23f2a03bc925112a01da641c7cb1905545636f8b90936705ac4d9448f8c8263942fd81572bce4ef44dc97012a2a1ef42a7848eb1ff1f446a15587ab0e45fabf8c275243d39c63398e70ab0f469c136905aa73f4e7cac389d4a817124c02d8470a71b19040b5940b2935123e32098e50bf6599467b93bd13721264247868d2e024e34275816b29351a9635297f095072bcc54187d1161963f60f881f305c55c6eb8d8ee71bf21f44767540b82ce502aac3c7cb2b0d63ee2b58496ab2b63ecacb9595255563ee91b926b04d248929b7c06f0bc24dbcb6057ab889a4e0c59c56d1902e5b428b0c23b045e48524c1d16113065eaac7ac34f248d626619c98b8a60f4c1c199834924914c1e92b833d260d5b46409934aab8f04ec9ae83f906513f0e202880331323f0aa09c53b199710ec2454bb588c214bc06a95a49767626c355932897630a74a404baf87720ca2407c5e90a5e24ac45a9451101e50625d6c39b0ff60dda5b7c7290e463632598c0412b8d27565988bb113aa64045da8bb3108621d4a208bae96c30e64a094b31a7122d845d649d7880e5c9a052c40b02d251640f18ccb0b8602924ead8fb175e2dbc59889d5080a63d24eacbaf0736275c4ea98fd2da22ecc43c8bacb1fb63d45d758fb96622dbc9ecc39b16f710049ec4b6f96622ec45d9886910ea2ed4bda8bae96c363ecc7f8bb496632decc7e8b3116de2d849eb8bb2b1fb63f45da9901b1fe2eb49c48bb110d22ecac7fc86d176563f6ae08bb3175a21dc5d8962110f22eba809d013107e53bac7dcbb32c422ebc43c9389175963e616282dd0f6163de9dc808182d602049c058f5976a4e244398bacb1e70dfc21758f18e6e1a42a49c9b92925500635487d4984f0fec12f4b8b8fee21925a2d7570b4e500427985f129b12c7658e8b4500ea01bc5c54b1d963a309ac77c4cf08fa10fac72c5fb0cc961ae13087408a971dec283854aafbf1ea4248870286df17141b78062ad530cec19f9192874b0ea48f483a5075646b2b4fc29d27950ea61d283a9235d5976bef843e89f71cec27d406380ca087c03185d692b323442c68958a4175a7c1005201a4021e0c3c6920aa403480c3bc9200a62f003c003808ea2bf063c0e25157a38208848cd434da62e0d348ab834f066a457a98bd3172cba49bc19f9248acbb0cdc1a89254a62f44ac89783392275455e1a69157067a45ca1a6c353069a0cec98b5649989a312c4348c48abd357a4c355613ac2621c443b8bc8ac272ef44348bba91cf003c003808a913f5924b2e828904e641c2101c77b2d51079ebb78055291603d2059c193094a024a001c3530b1a079c3518431113e080c00180b331ca052a44fc58d2c26233a24fc827093e1c0a06cc09b04a2036444f88e68cdf0d7433758ed84460802b01c41b0ee203ccb0154198bd65062ad6c6330a7e523a7d4c3e7019e57ea0eec4072b5906b60b4819d1f5204740d681dcb1d713242c5843b2f2e3f42c74cfcb0f263f52a5cc14529724fa2a85c1992a160652c73c1572c2d6396c258442b1c704d40a354df8bf2537c2bf557b96fa55ec5b158e18036003406858df8032002c06858dd8d6e53622fcc5fd0bf215fac6dc4c10a3d635ec6b887b10ee34fac6cc65931623892c6bcd3d10f2350ac6accc710da3312c69c1570329634655a8a9b15fe2c0c53d95df1425633e43a8e54b19b293410586af0959632e71098b190ee21d470e58ad90f63302087d653021d5a6ec5698b083cb105c0d894bf26f2175416a81e48cdf2204098969b0cde0c72c64c87710d221d476f58c78cd20ac49d951dfa3be46ac1d591d0b18b05a43fb8cca814b06740cc805500760292a01c87110ee380a7f6d4031fda1b846e458c38f820c92c60c1a302c60fac0ed57eb818e5faac5fc69903d210fc48e88d6b1431a9c465891d31420802c5ed18504c646b2c40d88105a20aaac40c0470cd20b441585207a40e6202b9dd73b04bd62ee38e825eb17362e492a931706824c3ac5cd8b924de0cbc99358b9865a0cd49305857832a06740aa85cb0b9e05acc2b46838d061a040e581c50c4a187c0d493b902d61b22739c5331ce562de32b81a52aa958261ea831303f249222d1c5f50c8658242d1542d873250b2aa0c405100617ccaa054d3834a57eca6981dcb16b180441651338fca58cc3ef507d807a413e357820a805b413c0169047006a41f2016c02d006244cac59d23524ba08b490958b1a2fe460c121918ca25b44b419f9260b15f06940f05207b15e481c13b82792189481ec5790af0506481ac57c285050e09ec8535881b15e62048398289240d620613f9880b15f4904840827d24d562b6c568239046a478ac56d1c9047a46faa90d193221e16348c446d38da65482c55c7f106d162a63df97890fc93f9e2a68fe6b14f160c2c387e4b0731514c1c58a58a6620cc288983592ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3436080690dca46044bd83bb12c2134c424421182ca5b24130824b1e56469c8be8277235a06f40e181bb222600cc9e787450d261aa435886b3236a46ec8d8823906a6163410088cf11a222ac478814d112e05ec239848129563f220b2c1cf049501a63dc86a3086207ac01a81350b1a052c4ea88a7115e1404098845d0ce224944158255063a059410887f308c604cc44b87d3075617a4034853b0db2122449388fd10260da2125c26128e251a4a62869d1e823cfc8db81eb04ca098c8f8918f037a070c0219121296e0344a178017013a483466f957f21d653b48ec91fd026a1ee419f84310d46163401a89d5029603fc45388af1fae04c4492882b2d7e0c7c44b87d3240a092c36c86708d3b098413f827b04d245f479691ad1e56010c0de81c301a2444ca5b8017285e337c8dd869d2afe46a4aae833f0e5254e46e886bb0b1a46c2abfc3bb0f8a0ca2aaed11319be46ec33594ed23615316a389469234e472c137827322fe08148e0466b8b1a00d433554bf87760ca2335c1350f720cfc3355471a8e20a0413a91a6a8e346dc13391caa8d3416c834826920b116969d785a4a3f35c0422b45558bee1554aae95068b7324ec45f85b8a0cb19140e34fa9adda2182734d4af011a00e40e34e2993665a9267eccfd0b21389e1cd842c8097012cb0e4e258732200c1bd44d988c212d4c0784d89c3b10242164e1988c214bc2894e15896a5c92707c4072915382e4368b689c0f18c431a8dec9b5f102ca454cfd928a0624a7b4c938fee52fa604d5c91811302e3ea98b50dae64225b9c5e90f9655fa54fc409073e1804a9f4a9d8502407a3ffc14513891a0e21d872923f9104e0738412817f36bc7138259192602fc60587ff1c3a1a0c5b9815f153a2a7c43b886d1c4a38a43fb8cfd1716218430b862b107e0c0caa28947085610b41f3837f322e355c81a81f91c3251c44d894c5276615d4734918a99fb389c3ff8e1d10da102471447ff9c4e1a0c5b98641271e382c9c48e2504b2324c3ff8e292e4233847038e192b5e570c2c086390f96383c70a97cf096a28244a246839c4e1a0c3ff8e288d0710243414cd185d663ca4dbd3890edb0e8421646839c4e096464980bf1816057c3ff8e290eda386460586831b5d1ffe43688691c3a4e24712476d8c8a2a7454f865519c262c471285f30fee2e2c3ff88610eda18ac4cc940527f21ab441447ff84b2324c70a80d5017e302c0af9389205e2e2c70e8e070e92179cc2481a33055096605f8c0b153a2a7c12c936302ba389c6d786830c323862341d035071a33f2228c6730d8e1f944144259881638a43ff93891c4a570471488691c4d06a62e29498817f64943418e1908a2383c05f8e0b087606a432c857f16e614fc8fc94ff2f2e41941f380b51aad02fe05f8c9302d24fac7d48e28817f114470781a916e614fc3418e19017e050ca738daf0fa2389a05fc6831c32114470781a916e614fcaa4896912ce17fc2ed95ef136e185c7138cd1038a096405f80cb2e46059c0cc839f31b109660e28e2708a2383c54e8a9f1aae646c3a197e9073e47c40ca819907b200e40b38e0707f60962668ce2708a2383c0d48b7303860f9c26f8d572fd202d483449b788a2383c3418e190c6e1604ad08e071b5e389c5048839136e1ba431b87d107ae163c26588528d07114470781a916e62a7454f81570c8a17d467e99250cb214fc341844d2bde4e0cbd581c707ce137c1028d571b5e07e48c787291c4d1a0e5b98e0b0afe524c0398fd288a306a45b9868302ae5994bf184391c16114470e85e30a8a389c43688770c6a38a4712865b073e5be44b581950dae24aca344451abce19449c484508d07191c54e8a9f17b23874713886d10ee38a471287f72df20e7c3008bb319a20f9c06793150d060714c7b86fe99a3191c5ec8e1d19a2324c71388771c4a21b471487f7176640bc70396f92652195454e8a9f2b16648c3f286290c561a14c8f899f312d562e300839f019a03044a698a70fca26cc3e0938327725f327d4c86d1c4d197e3238fa883532a7454f81a92a0a197a668c16927d6334471487ff9c4e21b470e41a9b236383cc928a9d153e0e7c4de81a90c8a386452387fe937b180405e80c3129a01f4a1193b902ce4fba4a6d48703391ffe300839f0bb618dc6ab8e272fd221b4714902f289a381c3e483d91072214c4de894d2b16163c0a1843b2a06382a0d4ca9d153e36bc0d481cb038e59ac1e983e307ce050c70c8e071c4e5fa431b88390fa2214c4de894d0b221ffc70595b31c3906a654e8a9f0c5218ac0d381a92846647cc8dd91b324b3dc470e591bb2363892c8fc39f0c02615a32fca9d153e191cbfe80c70cbe381c70e99211926647c1cf8601324618a431581a70352508cc2b59238c020e7c70c85db0c6236bc2c081c70286389c3e8859310da25147148a090caa51343fb84b31766629c3f287bf0c5964860638647034a1c140e3591f9c4a197cc8d8e1cb23b5414be29700b23721dc7135919873e53a4c5a5917873633f21f2c64707c95fee32397fb09fd645635c978eb227175c24a819cb22307d40f88372882f21cc4358d38879f06c44218417079d5a2610a96890dc9643e8d391c104d645fac86c5372a91642e5e3886d1771624e3fd839d0c02624ac3ad87526ba1f143165909a9fa53a40a180672499) (ReplayFast.packedGroup 6 0x1804a85425388f6120434f84391bd62d9c8eb81131be6228c4b689710c6a18cc3958253088508ee82a86d723265484220420183ce12040fb8439004a09d4134869d04761634100823b0dae2ec47d58fcd088320541a583970faa37aa1cbc1c30b4d0b1660288ad17fd08ee8e78bb11fb1085e08f81231fa5079e0fb802504ea09a404f81e722fe0806102905a83cf07dc100820503cd07a608f80591dfa087c047816d19b9079e01281f704021a7c13a870b04c21a749d98bb120da011c7d5904503ce246c440896103d2415c15f82c320c2263c835420183ee009413a809f20aa08048bd823b0582436c04d869f0e160afc161918723221ddc16284d10996085c0de910f23221b048c3823b1e463c9c21c843103d611040f3858b2a4213944bd89610ce20e5c41d875089cb464436086e3075b20243f0439783d614044b0867104aa1d441d583ad10b61eea162c69f087e1c2c10bc91b12c2263a100c09f042e3f141198200842f0b1404f802504ea41540fb811f042e1fca0a3c039023e0274b6a82c9028e60ec068421784ea415401c86c30dae10e4130837f0462085c9d490db013a5b5402a976f01a217fc0de90251fce03d2162c09f004a09d482a81f7047700d40de910e842f1a7c46b955d11bd0806361848100561a7cc5f81e90e4e5a2a0fbc721013e085ca76414d8086118a012c09f0e4209848be8201047646ac0a691b1004a027c8be82610d3a46ec34f8473276608149e580050012011c01e90590ce619dc35791131f9213548da858d03ce246c440813103ee46ec1628233232a087c1ac836d2d6246a2162cce727fe33aa11dc14d004a027c8be826106fe1a748dd93b32796011c01e86af22263f24af691b50696091c0be8bda842f0984100d647063d079e01a8896829b027c8be804b84c24eba012c09f22fa098401287312369009604f917d04c2604c0a68fc9013e45f413093af23621204889964720b21354012891b11024ecc004824d279646ec33b858d03ce012c0fbc33f23520c9c1ac836d232a01443618233042d012e6e28dc30c86012a0f3d1131f9246ac0ca817d06962ff20a6c09f22fa052e1309480813f1c844c0827b04de469c211809e8293015c0c6808a828f0b140f34133844e1b0c029968c825f00e4130809311ce11cc24e80d12b16132421f409f83ee55fc13d826f234e0a1c82c823b1f92047c01c86a10e423cfc4c08261115e4e6c0198347026646cc0a3809f2b16133c09788d111e2110c21f858b08e611ec3f091b51042542c049412f823e00e410098ed047a46548da96af00b23bf40b6808f094a066204fc3470066027c10098ed047a46548da96af1dfa50acb36409f919e22ac35b83470066047c01c8f2d038606ec04f80d109ca18b43df87e50b16052c097813523520eec9db414784de1c84350827b234e0a1c82c823b1f9207dcabf88af026646cc9cd83470066047ca5f81470292337c11e88150f12080446989630dca1b0c3609195058646e20a3c26f050e41643908981297e070c457939b068e07dcac585a70b1a051a0a4d66d093a579c0494147909637b2099d39b023e051ca5f8347006600e479f898103ee098409980d1029a003c8fe849923f20232099c1bb03863cb426484eb09c6562c316858d026624840a488ab2352052c1dd87c5025e0ca20a3d39b068e00cc08f80391e5a3cfc4c081f704c2070c0dd809f01a2132427584e32b1618b43df91330d56337c11e83970402004409788cf11a222ac4788147087e05ec2398e68813f070c79680170182027c3df8397236a47343559132872f1efc1a38033047a08044678909083e0f8c8d78329102e46a41ad8396915f09bc14390590e4206f44c0423b84de0a1c82c87211302572411d88aeab9309ec13791a70e42108c4c0423b83ee55fc0be83470476050c033819517b5562e8fe9188aaff460c13791aaaabb24744b1843f0e4e1b9a18fc31f20be41641399068a9db45f48c78273230952fe8dd826f24193cfe795826f1e7d47f68fe826f23614e6eb1c9112a3b34e6c21d8fd099bf46d4137920493032604142981c930346dc13591f092b31b0cb4448af837a444a415d7852742071a3f9c42323051f4e3e9917d050646b23e9c27104da46123dcc6850fc91c36bc781c48db30984b1546a58d725a7a34ec6b90ccf09849e5459796ee1d1229dd1b504e247ba269c04708c709849d9431f863e46dc13891f0863f0a2413a91ac841308248f3881724110826409881123c501a6034820904220984b15824a8423084482c826320a9084613c826722f90826034824b234e416c130826d2c5645fa0b2c0b9285e1f9489985972c3501a6125826102ca5b24108831f08c6070c0dd80690411118ec878265317901a618f81c300d10c7e79782631e4901a60de831f0d6601a48c4826323890c7e88a8263221d01a635886a90d26098401a8069239e45fc8e48353029a3f2c11f86a5090225620a6c58d06a600d401c80d1262e239c239817b112e612c0a6406984c21d0c0de97570d661ac435486930cee098c8c691932a422754176831f1f8a00e406894b700d2005c19f94bf23010c7e01a87750902225c47889810ccd01a613081bd2eae1acc35882632a42275417691930d5246343a187750d2619dc33a80d1296e025c04e90db0206462c3cc91911022)) (q (ReplayFast.packedGroup 6 0x125603d8f710741122e5fa887517f110e66c78d9110ea3632218cd711ae621d46b74375834a57eca69804103910b166ac8d5510ee356a129c53f2a4d086631b941280f7167c1bf839904a6100424a82c51a9e368c03d8d9d10d6369440195c128d65d74aa28c790c2e1d246c2821916ae01bc17980d50a6a5384bdd4219a71e3384ad78d711b1e08646bd407b9b46353c2cf848b00f50c7e6708d8e858b0e6412984950b3e0b1418f8da710de367ca088c7b02be10e46c3843106be4e7445893a503120dd221cc3050ed2156cab187af0aaa5bd435483bb8ace1d121bac15f298252c46b9431f84a60e6424a82c50bda167c1bf837510065704aa28c7b1b0e10c45ac80d507750b162f6859f06fe21d4434831f1b420dd440195c11aca551463b8d8308722d5403780d505890c7e434837f2f6a504418f8c7c892b2fdc5fc887510d22fd4bda8bfa891701bc67094b91b1d0c7e670831e88bb36244348d86887356cc670859f06fe21d4434848b08ba01d421c94851a9910e60a293e920665e0a218c253282256ccad78ce10b3e125421c8430892b35446c88d731afa051403a86e10a46493221ccce10b3e0dfc43a88690872122e6c68d93282a185ca35443982be56ccad7845d00ea10e222ed4851add10e6370843908831484a3b443988c217b4a2296792aad10c663d8c73174631c463786390a4610ec03a86e109150eee6b48b5918f60e5e03782c4872b31f44348c7a86bf2d6c4348b58863f057c12ac09b1b4d094ea9e8d9704aa094a162c1a32ff1095612a97b51b29095643b97b51b39094ebda8d9e84770c4c9d141178346045a10cc14519f907de319865a83d718cca474117a7ea336a04fc1390e89026e6c990351aa501eea428b5680ef1aa43cb873e806b1c3c3cd899e804b027c03d872129da009413a905503d609a48bf957f037a443c385841f07c6461c01a918107560d6c198809b1b520b041b94035813e01ec012827520aa00d48c4826922fe1c84a76821904c207ac1f1841f0376070c7948f2503ee011404e811701a201dc27587c506520c9400895db01ea0b0416487e70ba205c210cc0450f0e1e348c6918b042f13ac24b41f7a1b6461c13a9055008a09a48bf8f291e4a0984182830300ee189c3e28329064a005c06884eb231607b442487192322146c28388591d8107b6bae8803058605c204dd18707560cc404d417d8d5a536204dd0db0136461c1ad81ed04a901ee0f58035004a09d4134807b0096471483191e104c2010ca1791ff037a44741a596c723f620545d88fd1032a05f43ea8c0480f700d401282730e42098418f973723d5009e0be802700f507ae01a802504ea09a4139809f0e4209840f594ed275e47aa0f5c23b040a4ebc83141138bae0dc4bd14077808a22eca5b4035804a09d4134809f04c207dc089803504761cc41029066806b00d4033811303ee0094134809f042e45fcabf918d0432443c0ca817d03d645ec16090db00ee462c3d4841f0586461c8c888590ef2314c6018be917160e3c6274077809e00ac34f847d31de040403b41eb84ea4154134917f005610e4218910f02fa07ac8c08253232654841cb834b17fd094e35587c1038644ca0f5c22f02fa04d419881eb120e0d741ca41eb83d6436c160917b045e19ba10cc09f042e009413a9055037a07da0f5c1eb0136013c22e4217806a044c0fb802504ea079c83381bd04c2010ca17920923c6019c21c911f032a05f41a5858d04120b120f3c2610e6104be13096c6806b044c0fb802504ea09a41308035025e3eacb638fd4825f0984b5f8bb1239100d6130809f004a09a413a81f704a645fc82a8fc5028e027c089918d004a1c2c34f81f704d245fc13a905503ce128c8c584cf08e600e408f843103d6436c04d812f00ae022c0c5816d02ce443cb57803522f610fc029891b0a02117412a81350746248c8c0412f813e044c8c680250e161a7c0fb826922fe09d482a81e70946462c252957f025e1e3410b81bd0331085e08f841f230e00e40458efd002245ec1f1835f2bc202fa097c113013e4634012870b0d3e07dc134917f04ea41540f384a51e4a125479485d70d92436c251918b0072047c39087750f3e464428381bd221e53f40f4803522f604bc362891b12c21d4a0f3c039023e3ca4792843103d6024c04796d50022013402c816b21b606f48bd93ef0136443ca7e8703006a5f7c3ba879f2316464428386c50ea6264c4c893d1110625dc9e68219026a1ed412a835923020e8c195411383ee009413a8269013e09840f38481042e044c129c23b040a4ecc01e8faa8477108c8bf4217842e06f482a4217842e06f482d4217976206f47d542018bea4fe2089c1e7090207dc0128269013e044c8878fc117624452089c09f004a09d4100905503ce12047e2847b04d245fc10b957f23163ca4792803508e607dc21c826104761104089833123021f0412987e107765994a5543bb9f8a168c04942538f8200e40e181bb04a6138c31683bb06520c94008900d0119094e01c80d12956005c80688f28227098413a905508f61204134917f042e3f1401c84730e16094c2c587e102264c5c06844cba9fa5a12089c27520aa462c27782690f0e4e2c82a917f042e0c145b28df10226594caa44441902e55fa129d05509023f1401c847b22fe085c23982530126) (q (ReplayFast.packedGroup 6 0x2fcc6a5838d112e31d40af8d99014a366c4358d95106e01ec182842f085a0f4c1f183e90802358c6aa81a306261fc466d48bba022107c457d0011fde08847f148ad82865c1244bcd99014a366c4358d95110701ec42dc3051077101c216481586520dda2a9cb5b0a8a35d2272c089285202040ca81672c4d029640a883b09ca2984531807b10b6367ca9487f7014a31ec20595bf2a7d029642d8d9f014a2d64441853d0a6235f42a98d86910702945ac885b1b3e54a48178d692a92259c9d294e31ab6101403d93d2814b216c6cf95290fee18c42a480a518f655244b394e12a8a361a052c7f714c2298c03d840b014a56d45fc87bb291e078c2168d7312e6034c17588a53071216e42d849518f5216e42d8bf9112e2d64bda8d5b02c201ec44187e90fde409c6d18d6927ca0fac0d18d7311571514945489790b62fe4bda8d5b0bb601ecba783e907fe102c6b48c7b034635441c187fe90b75ed442d8d5b14c2298c03d80a5265231ec6d187ef11062d641878e1c9107220caa98d689107058c2ed85810c920fac0d194e325162304299853f12a6361cc278d7c90b7162cb1087e0907713946c88a6114c601ec41d8da30fee17cc7df87d91062354481795411ad2356c19283131aa217cc3228a6114c6216c5fc966502ae4c740ca816702d626e4a8791cc90b70e0c8e8483b89ca205443d81e11b3d20562728d988deb1bd44cb47f3802a007c0bc970a8fcf1f440a293e90706566a3ddc7f70bfa1bc44184789a52a08e4940476b8bba164a395d1611fe11b8e2b284fc8b471fdc5c5954310c1139603d85a30dc621e420484e50fee58843008a5b14ba54fa272c6e310f201ec04d84e48dc7168c03d809b0dc51c663fb90132d091b8e52c8a571b2a54f4338c7f7153d168e03d85a308325ed4401975d32221b8c52c8d950ce254f2371c07b08326444bae88032f6a21e443b8d9d14ba19c6a9f85c527c610b22d1c07b0b4621e443b809b081201ec6ce8bf51aae296c52e87f7205e0584a9f95451aca17f42f98d831ade363429595bf245e31da2d1c07b14ae29646aa8bf302c207846ca953d205e10243fb8d63171654fcaa287490bfa36046b695bf085a31d418181a307d62ed45a941e180f6026e1828e1c80f71e24395807b01361fdc813859f06fe0e7c1cd84092c425514430960b0c5607846cc8a6314c22fe46ad8d511b3e361c0b085310b4631ecb3885a716b2364431896ea8b470c4c1f591d483c3026c03d87f70812218441f862b0c462e2c3b5876f0736409cb0595452c420e7c3c4872b0b3e0dfc33886e30b46316c43c867917e6355418981e118ea4c441f5842325aa1e3c3c9931b00ee4c620f0c59f2ce22d4c179859f2ce22d4c037876f081219542d393eb2bb607846c5836f059253c40a28fff007600f489e46719b2a2fd46ab8d830c6a058438c8a4b0ce22d523c4c72b00f6026c3fb90271ac635a443c96211ac91cae9c4807a8e3335346ab8d6527ae31da385c43b28c51b8e52b887914c1168e6a588791aa1115e2c485830c4a55d21b3c1a704ab00ec0ad40498092115a04dc07b271201ec1cd85a32a96168c03d839f2aa2168c12a836706fe179c0b086e314ce29946a98c7d16b6369c43c863501364f5c6d08d6b061e0f8cbfe9617085651bc6bf814307d2060c45888b5274a25ac0ec948f01a6148429b812b00fe35d2371c5a30bce09541b3837f10da21cc63d8d511b3e2d6408b8d690cdf0fec1f19636822f0fc43f88161107a0c4c08b436786fe1b8c0b0859f0c3222c49d288fd0cde22d44b595ad0e161c6443c886d0c6a3684b7589a906ce14cc6ba862926fe362238cc6e302c2167c30c88b1116a25acad6837f274a23f4337870b1b4e0fec2cf8619116223f43eb816106fe21cc3f88c7b07e21c6410798aa8e3326fc9d285e70c9220cca2f81d90c0e182c30780d32dd6255442e852108be1d2428e82e7060a360a385d3a51ad631b46af887307e220cc6b281d92ab63582337d4e318fa31ac3f8866e8dc701ec1cf955084ab09542d1466f87da4d9a30cc5e708d70584c2f43678c6a05845328a6704a65bac4d4809b1afe14cc6ba864308d5095603d86e306ce0952235c46b1b110d9e03d839b073e167c1bf886d10e619bc2038d5b14c629845fc8d511ad21fc40b0831306ce294430c890316b2364445c806f130d19be203866e8dc7101c03d839b04aa21b443986e30cdf19bc6cf46e39ab60fb46b44255880e0e6c1cf837f1aba299c5328bfb02c2186412a46718a665baa2d1c07b073635546cd85a307d20fb46b18d9910d63654337c3052be9168e6cc8d9b0b4631d403d886b1b2a13441cd8d55073e2fcc0b08d9b0fe2352c52c8a5706fe358c189836711fe1ba49f48d8b0b4f101c30c45a380f60e6c6aa839f17e605843f88d4b06fe0fc46cc883710d636542688d630aab0c4c0d183d719b513461f184a4892b102ca2093f30c56533a162c1632b4e0d9a03dc49500f6365ca9e82c5081215546d18d9f060a5104ab79553085620d431585d51ad20f4c0ef8d5119b213422aac4951b2e102403d82c52a7a0dfc2728305288255bcaa9842b106a18ac2ea87e907a6077c268855510ee358caef8d4a8aab058c6b39645277d13966ce88771b29134663c988b18e9078e0f181e10baa18acada44a5860a5b9a24bc5572a0d) (ReplayFast.packedGroup 6 0x369421c848b9b3a21ac6d1443988722d5c0528f710c8252645fb94b12af2198c2ec85671ae236142908d7b00e21184a8f843b28e910e6a4280a4886325444a297ce87bb0354297846102be5354a0c41e183c2155406f80a500f610c46d18d9d07ba2d5cad7843887bb037c2188d9d014a570463c8555091618fc5ec83dd17ee153c6c284c126ee35c2260c0d502be151cbdc94188917037c2188d9d1b46155403d84398e8651fc6bd44318aaa0294ae080df09821d6c3698883086210e4245815f283222c49d2818929821dac44bd5450b8652623b5c76b1b05220e22a80a48ed721d46c344558bee526221cc0df086202942aa807b17b2338431f84390b2610ec22a475b81be0294ad795b319c2164c218843908761d6c245870300f60294ad795b319c21dac2aa80df272a4caa3b5c049294a06523adc0df014a56cc2188ce1087256bc2c9843b0aaa01ec2cf8703272a01d4bca4455a3c2544c22a86ad04111b4e5aa887516b1155606f86d3014a1d6c2fd8bf70aaa01ec3b58d59070e167a3b5c5c50b8610149f1975c8eb7526405246d3814a52640f080a50bf6122c1c9859e8b2735f443a8d788aab01ec70e45538c7e2f62260cc7b10ea31da1fcd61b285d0f7633180a4843317ac03894cc82a30f7436940e18bba10ec29184612709037e9c480a58b3e03846cc80a51b3621ac6ca8837112e365c300807b01be62d49f087e91aaa352c1c0821918ea0fc40a8823b82c6155210cc0a500f603846cc8d9b10d6216c6ca40df814a03846cd8d97112e037c8068d55263a05a463a83f10fe2154c03d81952d7e059c0ae859f1b3221ac6ca88371a9623cc1c09675047605464678d6281bf02946cb855310361f240708d991b3621ac6ca86f91ada1bcc2cf821900f6225c300899702865634441842f085a3d941e983e91a96629c1fc8d550fe20e0447b8b5301be067445d815d02a213040ab8d8a898318e43b54151870225144a788fd11f65c5cc5540df8de6629c0a1881b0f921be46b68d99106e296452b86010076062c4d985d708e2157c06f87d91b1618e42ee8593128a25244df89bb10ba214c3a497ca81bf157c34887e509821d6c0a880df0a3523de7b280f700e638a445743f982da0de41fc88d4910702940708d991b3621ac1828d948aa703846cc80a51b3621ac6ca8305112e01ec0528d97313653f40a187d50f920384a188d550fea1fa42cf8d991b3621ac6ca8837085a0fa46a583810aa61ac43d5874910ba270c47b93ad07f6358a2a9c1570fc9086603d80a501c236646cd886b1b2a2dec2a9807b014a365c44b860101c236646cd886b1b2a265c10c455380f602946cb88970c0203846cc8d9b10d636544cb895481c3029444b8d970c0201ec48d85531b4e24844cb80e111062556c4d94310baa087c02c819c9107038403d8601132e0c144848219843e5abc0b5819c81c30c146b9895501c22d64290807b0c02265c5308a63085a0fa410c98b50faa17443fa94fd29d21bcc3ce86912d4a0154c6d8d87035a216c63d421980f610b41f4859f1ae601cc29087c9049a220c63d81ad2d36361c36b85511afa0864be88d90835b0354c44883330690386290859f0ad635f40d6824d01c106b603d8c0b2bce3642070c55f1b0e01ec216856b1afa298c5308601035a31ec21785e312da1b5c3ce846107d20f4c29083fb1ad220f40d180e1032a019c08e945105c6249c124972881c3050c07081571b2125b603d969a92ab01ec30089971ae6167c4b98b59061e2554216899112da09344bb49978ff21bb4418496d8802087c16b807d025525562cf8d73061e264403d8a6114c614dc2958d7d1b0e25544b6499180f629845318601316a1f549f0943b0ba21fd4a7e94e90de61a4405c96af296661644bb49739ae6167c300807b0a8a01cc4c887d527c20c144b9859f12ee5abc7e9499194c2298c18289913136264e3fc87f5120d26462cf8d7300e6151403d89731fa625dc48496ae92ef25dc96f92930442496a4bbc977247a08a490b4977844608d49424973ad7e0262490c0a512360c1403d80a51b2e246c37c87d5112e4f942ea931d2b1a5a6c2cf49078f6654dc3d84553814a21b431a891b112e365c300890727ce50c49f08d750dae1f2449085530a6e14ac6bf8d89201a2556a6493fc92434f9c6ba85e30cb625ac49585e30ff605b4300900d0796050c03394e728a212246c98d8908be160c32985d6920f167c052886d120e31f444b807b1aba24844aa8973014a225c43689070c6a246c6cb807b29fa4f946ba85e318fa01ec32d8967274a538c4678d6a92ab029444b886d120e31f45328a671236365c03d852112e653f44aa93e51b1225b42a949739aba56340a78d5311e60e049eb91d1230635ac19a83e323b925b698e81950ba6059c0b580832db52556052891b1b2e225c03d852b1aea53f49f24921814a225c6cb807b316a53f4052891b10da167c0528d97112e01ecc5a87f51aba055c4678d931aa64d746b587d107020c4c9874907814a220c48d4897814a225c483891b923621b443c8da09237369c4398d9e920f029444b89071aa621b46a84907814a225caa8891b00f6233c42d890692370c1403d8909880210b2483c5e7120e21b46b48d5b18f6045e1c18116920f369c6b58d5d27ae31f244bc8970b3d233e1f1954c912f)))) (q (q (ReplayFast.packedGroup 6 0x28bc9c4819f14462a2c07b84330d0e006c00a8849150e28042f38a9f0c5e181c31898b715ea03d4571963307de0354b5990df02862a444e2832d21c52a7e2f38533001a007c00d8015291e22f44b3964f11fa504455287f107da1172545ca03160a2a2c588853307461a1c34586351092523c4b38969274a1ba49f48af70c8a62dc50e8a4783465d8a522cc5b13f5288e54f8a2313d24e24343868b0d1e1a0433c962115d5288e54f819f2712288c5828a45148e2c4434583a30d0e212433c8a671f0a1d14570872914ce0e8c343801b04be0034345801f0cf20ca4545820d2ce644847a08a91130129161d1800d0d0e1a2c00f801b0cf20dfc1cd832b155229141058a8b06262d5412f8a672c12108c7c28745254d2d56501800d003e5cc41f380c5028624449e181a51439288e0cf938914452996532963106660cf48964a2396aa1fdc32a8433001a007c3408679002a58842048303149659bc215842d07ce0e6c511820d02f21fcc10f96812dde17cc2fe882702b659542ba831b22ee28c25aac4090606588c7c24b5392ce07da54fcb5316aa2ba4006801f003600545258a9e96ab2d4c9c489d91496284a5a9cb5327122d645ad8b5516064f5c53d4b5ba7122d5454d4b5987362d4c9c48b5513b20c0c4844b5587de068c9c48a2f0d0e1a2c34786810cf2179c436945f274a259c0fb8c5b13ce2c2452a8ade96a7067c9c489f715db21b45004aeb98b6277a574c86d13cd2a4e343868b0d1e1a0433c8a5198b6285244fc07b2dd2227a514ca512472489c133907a833f0e7c1d1868b0c0210cc34386792cca067c3f293291092216c5488a2890b71734416419f873e5e749c4819f10b62a4c1cf83a3003e1a2c1ac832b0d0e1a3c340867915d241f45758c5b14fd2bae1898ae695d32a4cc8c4ae7b1722b9cc7a930695cf62e41a29306952710ccb32868b0cf21f92548c4370b0a28960dc93b490b710ccb32839f0d1619e440ac7e50fa916e6300800d002a207c37c808f0339067e1cf85b707461a2c00f8ae7033e216c40a8681002a289410f89cf27122a6c517800d003e006c00a80f5140e16e41f79621155116e606a853321fe43dc419822f04525eea0cfcae7073e16dc9c48a2f001a007c00d801507d2100454d89cf0a66067c2ea816927ca281c0d68a90833f16dc5738401139e4e2454d83e9145e003400f801b002a29a4554883d033e023cab58563152616e47078a068b7318cc25a85330c96068c06a85b9306216a44ab419f873e067a573d38907461a1c345868f0d0219e45748ae7073e1a2c00f881582da1fec40a4ae98d0e1a2c34786810cf21004573cc5b017d2b961a391d095c7003400f801b002a593a557c00d003e006c00a8a9f90da593a54ac39f16f516de1cf83888b1f148c2c745b382be16ca289c8c7138e230c49f874b07de16dc289458f8c76160421d85dd141224bc4a284d71096163a53acc5b15f507de29281f694bb15c4ab54a538afa3f4a517caeb14ba2ba4517887715c928be5178a5d15d21904b908a528c7b18f4b7b4a6380ea40e2517ca2f14e9294e4348aec945f28bc5718a5d2f52297457484332dfe2b9443b8aea945f007c3458329155e2974574800d0d0219e400a858b0f9e614c5318a95062628bc10f820b251e495411081f925b60bfc5294a65ac6255b4198833b24c1298e5758a5d15d221d44348ae72f6a2bb24c0c98129d905d63fd817494bb1a2c575938915ca1a1c34786810cf2316c52e8ae682eb195c0ba970a94c31a2c34786790d0e1a0462d4a5d90da21dc576962115d1296e1cc842694b3188c30e85d694af178ca2e4085810a04b2466c7090d421cb4466967e94a3294413c826d25592946854826321351d5e83b909704de42ea087c10f0cb51d56b098bc68cdb1d54336875693870e44a5d421982be08624ddc8771609267685e881721a91cd639c87349323118421d899c92ef191c0e549738c8255e24b6c0fb1f552556852907704c6425a4a4c3e72eed0126a7f8049038d143e230843b096a121ca2b850e92431184ad884869237421c852822320e5221e325831f8a4611842c086370876221c4a885bb1262249c49f831e91f73f94115921491ef59cc8b341af81ce104cb38830305be0b9c0d793969107088c970476b8c5a138ca5b475b8aca5fba369c40510060e6c3dd88608bd3106c528445d82c20c4c9f64395860a2d821afc3992a110786320972081bf48848ea40a585920b1cc57407b81be01ec0f080a506be369c6ba8875296236821afc07b01be0294434886f1ae652c46cf40df814a33841af807b03c23dc43208663072a11746c98d890aba153c2ad8b5b01be36840389517028a354a22ec35f014a190403d81e10bd255e422e45e980f621a4b66439580f607840528bfb17e221bc2ad8bf486bf01ec0f080a51ee20e541af8bfb10d22fe21cac44101490d7e03d81e1072a17a4434886f06be0294a428d9e8bd302941ca8ce108c201ec0f08b5b1b265214ad78da101be1b6cb028d52872b01ec1ca859380e217a40af94cd102e0f721cac07b03c20e5405284d98c8219842e2848b880e4d8a18fc48700ce136206fc59300f7037c0f08da5091601ec42d80df063d1826230874b01aa5584a9645558c12254c305952c8873182c4a9431f814a31e421c831e898317ac9b4443983c2) (ReplayFast.packedGroup 6 0x13ee0bc92fb15790606343868b0d1e1a0433c865918b505e60c08179161a13ec57f89490fe6285c24a886d161d1fce4a4818102f213ec57f8b0d145e10cc00f81a310da2c3c4c889fd2cca1fcc4f58af315420fac0b1928a932325240bc8181161a13ec57f8635145e179c4c88aa129c64e944b3865b03ee14cc56e8a5513c526460c0817909f62bfc586894910da5ed45874949830205e427d85698d0e1a2c34786810cf255f227dcf71030205e4517800d003600544fe84fb12924ddc56685692b82285cad789e3011a03d4038860981aa3ee22b4ca2f02f2060427d8b0712924ddc566852d0c8219441d186870d1616143408b0f0ee62124b79874b316e068450b815f240618242b489e2929305e40c083a915e619045868a2f0d0e19e456e873d160e1c8c21994cb2f3e2b344c8843b0efe4d4a27dc641030205e451789ed290a50742b384fb15991fce299852b13c63f6c56646118f962bba303c86916090e5e1cc890887130e64c00431f90ee279a104c40b28b1067e3a49832830305e41d18a2f0d1616143408679072e0c7c1c4819f0ca2190430383a90ace521433187dd0a421844b798209016206ecc70830b129210ac1bf87010fe60fa40c042098d1619e41d487dd0ace003400f82091392056c0e249c98d1619e43ee800d0d0e006c1f3825f0e8a2a0c106930100f508263208663001a1a1c00d867906161e9c3d4825f041a227c2118208830327240c089f113a627d60af936e8303118437089f514022b7c0c089e693eb1f2c90449c993aa27d406a83928fe728ac5188a2d16e62902308c6410cc2170cbcc419f8fe62c0c41c831f13ee0e241cb81a303a228bc3258869160a2724a2f88c7033e2b6425a863b0c22102479d419f87461a1c00d8015033e295412f80f5060a1d9c4efc40905c9273e20083a0939b0f9c12f47f38fe60e5c43b8aa52b962a1a3f9c38910ee21c4bda8b1087130e24b6f8afb0b431a1c345868f0d0219e43f94389863e05e434586790c820ea4a65979f07121f7490485a10db61b8451c45a195961b7451543898c82532c0068015102202447ea838910ea2804567807514810e2657887cb16110c7e7b881790b420e241cc831f072e07441d186870d161a3c340867931a21fce43b8c5b1611168618f839703a205e4517801b002a03d421996651ee2614c54185a10edb035487745a1adbe277a18fc39702f228bc00f876d0fe60c7c1cc838913d627a218fc3a303a2284418f89cf139a577c4f3431f8bca10ccb328a551fb60c3c2d0864b0fde058c52895df15be2bd418f8ace94a3192c53b8a71063e29ba508cf71003e2c14c6889eb87323f0a4e4c3eb2f6a2a6a3f9c015072e074400d80f701ea05e451780d508665994c298a8321dd1db64388f7110d22c0a1cbc76d072e286c7b889c8872f1db43f981791436294443b8a130ace0e5c50749c990ee284a1cbc9c913d610cc006868b0cf200541cb83a9141a023450887dd087601c43e5902c94a352144ddca1310ee286a461ca1d10d2286a3b6c7f302f2383c4f683052822069432b83a30b0a26ec3b696f30c8a0e84461476da822102c3b649bbabfe0a961528869137529264388b10948b4b0c95882772451288e4c0807a93db069432b83a30b0a19044e2d5c12de51fce1d185850fe6194432089c52b820694b7949c5942a21d450d47f38fe6284c43d8a148fe7383c3f948c38d1619e43ee83a3003e0cac00683e7041a61fc532962514f51fce3f993eb0baa102ca08817910ca02943b647f38d0e1a2c34786810cf2316c5248afa8c0f56cc1cb45f78be258622d0c87715490e5e219800d086a00542fb856d072d13ee2308add13c6285c2918180898315ac06484fa872f022c25443938bda0e4c1cb43afa3ae5634b7f43a98bde33da0cfc647086610dc06798868303068c0af935082f328bc51183a90a66060407b819f2712003400a8179011a13049c4819f144606041d4817901ee003400a808d145e14cc1d7851380e201bc51544c193e227b403983ae82f306043fb8655033e17f4b8584c1003e0054c198865081605e2260c1810fee19542fe970b144603dc2899389033e28bc1d486870d161a3c34086790e9229140ae86870d161a3c3408679098229442f38533034660b2260c5330d0e1a2c34786810cf205d462d8b091472549405f43a983021fdc51180f7033e4e2451786870d161a3c21a86810cf20ea4ada84c10bfa296453a85138bfa10cc006843527ca1be40a484ac89834e2451180f7030228bc0cf89f7001a00540468ac90a5e01c41d7d62114a50ea64fb87f70caa284c0d180d502be074c46088b507521d24c198a9b0fe61764c2f8a348753284c4fb815f034603540e988c3127e1a1c345868f0d0219e41d48e1915924f9c53a43a993ee284c0af81a315361fcc1f585fd176a2b2212cd41104b10cb68f483a923a906065179389033e288c545883d074610cc343868b065a212443689f714f606043178639316e2bbc50985f30b42057c06a93d72fce050c54d88c1116a130456493e715f614d42894181833e4e244fb883d144628bc343868b0d1e1a0433c8c5b15f60ebc50981a307de057c9eb97e7153622fc46093e7121a22d456485eb03010ebe1eb98b72822191454d8aef075e0e0c18987d1028a0d52196d3891606007c1d1868b0652)) (q (ReplayFast.packedGroup 6 0x2c0c4348cd5160907de0d48ccf02b906b60ae808d10ee05e4560808d10e221dc66a8b1082bb02344dd8179141602343209721118502361ca9389011a0e540bc8ab502ba40bc582415d8d161a3c33c86870d02023453a808d02f22ad41fd8395011a05e455a83e302ba284c517801b002a58dc07a89d901aa0f8cb1b89d9001a00544679841073e2a6c4fb808b146a0fc40378fbc830303d4173415d872a4e240468179156a29842dc8afa811b02340ae8181082605e42f48ac2830305e40c0886d15810606046841302bb057432c86870d161a3c3408679035a060462d8ada83030e5404681ad0cb21a1c345868f0d0219e462d818102f240bc55c4181945e0d840bc818115722c2c0fb85b713f507de29286330c96179c0af948f12ce4e944df81f7017e0fc405187f103b2182c307850b12a107de1cd81b187f60f8cb8a41ad811a05741ca8179145e29740d883e5141e282c50685e303ee259c0c48a9701a60c1c1fd81ac87cb28bc0bc839502ba02340d8962114ba0f943378aaa87cb192c23085e309a22ab456181f712ce4e940c48a9701a616dc4f7815f07ca0fa4200945f151e182c3f8895087cb0c3c343801b05ca2734b1b41b194ba05e451787490cde2ab455585e329ee06245a9408d82ba0e540bc8a2f003600540d8808d01ea0f941fe849508222ab45608a0b0c6621b42894411a05e1d245178609082a62941f188cf30820e7c20883f11405125624a8ac107f60c140d6449587fa21b424a45138a662ab456187f729c2259cad6897113de2aac37c989a892b1254b108ac2892b0fec289800d0d0e19e4182849505ca098439480b501ca1d148214513955a40bc5704495860a58841728ac304ae299a1fec0d507fa282a1f2c65902f21a1c345868f0d0219e42b986590af6005400d80f5145e06c43438681205e1dcc1f280d515250f9629986590d0e1a2c34786810cf2443462d83e5161502361ca815d092a2b7c28992fb092a280451781b10a6618cca4789670312023455282531481144e24a81791581125624a87fd092a40bc43c840f90da2c2a0bac5fd0959023632b8a2f036214cc32c800d002a05d420795310bfa034c2bb808d1fa6144c4f98a9713e112562dc8179092a21b456145b987c6275a0d8c17913a240bc57489e8835b0b9c340801507c6610410f415d872a18f40ae89e70c7a06b4817886d13d105761ca815d03610f963a5886d16110576517815d01aa0f940d683fd955e40bc50e415d802a18f400d83e501ea06b478a9531205e10440ae80150c7a006c1f280f5035a0ff432c86870d161a3c340867918b62c2c1f883fb21c90ff61cf88ce82bb005431e801b07ca03d478a843321ce1804006815d14d25c2c1fe88330b7228348748481011e3ee20aec0150c7a006c1f280f51e2a54c400f800d140e06b40ae85d5204e005431e801b01ea3c4c517864b143a1fc41fe8833141a11842f185bb12a224fc4b391650c0a25c21feca1d145e1a1c3408a150ee643b21f2d2fb035906c61ca81b1035a10e45768a0283630e540d68433003e0f9432381b10be64fe40ba88f307c60ff4b14842a836306b432383e5003e06c41f1957487cb005431e801b01ea28bc0d6800d08720f94046860901aa3ee40388acf10da2b42304caaf14390f9634381ad087220cc32381ab002a18f400d80f5145e003421b85850cf20f941b080d5082a5accb7e862d0e7e43ac01283bf21c60a1410690da86c3196454941ad8cb205e4343868b0d1e1a0433c85730c7a05e44e8800d0b0a00544198aab0c8e06b44f7808d00e20d8432b81a5092a5bca1b0c17913a228bc00d801501ea182450541ad945e05e44e885330866006c00a839f1c1e599407a8a0b15625acc06a81ad0c6254c4870886706c22a3a419c5632ad51ff60bc86590d0e1a2c34786810cf215ca3f9c409171518f6bfe81790d161a3c33c86590d0e1a0452a857398b62ae22b7c6df28a115a632196328a230e7c2164411954a21b4554439588220e540bc8abd0d0e19e452a96dd07ca1cfa21cc8430caa10dc2c281ab2a5510461ca8179157a1a1c345868f0d0219e4208851125f6285c21c8acd1fb655f221cc511145e10441ca8add02f22af421c8843288214442b4443995fe1a1c345868f0d0219e4abe8307161e178c2308473096a192c0fb896712d64e940c4916529ee034c3a4856f1542058c3f88439014515be00686810cf25d0c51e8701041a0e64b4d451188220e540bc8abd0a2215bc58745118a222b3456e84330d0e19e4aa98b07161a18f439e8723292a2bca2b7c56f084a2c1a2b7c86b161914467ed856e884b15ccc72441195ba05e455e839508222bfc4fe8a2f0bce07dc4b588b512d224c42928633096a0e540bc8abd07c6104c50b830307f610941bf818302864c2c0e28b0d14be02c4c2d441195ba10cc34386792e2656cc58683a914be1d14566868315e50e560bc8abd08220ea41f183950356190427dc01f2ae910461ca8a2f02f22af42088afe882b057c06a85330a2260ba208c9e313fa1044587886d161910460d585330caa210caaa8b0d0c5e191ca478add12d212d449897252aee297a1cac9e302f22af45178433003e13ec50b8f7115fe14ccb328af32a92259cc1e88330e920fa41ca8aa107e22c3c20a83e30ffa3bea1cac74908222c3c3a58395160d) (q (ReplayFast.packedGroup 6 0x22bc461909304e6429a461c28904ea4aaa457d0af256a09c49774883910609e414082672459220e441908104c6427a441c26904f641c2433c27905023d72422c349190520ee35898a69067160cba243b586820ed453248058bba335a1a1c64729e50d064c18341068644bc1a491728ffb1ff498398b88ffb626457347e39bda10ec6e643459be258046f9434193060d0c1a0834522751f1e0ff833726710f0e1e283c28a971cbc23e8a4f1286152a3dcd2cb21551e2e4aa878b246a099c911478b84f209b495442118422561a21cc43925fe1e1c98147899be207e469a42a38f4a0a8a1b7c5d506dd000e01980028f0300acc5f46a3806662822d5c4610b55125631d84948cd71a8c33540e18c6e03820fbc5eb03ed094e319825283c7102c0f1476d82da3892397c69f31dd1c7e3fb8bb28b4b1a9c2d2428b852a0a2a03bc70f00ed19be01e974c8c7b0a64bff46318c8626c2312d63501191846a30808c8c1f0234a1c460bb1fa4f52304c38327e90876c88821c8c0f17aca22411b8236606a286c64b0a1916ae2ee85aa8c0b3094bec45e38b0a5bca186c6372ac90326064830c8b7720149dd45a5806e110a289c4012d5d10462b193de87ff21143e343fda40e0ad403d43f7849a169219bc6a126b50a4692e881124c108a613d828120a906be1158229115d05a6321984681df15e4b7d857c810f34d420b8d3a8047178c1f38449083a008c05684fb31761812011c3e70bc6107427d842304be1c6c17380f30e2a1c1c342867d0cea06bc07798bb066e02b40f98087004605a48bd83fd0522424413c807a85230ff413d829082d3107421181690442472c03d828720b505a60068a212bb607440b4822b00f60fdc17682ef1fd249c493d809310b2128c3d78bc287ef0034510807b0f1e0bb4140907b21063eb442c8093178652c42084169a472490c92086c50ef221643a88995122a0fdc1ac8363065648ca011c023063600fc049847307fe144c0b49239247e41cc92192412476263c34a84d52cb9144e113822125fa16ec85643ffa2f60ff411c92a304f601ea1fed2890b76421a0b4c22d20fe144c93b4087801a001420e84230cae05a49af945907fe021c312831b08e2064c1fe45e38bc620ea302c1a50386077a301c2290be3497c14090768bc7107c15d98ae8b770a1c03d45b987ce1122117c22f0b724dc412182411fe916e61178fef2502091494a422f845e16e4115822d202916e6117900104664b82117c229046208bc80345b78b7216dcc598229046248fa2dcc5b90f1208d411e92868b73484c9078243243116de1108227110503be0f995db09f63db400a80ef096116861b1924683bf195c31685cb03bd167e38a89888ae719d43dc4525a252411c89c8513850201ea285c525174913ee0f980070036029c2584449a7964ecc33a800704bd10c63e6990487e31a84b3f433787ce0fc4053825f0e2a101c15d82d50862576c2cf867527964e2467086850cfa19d43f1833729625bd43d543378dfa112469e8d2f19de1f3c19b919304f64832218c3e707e2029c12f87150cfa19d420395db01de3db4c5d82bb05aa02b40f98431034a195c9b185cb0c5a191c079808d0b4e4d7c073842d082215ec9008be91a7e34bcc8b955f19dd12562948e1488931e2c21c877d0f02481221cd1cb0eee4722218ce0f07e2101c15d842d082750441d0441181e6039c32b842d0f5e1eac1ff9411034a4d8c2e583a10c5a1be4323857687ff05a49af80870e010ff60cc85d70732288440340878bfe021c0cb43f1880e62ba1f2c4fd0afa112427f439599da33cc4368cf486a30cec5724337a22a45fc19d8353237a0f948e74291a346465c888829120ae45ec8d0871f0e121df435088d31196226c475872f05ea132426a8239046e46748cf91cd1f8d0a4620395db2b8a466c1489199077250444914291880e0cdc88895c523360d448d2833d22f60a449b095f52e750d461a8917b07ce01ec13c81bd20ad0d46148958c866f101caed839523360cdc1a89199234a0f9647993c1276d0e5620395db072a466419f833b234a45ec35c989e872b0ee419493b712461a148d28403077a0d4c148917a86c3106c3b880f318110c7e3088b0282f3190cc30415d8bbe16043258461086102360bc808d06c2057421c831f0c0e2c0a18fc43910ee29220aec39502f20574046880907ca0c7cb0b8cf7028617c4562887715be28045438633291e287cc1b431f811a0f941b0817907e21a2c04688090cf21f740ae83e503a228bc00d801501ea0ff43b6831e87fb24cc04643e586c205e41f1808d0d16007c5818869160a0ffc9d59408872b0d840bc808d101228bcc7383e5072a180c49983fd16062bbc56c8a35159218ec37080e087fb05e40468361072a0fc643b88710b425d44588439582f20d840ae81d1011a28bc00d801501ea0e5434588090cf2639c3ee89330ed90f96345808d101219e40bc98e70fba0d840ae81d1145e006c00a97fd01ea24cc3b6839593ce21dc4ec43619ee2023440483a902f219041f181ab09f507de29794d6835b41348258277208d05e60468179035a2ad443b8ac0835b06b4a4281ad296205740468179145e3dc455589d10a5e164c4f741ad82f22ae40468875158105760ae8179035a07dc55a8641034a195c2c289c483ef06b40ae808d03ee) (ReplayFast.packedGroup 6 0x21d474d45559d3a15547478615101f3a7c4348d628aab155422a8e6a8aab03540af864f0bd601c42978461295a4e2474d880f0aa9164e29785929ac74e2474d4d619ee230c26afc8751da52a7e54f8d42900f201c6af9269051241fa6afc285050e430a403d0d324ee0a0c9a3437186e2201a2b7c5eb00ea15ba6aec7272ecd0f260f981f507f60f2249fc1cf127e049a6adc03d0cd13566021904e9aaf2a244368a849aab04ac01c812894bb458c92c833b26111d5e52e92c10eae09b492f4d539aa6355413b827921913556b3192f29aa749bc922827d210933668dd919304c6473a66bcced19ca14dc6734a45948a33641358cd699b3336493348078f7a201a6a8c07b1a9b06f411448459a9a342c13d88449a9b0cbc199963a9a970d4c96d4d3d9e3a3d3419f8f609a5f3d3c78f833f1ec5342e83a923305024942234c0c3011217fca4497c508d133deb17962c99eb1e2c52a832f06662dca66fc0510d86575234bc6971022273266ec5c10b861b5266cca4504ca48f266bd2c304c64baa66acccf19aa09ac13b91a699ab45fc132917c999f46148d682632381145e21a84370a2e023265ec07b192356546488cbd04ca09fc9164cbda48209cc90f4c91ab2a565c142970c915f22bc03d4c83886a10dc046855f18f131f6bbd8c9119360fb465e46ef8ec61bbc3d84c7b8142097a63cc7690a2d31de3d782d52c8204a263ac0a1184d201631b880498e71da404696ca9187230c116822b1f6d230e7d78245211d22be4578c7318ea099c4614c7598e64b1c13e909e98e709fc140826921312d565aa912898e30d2c8c94b61840a4ecc01e812495972d845654c6f8a260de2636c4011c4d31ae01e9656975b18049f0816d201a23545d64c6997f602841144c25a5a6491c13d930c95e300948f244b1a9e212c2565cacb24690deeaf0837b027653f2570cae115e1302e9d99813150d14e629c843b09b52ffeb62862c97f700945fe8bfb23952ff601291b697f7098c8c7422997f608a48c7827920d12fee8bf981920b529be1768fca9107220c5374bf9807a5afca1787d497eb450c140904897e74adc850828125a12fc65f8826704ea45425f8d04b04d2414a5d9c3f927f12dee3fd943f06f529be5378b7b050e5fc25bdd07304de424a578caf124712d86b708b6096e74214133923096c3488c134925e96ab2b14134913896a72d4c5aa8f0496b709ecb3988f7aebe23da5acc27b216a0cbc85d4b5596aa09ec7c5832f1f252d567ba832f1ee52d4eb618b531ebe0a047a54b53865e0a1c7c54b4b8f8205c2585c83d03460fbcaf294da8d931b243804b05b17618b257bcaf7160a453419d92d2960b0d1c197914a95ef48d48ad9128957b2af48544af1a5ea09bc9564aed86663d32575c5f124692ba6140925e95cf3c347a982791ee92b9633a8677291a097a571c1a328ce538a570cae124e2098c9644ae184d257aa4f5cae113d64562570c32f066244c256dc32512461a1400b825e95a309bc8a84acba9f24aa2562d149228609ec8934ac3896a0c32560c27b05023eb255ed0cb04f641ea558c2f116d12abe3b8857c955b0b541964aaba8a6089c1198fc4955301c462f4aa596922d3c4398b4695432d3443b8b4a953f34fc36d8d1c953721e4c364a1599c23dc40ad43a590e602fa196c32d074a28541d391a895272a4c69d4087810e34fc4368d40952f1fc4460890108b92a4e43c8d46951f2a3cc6b8d36951f635c227c44f1a712a2e339867d2bf12a1e04181949507190c2f993f894f721b46874a7790da31a253ac8771a151f0e19298c30f8662d2538c30f2fe929be4419241256a09b48574a69876e299e1de978094c351c4a344363a2f6461c1b1918094bf297c530922704ea41ea530c28704de426a52fd0cb24e209b49644a5d8eae09d4143922294ab295452e92db065e491252ec349066648ca52ad2e5246a0cf49694a538d3e00c421f4a5194a2040c0858fb894a33f2c08090dc949f1a6c11f935a9493009483491b704da463a51cc5f30bad28c62fe84a8945f0234afb8772854f1ad415380b8945b0c0c096444f90ea34d2225d6ff089e112c2bc4947907e21044a395f8940721e45014a2b99de21e46764a1f942636b250ed1f1109647d250bd0231096407a50ac3a523a5284e43c80be942307c40f982e0941f20fc42093f12bf12836678887719d9282e43b8c62940f58346f94a0390ee37e24fec8772c1927ee11f918493db17cc4f687db10511db6202876d306527de1cd89c927c127ce2e289c9287d27c6c0289ed0f5527be41f8b8b2df21c7cb6949ed8d5a1aac9fc49998c56185c2f98fbf10621b1c4cc49eb868e492a3b6c3990eda0b0c21649e9b15a33124e9c009011d27466fd887b1bfd2736029895893931aac41849c58f9a1f4470d49bb8c2e19824d8c2ab2b2601ea4cac2ad2b2a01ea4c8d8030e8516be2d7845c931f400c11992ec93074a5c9738221045a08ac931933120fa405a247c589091d25a63b8857892ab1804a274949893252924a1c84b0e5924967aa82391f31227601e820a8177249444e80ba927f00f4c6346e78d36089c36186e68b0b1b1c2c24255831e09523c0c4810f0116162c385850d5254d2499c04f01fe01e2157c2af00f523ce2de975a8a970404267854a919f1b14b4b98170ea5230e13290c4915f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ca48f848df932a0464072800501421dd43be850313ae03d246cc6c505a25a7446c96588f8f237c88387c72699237e03d827b24da43cc3e3d80d01fe084a3bec07b132a1df49a6980d11be245c33682d110b259623bec27b24da1dde3848776892309843be878f09211df69a6926b301a00a447287c689230984248926d0df74ec4c06449184c200a43e388c9110260348f9437186e2124403d877d25de4bc43bc86fb1a491df677d849100f60dc46928e9d24d61bee3948d3e8bf33a5c90a449186e20984735849104c2085c37d85f9246d1bee77d8261018a2d2407f8e2521e51246941929f25421df424845f98d9a085c01487c711a6226c71292e921f64bbc97886a70ef2389c4a186ab042e4ba449984730df615fc2fc94989c4b3bec7128e3b21c53bee3c7878526990dc68c283711d3a470274fc2cb08553a7603d8e9b84f647c274cd0fb04f6441a74bd28304f64a7a1b8c77504c239ac1b88491a506485494f90f507e2093c2cf437184c21dd410b899503e60b2c8c280291d2e109c3e388d31196226c475859f25d20dc435386ab12850dc636692e91ef24bbc7bb92f125ce07fc1b788cd10b22324425896125e619b441185030e020234248894706e13a5e88090fb1d1f22440ff4943a5de4bc49798709128538a68838e291096442a499c1ff11a2224c0148933238139ae4ca82cd2335389e07b8e27238138ee07f8e269c53442446691069c4b00a499c92e922021a847124e278d4e00a417e4e2581fe0bf270dc71527f5182e0a3842105d106ce35481f300b25abc1668039131606cc3054e15831e597a4bdc05914a5124e16c8a2e842b1a6c36186e712f625f444088cb042a00049ad41138292023c24984a10225294e01c81211ef5142e2858b9a8eef6034c0b8a528b3f03fc17b448d8eee5a62150c81f091902ee35a82a12d7900c6018828109aa02ec2cf4e0d8d6653626e8c81f00c5221e2ee88869b8b1ba44024dc384c203425e8c0392edd2cf65bc807516792aa65548bd100e62f2a554c06f155111a62b8846917c936a6200839b085104fe09f862c93271fdc2fc89929b3f12d46cf4da79d5e390c1f78cac9b4b1c943948ea89b0b36146634da38cee4f1a6d0c71d10912d5627d977e95a3098427f80ad14c12b165aa8ac504c62b426cfc64f12ae22fc49d94e49b3b00948f84547897a02b461385469b3709e48c24d65a3e235948c24ae984f22ba26ccd4812766011c0ca438f83f20e3c1ab43f983f20bb48bf42018bea4ebc1fc82009b2f365c62887291865365e3928727186d36563e8957118a9364619790a29b1b420419e90b49b171ca4a8e4d6187d636d2637c61b09fd0d7e1cf816d0ff60d7c6b0989318de50c26c4c6df1fa9361e41b88391cc9361666488751985360e80192eb08fa4ba2257c089095d360606a97c29aff400c07c90fa9afb09841318267230a54ec82f42b5aa460ad26bcc0071af135ee3a4824905d135e625f94f29aef01c40398bee9aeb01c40398bde84770fac11d4a538d8a1d4a4dbc9b73205184e28b90d08a9700ac2a543f7b0260fda22bc61308ad0dbe2e5836e949f00a4527459f89aa294a14cc2990b3d1d7e150962a8e5f00ac3974217808a085a3acc75f0eb21d9404686909ae7194cc3241e9807207a20f6d3ab03d935be2ff9912974711ccc7544e58866139211dc83904751ffe2f087fe82cb1ae40b241338d3604ca2cbc6b10b2d26de4048ba292db3dc44db4895a07a225407f896c919f141c46743afa75e0eba20dc41b128d0da63f8883d11fa242c4df8369076235bc42e4d7180d201ea510c435086e15524a3c947144135be1078249303d35b62f988289ad7508cc114a0f941e01ea28cc519011933f69e7873e8a1f1774291850e8e971d2c67e4d69811a56226b3c7a30f520ff23fcc7f90fea1cd26b2c28720bd358e0b5807d03392236416888d106135863fd816d073a624c1bb4d218fa23b8265ec7270e4a3aaa654d11b23d616348fa4aab9556466a156c2ad19790abe44182ae91175f9460a443d887a222a0a8c49102a130c6a0294ee96df4a743c3929e8adf17f4414452d8a5a15ba088c0710a5e044256bc22124cd12ce259849695ab157cba04a0f96de1c9c76849f78fee55124f9c7f7132704e4b37494181d202b417248a5ae3a15ea2a3c6270c520f32244c7d50fea1f9210cc5470bd601c406a84890431203e4348ed289131dfc2a384611c3224f44a0892b114a12243c981109003283c400471f88124f4a37ac39b080a4f4a30ac83d10723b62260c73331e103262608a4d0191155628f808c8a87264c3ea4451873e4f72125c5630de905c642885d682df05bc74f85551d2e21b474e416f8aaa3a5c0b78e3b205e092a0b7c16f1952203c74d817118625be456b8ad50e3e168c2028e0d1d3a4f5c6e8417182de32a44078e9b0fee3a741d185551d2e2b5c56a8dd127ae383420286d3073660cc4308e6b107e05c4367940513ee5dcc9b9801100125ed4aa28d212d02150c2ba80751fa505be2aa8e9702de092e30a8e9a82df102c3fb8861107e18ac30b98c517162b5c56a93eb0b8a05bc0f1957508a20b541f394051aee04e44f984230bd2092a407c5551d2e185643b8e9c8aab15546548e9d2b82203a2aacd610aaa275474e93891d3621d4a428e988aab3a742aa8e992712) (ReplayFast.packedGroup 6 0x24c7b8818f0aee5ccc28f40f3932a0ff40008efb009e08d411c803900b203cc3d59349220a24947cd932302264cfc2838103018a023c24d8ba48227016401c8121022503ce02c83fd132a5abc1658039018a296c045404f859a455a014c001005249b411b90208053000401380330d9a26541668ef51df60ff401487af009e3d5493592671fca43cc120854b24ae49941b786ad02fa0a8437e404f859a08dc7dd901b0206141c165901710b219b41f982f8806700cc7f2824524d100ce11c8237203900a600080271dea3bec1fe89950052013c0198f5524d63f948798709048a090407f926924ae085c366836f093e0b2c93292630d3e216417c88e911d625844b2866d0e5a140c425815124de207c4d2404f805200040138efb07fa26540f987ab042e1b34019926b1fca4994879870904821a7c07f92570596498c42c82f911d223ac4b089650cda1cb4281884b011a49bc355882310021c042b8856d0ea900ce00082371f9d00a6000804f004f23ec11b82211fe100068e0802707fa265477d80290a2e1ebc000803303fe23940798f5524ce080cc2690f30206141c0638ba481e707fc472899507fa009c01487af000200cc28b8efb04f63e7c9a0820301e6031c1b2420384c20ff401c81f300aa191c9c182d12cb221646a093792eb107fe1fe8371000103ce9a08103220d00ce1fa83708003000474d9184800346148f98029042601ec1fe80c501e63bec101800126824a7c88386c502062462000c709006607fc8e682f511220cdc000821505ee23b447493d112c25a4c3a9850721e907fe3848e8f2532233c88040338d424a6c8818053112207fc19b93350066473417e420381e60ff43d78efb132a080c9a0910702062d22101c1f30142145c01c82031692085608190e2840701644488337006645b49dc808a81e747cc02a83fd007226540f98517270604543d78efb009e080c8e680f3268e4a7c10a847329865e1ca7f40f38d421c248e682f500aa045405081f311220cdc000803305fa0b4407980f50a061d4c4b0824e81e703cc5989399227e45bc239821485fb4cfc94d916d12b221f440893448407080c8f84213804e3f3a014c3fd04260fc41098027087246147ad826107fa13bc27184eb1df6265405081f304f63e7c80f93390072048401b86a700520bf41e1897b00b20b2c3d593832cb21dac42c98bb108635021e1ce991eb6098405085f905ce482c1e198bb04be1dac33a8685036e4e84899834c805326541fe827b09d64ce426482cd0bf200a49a3843f08e65b5221fc6a7006e10fcc1f86e688730ff41b88213804e0ff410981211f9d084e013899507fa084c03d80e500720fd67f2827b203d084e109918487e7245c477421384c23bec01383fd04261eac44881ff1f9e47ac24c94ff19c215fa17ac6c10d8a4a72109c217112207fc8f542038406224419b800105ea1afcb4942039d1e4a62014c4a32da9009e1fe802700521ebc10980c7099248dc97792f125d61dec384820307e64bbc3848995059a236494143f3a5de4bc4975877b21f604041b24213804e0ff410983f191ca0dc6067807a8427009c1fe80c70052084c933810b0f8d084e1fe8027018e00a41fe80270f5e3bec067807b04f64d04085899506ca0b34109929e86cb3a64c2696aa805300a48e042fd886a1552101c6a12cfa0fc2014cefb004e0ff427584c9040601ec47280291d3a43cc07f82fd242a084e109980c85fb3a7c4ca402980f6239477d8521132a00a493582cd0e12236490a402980f6239477d8995005209ec7d08f9d26721a9c166929f301a1df446b891d087e11dc23f980d11b62454069807b07fa028416888d92cb21c1c25b874d04be529c1d1893d07ea0fcc0b1836512a5080ea518027804e470474e918480f3042c8f64027804e0984101807923e63bec37d424f91d20bd2101c3fd246e4bbc97892ed08721a8446683f11096234c9798963091a11cc24098dd25d101e6130802707fa39ac8f98efb00f249ac88393470b3e093c52740799df61c2403c926921e61a54360859f11da23a447587b712c22594372875110d2223a03ccefb0d420fc446988cb12c623ac2cf91051c521234239848131ba4402027c2cd1329009e8e083fd06e2013c013807b00a23bec472980d11ba224c101934124d6042c014807908e611f40be93388407603444088e900f609ec933810b05f5009e02887af07fa2654124826105fa4bac91b92ef25e21dec01483f10e121a8446686c511922344469884b12c223c4449889b25e61cbc10186ab25d201140be888910fa11cc3a3914f00f2009c29f85292f4a1d3c41188691db50bf60288efb05fa4d349a1926d021600a41f888d111e2224c3978079267611cc0be42fdb01a235c44088cb11d20bdc085926707e24d02027c3fd06e2019c4ca82fd25d648dc97792f12506013c13082cd21f6237c2a592e8809f00a497583f111a223c4449872f25d205f423982cd21f6013c080807885fb0ff41b8899505fa01ec2fc82cd09223bec3d7806702562d2246fc0450256039217ecefb07fa0dc43d782fd092203145a447c79df61ebc5a44491821603fc88142fd87fa0dc44ca82611df60b3490a929f253600a4350810b05f90dc68e08371042e124477d88df0f8d23969a6827b24d9237e77d82170922237c03d8d251a7e)) (q (ReplayFast.packedGroup 6 0x1e449a3469f8d3e4d0c3bc93408d3f1e0c3c6934c895b4ebcbfd447d819e12b223dc0cf1445093e68b824f1a3908f623d847c846308f41189323044649a234dcb411a2201c45f04695a0363ecc07e8fba84a3094487945038a064082241c47b266e11f6241901888f711ec23e901c8cdb41e411390c2805f00bc8cd466b8d2a1a6c93545378a6e4d1a2fcd33f24ce08fc80d45f7a30a466c11391ee8b3f3f9480f826f1fed08c611e8231044e495a2bbd81303890a7e000829f2c8d00be82f91850d861a6c37295f3005d15d66b2807a8aab20cc3f2454bb0660afc545821e8937126c94f4537a4d209bc962451d972621b45c6424384862fb228ad10721e609bc87c45039fee09447dd44ef8b0628e211ed29d242a08f494844e3860a0002267d8bb10c50ace159889e895b367403d44a1a5363fc408090f489374854137927e891b283c0b74477873e10ba1fad0fb139a4a0a180c22520050b762ba80c70af90a866bf90a6800300048e04241820243ea109c869195907fe0078007012104de3ec8fbe8227044c110822d24d1044e90a8239253900c6062807a80035c1c00084ef0062000409b81ff02264e24043842b05b2140a0ffc0011ab2123209bc0310002123409b811309c60bda09bc6af0f59044e3c78793268d00c6000803108ee04dc1fe403180021d9c000811305620ff416e877527120a8424d824108e64f9c2fe82cf13ae0b4c16a8427073e293401886b90bee20a42e884ad007a022ca40801128f20984180892304261284b4789d503fe260c1fa8b6d165d128628e80fb2186432434b908c8063293410593cb007a098407f81ff2d1e230c17e8031203d126e169963684831ecc9c482b10eea15dc28a842f073e0b3c04980ff04825a3a1b2cb27164a21b458f42a182260ff416e86f30e1907fe0ff933684830bf412083651fe2511c80e41ffa202511c94c411380021234021849b00020b7424681ff00861e7425085fd2f5a1f5441485c90b9a1744c668113073e293404585f728f20a82250c48d03fe4e243b4857682673d5c7cd8f6b02663c6224dd04f0f650a8628182a08923525c9bd42dd800213bc16e800108ef033c03d842b05a6367216ec0010ece0b721e2c04304150b76248800105ba58dc1e282d305610f1602180c500f6083433a84771b390b76248877500021da43b182dd09361ecc267803d06e259ec21c940b0aee12841e2451d8a6e03ec28e4537a18608b484643c5800210ac33782d9080217dc2818d45078a0a842eb97a72f1d1476882822d21e9140e8f7822d233513be23f82b0899f133c271cf7109ab10bc4e7842a899f0854149449b85ba0004248879d09361154149907d07e50b76000810b85ba10aa082c10b020a430224dc6c70d5e1c02248c001091b265423fc2d3085511de0509637018a309a1f9c4912036040c7dd4215842a438a1e2cf991ed23c5c34b8fa486df1efc1e28da0800300048e04337a93217bc3f042578086071204ccea51d4221dc75340018132000452697fb00c3010c06793b280bb029c07a805d00c1080e7688ec910da3b4a0a8cbc3178221b45db4137949a5fea08ec87119910266000815107e6026401e811d1ee204dcad98ce1066e024209bc371023b00f403387ab05623bec0f7836f0e1a10bc33c86bb0d720dfc10181c52e060e6c1cf981328f2056c05f968101224e0c09b8829039617443f487f70c5e129c0438521023a4dec12b847719723b7472a823b1be111de50e89c118a10dbe01e87ab1df610bc3378203073e29340459703066f51e40e2420385ee60cc0e2818f074105f6a3c808a8133054404c82b1024a0b44215409987e61eac0a882b1000202647b88641038a33840e5804702f9026677d833704060e6c52694df095602641b78065059a1472101c2030faa34fc69a991510da5ec4a778d40866f0b5c07f82cd066e0f0ec6b8d3486df026428183c281334f249cc8579267e4cd48609341013212041b74439829210ba1fac3f50b1a4cf21fad171209a13548b543f380021abcbc7815103890fc65a18b1b00ea2e221e1d3c90afe0f0c5cd8b8f176e14dc860934109aa4cd21e1c3c31f66042404c43c3820a431c8628777211903fe07f8fb301f63eea158c2b1115d0dbe082803086cb2a747d94293ac26642c5e240ff81fe0414820417d834e056a0a8c00103fe0d940be80010f563bec021829306e20dbc0a8839f2d6a022a1b8cf7108aa024a1b7c42b08120bda1b2c17d20fa000210bc08f012618044d9417d800205f40ffc043018a4eca0bec1ff000205f410b833785fa40741168ff085fb0914115929c80bb017407a42f79f466324b488eea85af2f045db8877177d0a8650e8ca91a65093e4368d1e84872f9c4368bee83ff07fc000804305263bec07982170f56090410a8bc105ca10245e195b710da2efc9c48bb684833eec1229104842f3564000421581fe3f3a109d1072202436488590fd109619aa101c203203a09049914203848a090c80841ff800205f60218efb1ab21eacba68a1d1a7d0546bd687d481e70b5c21540298d9a209c6e84001a38200040148995230a088474f85f8809f09ec9a3402987fa01ec067807b0052461477d8001132a0ff411c82350442013c07990f5253a4a4494f91cd253205443d7929b0206133c0628b9a82a3048452984a300b6) (q (ReplayFast.packedGroup 6 0x1a5634a84bc8e5f1d1c00087a300f21e94384802703e6145c396872e8e9b1c54613842a8e8f000439787a5004e01e438486472bf61d1cb8481c48e8f1c544738093184e60ecb4382e68e5f000435480790e2a1d12396c129140a0154a4146fba14e42341109078820f028466940278df6041c01380868e1b3d547bb82791e1d1bee0838027000201e43d186fb05360414096968e8df701e4083802700021e8c37d870902591bee03c80012d1e1bdc215410780021aa403c87150f4a0a3c39f41058df6041c97581052035041e083810920051c26252898a8df7429c0828fb28def1c54b3b8c27014e03fa207cb09081e2bea34fc6f70df5089611288730d3d0bf653b8c62811f1be4047422b84560bf494146fba5e21dfc97646f78f0a1e4c9a442fd84560bf2376d7a10d8b1024b0f46c38d6a1c3216bc70905ad0bf617e8ff080f301e400086b5039e1c32360d5cd18911afe06287428d570314667807a88ef17f46db42dd85ba1e0c3ca92f085bb4bac3c29342844b2f2443c869e82331e443c1934881cf1c4c452407980f211da071c5e7022d01e603c82dd044a00044d882e305c2039c07480e30232102420083fb0f6210bc25e86a90df21bb44118827103e0e7c23880c5018e115c03d87451ece291434285d719ae0c94ac7834c8d4f13c44c9407980f211de16e822505c21024043407985ba26c411282e305c2102425e80790d4e00e423b976e8d4f1dd413091f31f9e466c37d91c080f3089416e82e105c626c404e8407081201e401c96d52d6a0344c1d80f480f35a3c03d80791361186e67d8c631a0e4f5c676449b8d62500203cc00100d23f3c8e084f100f10b761128305151e1fcc04342258d2a0b74184807b044a047c193c7d320bd0b762fb86a70c360b74210839f1716089404984a30936461419391ed0f0647ca0bec03b02f9126e411986f1e723cdc8c291f509360d4c01d911a864f1e2419346a78bee186c0008b510cfa0bfc9fd46a1ab9e576234fcbbd176e21ac5dd461b8c361a568ab91848cdb1be4335c4770125186e00087a50bed0c0608980272d4e3ddc94192370936105a0c9d2eb15ae4a6a089c1132506596c97640278602009c941410182023f3a0c6c059031a0e640c997a28a0f3a0c74288771d01036697892ab21f64bac28380d8806700cc91b9003047e4bb2305c86d1b9d09061f98241200515fe1668a2103e20b2c40040f981f23f3a271c4e30d2915d62ba8fce8203438c08091ec8aeb27ec8f742a182321eba07fc0ff054114562048946848309049754215842a470207cd05f01f2438a271c4e3218203e488144e3820e040482044bdaab25a8443b84bc899f2a845a344bd90d234ea23ec81b104211f224dc81f104e052423ec91f042d08ae4c7822d0456407223dc1412845105e111822125b90c060138301246d0c9e17f807a85ef126498b42e98cda423216ed1852336088c8ee42c7857a2e2a15fc7f729de0b1c43042278c2e531a043c227010d04ce09982f6853f15f4ba3857e844f105c549403785860afc5c54001806e089c00082ff0aed08c615e82b2844f000417f80370ae9018615e82b9099d00de14f8061006d05c66278c5110ee311a01bc03700020adc23d41479536312c4358c4c826704cc7c88ee310d63b82099c86f10f621d47724037853e138c000847d02e200dc15e82b905762e2c36081330dce1a9a099c0c7019a1b140439473012608c4008805700b611cc2fe839b0266115c2eb87f5103a0c9c9ff815b069a014ec378df0806f05c423e880900020a7c067807b018e1324271849b0a6e19ac3618147058e0b24360851500a61a843c384eb24d64b1c99c8227006e4ea43c088d70b3e2474b30809280a70a7c067807b09360004271847d101205c40a382c90a2a014c29b866b0d7e25620a3c07b0a6e1b9c03d86ab028e182c17482310812021a0b8c47d00020a7c271847b03e60af415c82bb1716288436081710d8a47c43bc91f282e3031c32382dd28e6024c02b805b0bfa1bdc24e84f70c42186c25e817085bb128c16e447d80020a7c06080cf09c61a7c23e82bd05722a3c26782f716de1cb4353d3470ef24d2216ec0c7019a023c07882dc88fb11f414f469f80020a7c06080cf09c611ec15e82b9151e133c17b869f2f1a1a9a267d735099d11ee23d829e8d5714dc335849b1556167c028c05112b10a7e14f86aa8dcf1dfc3c3934c8d571aac37380008e574c4c3f246e785fe0adc51146af823e00e4b8f46ab80020c0c27186ab0d5e0af415d9765114a0104b9946af8d5e0002372d2bf264a09bc92b46ab8dca1aaa362c225010d1aae00082ff0d560af451146c1873e10a2355c00106060bfc03d86ab00725d944c046ab80020bfc18186c109c6288c15c976517160114020808726261aac5558203104632a2360c4e300021b0437381230afe15ec2328a8f05fe048c362872a8e5b1e1c113926a8e5703b466986a6844b466c7e7822523091c26383887b10ea2eea383d87317711b9e36086e58d3e0004362c2bd0d5d1b0627182f700020bfc204830331be63844a386750d761aba35fc22723091aee15e80a12e6a097a357c2ff14451aae355872b25211aae355822522c2495a355cfe504464042353c6a70ef249ac94f8225203d1a9e950926d044a4082350c6a126821e1c99f46a18f1a) (ReplayFast.packedGroup 6 0x902017c027059e0004387815101fe26c435a802f007900a600080e70f2e28843d187a50d52009c366815100521c04026829300a209040d9851305c901362bf89de80530004073879714421e8c3d28775004e1b340a881f12026559cb5b96af000a003c02682412d1e08f40e780d92d9e03442608587005210ba11ec0e7004e07c400087971442404c0a887a50f46559cb5782412d1e5adc00286a9047a01ec106870d13625b3c1658029084d08f6073802703e200043cb8a21202605443d287a32ace5abc120968f2d6e001436687350b0e08f44d896cf059600a4b95423d8cd20002073c001004e1b345a880e71b525aba073c00101ce0bfc3a180270d9a2d4401b8151007a1aa437f823d09c613cc5188da900c908f600080e705fe1d0c01386cd16a200dc0a8803d09e203e2115c50b176d039e00080270d9a2d44354815103e2559cb5b96af002a08ac61880e7048200f2073c02703e2000435486cd16a2559cb5b8015045630c4b578151007a03fc27880e70e7908aeb5b80150d9a2d4435486ff0bfa07c438785852d2a214403141ad89063a020a8c303000206b40e7842b2cee1aaa06cc2610536036417c88e90a02140c11b8150844b19f43a2420b9c2a07120d6c303004e3a7c00086c31361054693682512449016e0638744805f1b3c0f887710925009e013802f0ece016a028c051094603fa09ec0c70d7d049e14d8106822718acbee410183fe049202dc02f0002009c38784090ee21dbc093811305920bfc03b873f006a1d0c02d81010bee2a3a080c3030caa0004b7c82bf093626b432386270c560e6c04981c930ea2aac0808fa71675016e017800102260bfc3a18027006a01dc03d82bd060610243b8876f024e15f4278813d00b62a3a09ec7f70add049e38781ef0d6a28ba089d707005d042e09e892281fb4f5c60e403d844a0542017c02f01fa042c013402f805e021c00081130d6a049c07e803c8227049c07e802f0226021a093c02f0002009c38786a90d8e22143b9937d0e79046e049976f0bfa00fc25340fd805e000407e875f035903f60178001004e1c3c35486c7110a1dccc33873c80b71f4c174405180a219b407e403d82262274115402f805e0004013879b021500be000802f0e72009c3cc87970f36016c1548295041600f449f822b01fe5a3a02dc001005e009c3cd805b08fe0aaa02dc02700021e5c3cd8113005e12f43cc8079020a1fe4c4d873918e6080c10380c52d1e016c10a4105947e290c4368a32805f00040828c6b0002009c3cc879b00f6049cac982d50252009c00087970f36044c25e879900f6049cac982d500f207cc08287750e1e5a3c017873710a2046cc4d8c272efe024c3b18c73270e06ac2fe9884805f044c03d87450e8e1ac405a802e824f0004013879b00f610acb3b8cce80b7024ca3985fd00b6129a082c0012c560004013879b0f2e08ac03d8799047a564c08282d5024e5a3a11ec02700021e5c3cd822b00f61e6412184f3095608f400084f30992009c3cb879b04561e643ba824f018e5a3a127c3f3094248dc9768d83087e4ba2121c02700021e5c3cd822b097a01ec3cc870f0e8a1acc4d68243047b0b549598a45047a093a121c001004e1e6c3cc812b004e00043cb879b045612f438787450d26202403d87990eea5a3c38483f307ea4aca017c113005e42ca101c5f30fb220a203cc435086e1462028c0512081009e1018079004e000438a9735051e090c14a828b0d3e044c3f983c28517090c03c8001004e07cc35487f30dd9090e03c80010e2a009c1019735051e0a5439c82dd0516090c28b87a3022628d4520887714790b7600080790e2a009cb9a81f304060a3c39c8a210d890a3e204973a85170b445c5424383e60b44b0f40fda1f603f49754203804e000403c8715051e5cd435d825f01560c144bb979a80a3429c08190c0805f01446a9402780f200040178027051606b62fb8086805f000403c9669005d01760079568805f0c14000802f0e7601ec01387b109e21c347888551011a13b427085630ad6044c39b80790e2a07cc25e968f10a2626c04986f701fe5cec0d5940f0daa17044eb805c80a3423434b9040805f009c18281130eea01e400084bd10120144130829b005e47ba0c9c03b1c2a1d84a3c801100b613bc30f891080a3009c1828113097a000403c87150e8a1acc358849b073e01443849637038a5c0c4d58c2680a3009c1828113097a000403c87150e8a126c1cf82430d621acc349807b0e8e20243ba968f016a1c248598d53218e423483c90bf05ea25640288b5d009a024c045897d08e600ec35181ac80a342340288fb28237006c47388513135009e03c80272cd20002084c86b1bed009e3a6800100f2009c08d83df0d2a1d3c0998109032613a4217839f10462a0cb98836712ed064e084800100f2009c08d83df0d2a1d3c0f986a90e5e1cb2084c00100f2009c08d83df0d2a1d3c04386fb02660424251866a8213021c09982dd032605440848417060202cc411803b007e05a4b6c82028e9f000403c811b0d525de23a6c00100f2046c70d472f8d020234c1d86fe8d2b028414d874c87bf046c00086a907be01e2336c10901f6440a08dc07900021e8c01387a50e5e19b414d842b023604a2336c02700021e9433686948e8f34ac694886d1a45105e9418417246d)))) (q (q (ReplayFast.packedGroup 6 0x12d473c4119816601740358c591c061154a4c83e70722051408c8e8d0b8a01ec4a7807103061f5cbc18cc880bb03dc035886910de06246228ed10c821154a4c83e72af239fc2e2807b1d6a01c40c1859300b9062643788690166177c320845507ce198c03d8521016a06240cf8301185a5cbcabc843b2a3630fa0cfc15f28aa37ecabc83de831321bc434818909b22f5a0c4c0b307ce01ec05a94990b8a115432085df00d6060c15f8ca52af201c40798cb0830703dc0a8d36326f6107c1688068816701ac0b780b302a23abc61c80bb0f96057c4e18dda82a302cc0e8806b02de0f8c4348c371bb2390c6d38384816701ac0b780b3195e3abc61c941107c6384c6ed87e71c890446434886f1d4d02ce0358213293217141f380f700d64d8c9bd841f05a235c2036c0b51b1501ae7b895af0c7e4ddc2b393890cc614842a780b300d62c8c5908875164901ae6709389273e2754a4c85d907ce0f8c1e984d9022218e40358bbf16ce2e045ab93e910720542035cce1273e275443a86390b022d945d28b7f171e276c4ee8b33072205149f4864b08c2057c1aa8475128a252c18b83150fda2034504892d0c0e12e425b848500da01ac21e4111978a2cdc5c98b6917522f040af86db072205143038075169902ce31f86630a9e148467083e727120f8c2b3937707a60aa4ae080b30222060c43a8c43185630f45ea8c05183e2fdc31c87d101aa20e43928853136a4e940c498c11c32067c6064183ab8230b45eb8c3f18aa301c61080d52bba303cc1987491c3224f4495944317d904466288c4f1876300c6148c1d17a60354aef80bf30661d2470c893d1256510c5f440b3ab824e2467094990b860f9c0fb8111016505463929580822321d40a8815f03060be403893f71d6604446c742f99cea39f4a70894527d1060e6e58d4f022237820a8c7e1136e054465a8c891fb20514bf0912282230bc408840b3ab82338403d82f101663b5417c81451bfd02ce3f085d90b860e2c1ef8391030601c42c986db2fa648248f380b31fb1060e73b8e7f29c20514458818287bf37342c98de287171f844db8c8b239e0e4421191e683ef5704670938907160f7c7678cbf1d7a3a0c0fb8df887bf0f7c0af83f3072240d475885931cf50fce6ef85931b910f7e6508c87196601c41c894b887170f7c66042a9a712159c154834386860c0462a886b18ad0d0e1808c4e855318fc331854f0ace4ddca4c85c519c24e24154848b06860e2c43a886b1d160864762438b87e60e2c74443f390de0b642c98e8c86871f841a189b700e2024c7ec42a987c6122c15f83df05520fcc1fac2d91d790fce52388bf0dd2537443485931d0d0aa672e8e49055238da1efce851dce164c75f42bf857e32fa1e1c419128d0e2e66282191d85044606a852f29c204421b3c0d506ce04421c2c1a307221ffa0fbc14503ed0446450811086cf60f442c895e868732944358ca686030c0443a886918a50c0662c886f18a10be67448ec303ee331217acbc7178a21ac5df42e990d6380216eccbf198a21ac66342d985b221a443a8ec085b33afc4378ec6858721bc43a8cc8857f330c4348cc08553164c64f429b90ea21bc74640bb8c7202ea128ca47274e094214ac0c728fa0a54314800506850a56a3e86292906002c1a1428f907a0ec2145cf0904da3d2202ecb37196e32946568cb10bbe02d40794013834a004c00a8e6880270694734805d000a004c02a849084a314d47fc424fad720b92120c38b0481090e3938d5d26a610ec68e4241980e0e14607423fad52476c1a99180847b02b412f84ff0cea53d2112c2cd063508567e591c9047e45fa0d9cdfd10d237ea0d6d5db0961054665180711669049e9eb8e12823317b4b9640ff926e1252079c6370e15039e2188dd6817718ec0b74051804a3f5a01bc03700de01cc6154037972201d45914033b0ee2faa013cd771a3d000600080330582009a019c02701e60002017c673044900a648e88ea8003009c01782c3144200a40f88001060a0bfc01980590a9600dc77e86af0bfe1d0c09984f309e2269cc4d4037804e00bc019800101760bfc03d82b7064d00ce01782ff060a009c161802902a200043a18051039e139c27984f10a3612ac0198a8f0bf2046424185068067000418282ff0e8613c427984ab039e009c16180370066021c2fc81191ce606b2028c02f060a054402880f905ad01460178305004e054401b80f9007900ce0e78575154900be017802902a2009c00082150066016407f81cf007251ccb8f843901ce17fc3d884f1024e0b942048401097a01440d997a281ff009c01980011ab63a7c4d84033842a00bc014800101fe073c01984bd0ece554c204898b05c903fe10a802f0052054401381f1000203fc14984cf0ece10240198a210d6a200210ac02f2e0e04ca0d9c9251eed039e16c8a5b2d7103662e189f080a33e6c7bc82391ead013624d885127c900be014802702a200bc02c9567043e19cc33f86d13136024c04585fd105211343f2402f805e58840a88029000201340e78033042a5a3a026c02f2c4200a40a8800101fe5a3c3618032805f00a4000802f009a03fa017c02f0fe6054401e402f8052054401380010d9e00bc3cc87670482009c0009567043e001433480332d1d00be0008029005e01360e7803302a2000404389130d4e) (ReplayFast.packedGroup 6 0x274a26bcde33052373225cc55709710e961d28e2e896f12dc66488731981133ec37902f090912e69f286f90a8512de43c886d19850476c6a8877023912c6c8686eb100912bec8a866f032912ae1a4910e821f0bac08744a7894e21dc03044a79822398a1c5c0bf10f20e2a251cdbf10da3702250c86d170512567058b6a88db1964acc846d1cc50c361868877061a21b471641ad880e06b2249d3572a29122ec408124890b280c4e844658bfa5032186c30d1c5d046e0b08b6b08fe61bc32c839500de0e1c4e08253135214842998ddb1b9e37942fe86f926fa119408d44838df25f5223fd4032c290ad69e482b488eb094c721446d90da3992183c65902e1084e183821288b318dc66541478eea051a226c4bf0a8d112e2ee944a851b11644a440d9860a03620c1c52303050176146805c887f17fc25743f3845a0fca0d7c2eb035d080e3fa8202887b04545e841378fea04da21cc4f31c190da61f6836888630bac42244278c3a2662119c23319bd1066110860283db10640f6441788125a8a1f9c7930d2d0f7eac88b728787112c9c641af841e06ba1c5c87b1c550e16423952e86ab397c4398e66862f00948fb431584c6461a186c8711c550be656a897501d21da4056806505c507462ee81d0810b15c418380852fed02462af897501d226bc6aa846d012107460b187f10b0219340e8859485530984108977f0451090e2958a573012523a042c5710109084e3b4894115a907460b1858103461774230895312ba230428498c082df21e44368e6082bb0fac571411b823640120a8c3c3312a0232079d83d12cd039e394863b10a501ae182806a81b31d9c2048a1100d71d9ca2084092ade251c30b80d880c321ec72f405d81420182011c2cd004501261f3807b07ce01ac154874300ba33849c487e107c60c340738049017603cc394920c81e74e24ae08ce108aa3dc49cf971b136e570c43a8561107203cc6218ce12712115473e95c31d66068ca3b85212932170c20488650e92143469889270a5903ce3e88de10166372a024c0e7061a0f9c03582a90e860174670938908aa3dc40a888970092314461f8c2d188a084c62a404980ba33849c482a901ce225c22a80491d123b9c6ff8ed501e63b0a024c05d07ce3384154806b0e860c340738151112e01249c487e108aa3b4473f8a0f0db61c0c9ac4049855201ac22a94770af2017467095c12712148418680e702de057c1f3874302a21f840ae87272932170ca3b8ce108aa1904204830310c210b4982862b0f26012424f824282bb3a140ae8ebe82df32dc59b8ca51982322c66295c30db60514bdf8cb082a34e246708f71273e0544b978c5482a333849c4971b0e4e570cae089b728ee148422a815f02de3a246ff8ed502a23b0a0b7d3892b8233844db864f2e361c9cae194990bb251dc22a881110165f4c0b78409060610b424f8d5d1a6505be2c086370f9e1f8c0c48dcc81cf0c341f3806b055201749c483e31ee20f4c18a889705f233849c480e7017605bc3a187e1062e3a947208dd7197a20e40e84317a7123384073845528ee15e404694990b8a170c670864108120c0c430896d085a18acc0883c30092127c73692cf08921af218ac05d19c201ac0b782a928ee14849c495c108aa3dc47558ea71bb232b461b8e6f173e0e440a2815f0db6570c74a860700ea34a2186c06b055251dc02e94990b86115407b95450af10c063e8957118850be661a88751865039e0b787cb01cd0aa6a4c85c32f320172109c6db01c10576070880d02b9060e21d8637030507de039850e80bb4e2402e419f870e5eba0c4c4b508c2148c4a8892f09ad046647e845c81ff3a2c4358e8280bb0f4c035805d01fe3dc422a83e719c201ec08c8ead178e315c76b8e011d165214ae181451dd216ac76241199ee20624a4295c3033e046441b863b10d61ca47678df92e36313c0e8c85328ca4fa208ccc5502323b520cfceab10d63a920c4cb9d16462d9c5e2939f13aa18dc41b9582830711844cd41199bfe05147618e890e963b9a07fc05d00d60f4c7b8864108aa0f8c1f3866319c250f4290807b01fe5214ae1830105b204640c18d5f1db1060e0c188751cc23aa46fe8e870fce02cc12c8d848307380c7468eeb01e63aba08cc86910de04447428dfb1da25c6c08c40ffab6e4e7c4ea957901fe21a45d08b2716d62e545d5872902a3051456140ff93aa50f45cf8b69164a5fb45c980ff1751046621d80ff896a546c0a28391061a0a1c97c40f3828a16aa059c4b50b1d01766708f7101660174035845529320f8c1f385d91b0e03cc03d80ff18863b5c6f58e7d1ca204640388cb502be068ca6d83ef27b503fe05a87290c82198c29083e708aa03dc03580ff0fc205440de94ab29fe060c3e89572830747646e541518fc241b483487d12f8e54646e54119a932171407b806b02a103fe6028d952a3a30aa079cead186a05bc6eb8e4127d21f9c4a28e11274a5044a6d8caa816701747b8806b1d56315476a8dff0c8211541f381450bc2198c744807b0b221484038843b016a252c07989351d86136c2ad8cbd1dcd01767b880b307a6017408c8ed90c820f8c1f3863b1bde21d47298d931da61854394957910a603fc75b411980ba02cc2ef81190f9621d4320845507ce198c03d8521016a1ca4a8e8c2f1b9e3a1c0a29579293e)) (q (ReplayFast.packedGroup 6 0x314b9895fb2efa1914c3f89ab01fa00ec248988101b503f6b9880c506120f9c2b740538196197c030938907360f9c1f080fd0002213c029840b2b7e078cb058b8b13e60b5495d40fd81fa032c32f806127120e7c1f383e118362df472a8ab5156638f403787230a820004029840b2b7e078cadd8b8b012a27ccae98013206103f6030839b1426032c32f806127120f9c07e81eb000221e41eb8b6504a637520f5c0fd27120e7c1f3800110f20f5c60140fd8cbe0f840f5887901f907ae1cf83e1312102562fe83e708ae06943fb840b2b760254aed931503925c44aba40cb80c24e241cf839b07ce0f841bf80cb03d60c2406297310856044c0a183e9091600ecc41824905e632ec72c8c4b1bea3b940d18e21107a0c4c3f883b308b90bcec3684b7280e0d520f5c0cb00c24e241cf839b07c207ac05f8b751c42303c7048c9505e601bc1d2825113ee385a0f5c0cb00c24e241cf83e103d62f046608edd1cbe0c0462841eb819601849c4839f082607ac65d8c4b1bea2eec0d183eb2922230445a89010b5e11aa0f5c0610196104c1cd83e707c20dfc22c81eb166e322c179825330c60c4c656862f2fba136c31591bd084250dc25b41eb87d64f0cb60814311824e940e288b512ce033c30c8b9f0a7a07aa22cc39f07362f5c6038b2502c6068c1f595d705e615249458c450c8a136c8de842123a9104e9c483e11cb221cc73382ff04131024b1140cb87ce01849c4800107c2014c08983e100c20e6c9c483e70002032c05f8a1f10f25d2a029c20905560f5c02942ab82de3952104c86b10f237dc1eb8e5a8197032c1f38061271200041f0837f04120aac1eb8c871be22d94180c1a307d64cb430c42ab956e39542708ab901fa05bc31885148413032c1f3806127120004435887904120f5c6fb976916c632143fb806f04a255146ee420990f221ac03083e727120f8472d82ff2e0d032e1f38061271200041cf839b07c25d5443c80cb017d044eb9880c506120e7c1f38457073619543fb842b0916620444c819308ee04a207ece3f04a62dfa065cbd301fa300a04ccdb92abe3932030c09900c20694a0883a1041204ca04cc0611ee2104a030c3e101960e6403080990c82044c6628e631dce31546a182ab178a01bc17982511d86197474480930e063622089c09900c2032c1cc837f022631945f58cf102be40d46708d3082270264320806101960e641f383e106fe0aac67086610cc611541b887e1093e00dc180811308b221347e74113822636f2180cc1f180a0c0422c42ab87ce190418480c52e623384ad9977d039661fca3c8703270638540238125044a0aaa089cb810a12394204cc06101960e641f3837f013233147708c551a8604cca3584050c56044cb268bc48227057c28197dd1d55026603083e707c2000404c88791cae0f5c6f940999bf20f5c72e406181960f9c030830901325cf4099409980c25cc418483e7018a032c1cc8ce12b6651e470a856e80c3032c03086410132044c67086610cc611541b8849f09260bfc5a68d3f1a3a01c4c7444938fc2124c037852d1fb1124e3f0939f17822e4c2498a62822719041cc8bed18a21b7467086610cc61f84b97849f24110266030864101960f9c1f0837f013221d467086610cc611541b8971b0fc2127c270811308b201bc68c4459a072408c1eb850082271904331852108aa33841f389d5169256dc22c811328d513867278c9d2fae36ea266c3d716d50266030864101960e641f383e110ea3384330866308aa300cb8d8be9183a1f8424f8c2907ae1b849a5406181960f8403084cd0a560b5c0998a8f0132396465d839301aa15fa04cc0cb02662a3ca35862b07ce0dfc270887b02be140cbee80988a57133406583992ba111e6600856118350186065839907c20dfc03084cd2ba211e45dd8cbb1dba34e4179852b00de3b94128857fb12a3aea23cc9e910f61214b8d84791da113361f0806107ce00041eb89fc80c313340308e58899b21dcc6740cb81960e8222ccb9b171e1b8403a845881970f9c26695e72cca2ce40ab97b32f521adc0e280cf01965364af79382899b13342bf8f71068915fe24284cd9ee2133226dc3232b46248a266c3e7099a136c1848575818a5cc40c7856f891610aa266c3e707c2150c2668ee10ac30f5c00044cd86fe379c00082dd07ae1fbc69c8edd19763b3436e94170bbe133440c44db8fc20f9c2b084db0ade1c1c00083d713d23b9c8aa8ed48adf38ac4e2977489b721dc26d89e88ac30f8425345438a86395a174c2e91bfd157e5e593d717b5152e54b94e28a8f2f9c1cc8cfa8a87633c72c452f962e2c6c0708b188a5b20447ea42c58fe20c4c16243b391fe24341d9452ba9b6057cba4423b8fe208ea28dd6071be50916427903a823322c41f687f1023108deacc8e56842b085411b8fc5048a463228cc6a10d81144e22a8bd92af234745f683dd1a59143e09d8a148a1b1b74a294147828e311a284c06f29710b7616e8e1e87c30fec17f83e08a0f141c43983a5007a094c75345079c5e3abc1298bc88a0718cc29f96ea85870b0c70f4237842a08e411b8fd485bb0e2cc6542c39c4621a471042bf857e0b0c16e45019fda33c46fc86df1b95136e24295cb0715066e46a93b709b6066a093c1271bb5138e8c083312305138650d8a19096e55044f444db8022) (q (ReplayFast.packedGroup 6 0x1a3c62d840e87170234219843526ea1e6cc21418787c6004c219800d086e1a1c33c820d030e1d1439f86470f4e13e2185c013001a007c00d8679002a0c2c1c580d1074a3db41f183b3841a061a1d2c01300f6003433c820d110508ee11d8d9c87170e2c1f196e687170c2c3239879002601ec0468653001a007c00d8679002a3db41bd85e303760d121bdc9f701190d161068c908617004c34386790e8a0c2c39f4327809253420c3c07b0566061c903430b811a15443b48516861348cc922833f22510c063f2834c85ff2c0c29f8ade85fb00948f891ad1afa470217ac0e902490bce2ff80892dad0b96a4e991c83bb06940ee808d0b4d027e2fe830f0ae21be424187b10e1e027a14ac6470ad6031c5388d7900fa4ee414a42dd80925ce2162c2c5050a0a0c83442c5a0aa0a248c742b588460762155c4ab2231094e2118210847753141328bfc846f0cf48c1422f845e09dc14291ca845f45fc13f918e841358ac0ec41f7a0b6417c13b905483c703a417241d9840a29820d0d3af1765067e321980483271f4cb258326830f0af415d8a20804f009c5a7417f8bd6067a0b9c16d06f60dca0a9c7cf31fd03a60748d68824f10cc9fe808c82371b7c74441198a7222b42c841178a3637d2089c485068904366f38df31a423b2a009c2ff00260f9c2174109891220c207ec7d5045e19bc2db40e387160b7206dd5b705e9032e0848df0818b0aac4358e5a812b180425787d5105a41f4a744061809210a2009c3e700260c2c0308407085501860098095018a032c0098095290a018425e409580c20f8404a839b073e4e2406d805319e633fc5f68d0d18ce34e40718d4680a7014c17e80fd021a33b49eb8cfa821b04344368d00821b18d49eb886d023503f653d8d0681b70254b108012812b0184009809501960dfc6a18b4d18ce351c4388d390c82144a065c013012a018418583e707c234346338d4319e6572cb9e8cfe812b004c065806107ce0f841d08f71012a033e5058c64812b025467d80c99a6e5d4c6764095800229d41eb887719e1018600980cb0026018404a83a1018b5cc4062830b07ce0e7c06496373102122c9c8803b0ae2064c15a8e15103a5c0ca3c409988da08da04ac30b07ce15d2030c01306160f9c1f0837f012a0e6c1cf93890132033c06d806101fa2f5c65d8c8b192a332408c861881fb03f46258df51c423b94bbd854a81fb5fcc07e806f0bce061c45893a529b6538c71740fdafe631646078c0707de1fc4a7195d71999018672c806101f9036e00996210129033e59b8b83164a2eec5b48b750bce045cb108bc88147057c294895f297a22c42d681868133004c04a9389073e0e6c18583e707c2018404c80a3019e036c08685611909043600083d718fe094c64040db9936323c1298c98819f2f342b08bce81472cb42b08b2a813310ac1f49389073e0e6c1bf80cf2c42036c23c806f02be000404c883903465b041eb88c1118e374c6d68df7116a271c31d85b30fe2506442e8ddd1b8e1d2437c94330aae63e204cc47902be396c6dc8e3d1566381441b863b01321fc4322884f0146068430681c90396050c0ac8153016205fc45888b3116e4e944df89311146076442e84dd021a034c3a485210c26391a051c7f10c9e028c2d98609117e391c2d485eb12ae1da42598e3481b7036c0af850310da049c72240db984621b456340cfa7120e6c1bf9621019e2ef45b18b7d04762dc2067c0cf10da133400040cf90da2e1204ac09507c20dfc06d80cf1dda33147318bc507de044c62a806f02be536c4fa88c11daa22d467081870bce3b82089c3ef06fe0e646ff82c51c55033e06d809500260f9c0678b37023a32eca588f710ace0dc46708ca5155232b45d18cb6819f036c04a801306160f9c1f0837f022610ac1f481730346033c0f195e92c921904abc94b10ace338461f8c2d186e311406a81f683c70e647b881e31bea572c71041e388fe572c1864173ab321904abc94b11ee2392c71c83dd1841044e32780db012a004c1f38bc90fd60a4c320957929623dc42b3866106e233845d48b93164a2e7c2ec97ed2f2e01d40af8ef71241036e009830b0411033e0af939d26da075204ac09500260c2c1f380cf0856273c7b8800107ae37cc43484091bed033e32c887710da000421583d70812380204ac09502f60e8400980cb86160f9c569409580260f8404a86412af252c47b88567182e304c4458c1f19c2305423086e12cf2306204ac3e700260c2c1f0842b012a102411b4095881211b2030c0cf0e766054bfd401387ce01849c48013012a0bfcaff8086812b004c030938907ce0f8404a8113010d02569c4839f07360dfc04a8cf31a722fb45a68cff1a1a319c0b081a307d64f0ca7187ff028623049d28d33116a259ca0c95ad1a3a3be46944095a7120e6c30d9389000221e468483d719dd014e5ee855f17bd004e0309389073e0e6c1f080cb0cbe036c0298173160639646258edd160237d47108bbb1d4601bc2a080131dca1fc41f6845d120622e44c385a71d99004e32f93890816078c5c595bb012a574c0098fd282e7018406580db00a6197c9c4839f07360f9c1f080fd02e6141c20581e32c162ab45c5417387ce27fc500986d08164facadd95db02e657ec98a95e283d72da41298dd881fb382461084751705036e1cf83e70612) (ReplayFast.packedGroup 6 0xc044188105147e28cc5c588790f3e28da180c0490fee041217fc1ef03e207d40fc838124b2168490942c9953202fc43c8aa2854b00340f7805b084607d45328689003a107c00580190cf61a3410e801300f607cc1f181bd060a1cfc84a8a5f0eae0d6c199832f151a08961d5923080b71a340f7801d001619ec0fa805b044a338450a8300844b004c03d805b00020f6c1ea83c9157d0346009807b0d1207cc0f7867b19220eec39f405b80b604f40688409151221cc53c886f27122a02068c3c914d6016c009807b0d1207cc0f7867b03ea034411283a707564924137873f257508961e48a6b00b604f4009807b0d1219ec542873f0e4a5c62068c3c914d6089402dc01300f61a240f981ef0cf60344187959300b63242068c9cb002601ec0f981ef001600641829593192203442788567148a29e4299854514e661145364225827a2a14009807b0d1207cc33d9252840301240d9d86f019637d209ec13d1be2061c9c481b31bf10746a559062830f04f46f88201190e07445b281871bf23dc4a4c84551806170c6e485932a8a377a100c13d2b8237c20e8c187027a37c4024801300f63384ad98de92b5e37246ea843b1bf61d0c3f0971b0e524d54280870329fe4f144034187827a4e246f8413d801a29f409e986f0ce2121209ec01300f6061c18181d10416030c9d9813d17f50746006818703a2321c2678659002601ec100837f0606300c0af8a7d0892089405e898b04be08bc33a8001083a251cc37422598060aa406e8129024a148403381ff1f6a1d6c3198dd484170c0c009807b042258ac53042018e3e61ba0e8ca4b030f300c0c38c8704b205845b28dfb30de18d467783872dd6148429996031bbd061e601818716ca133c6dd80bf29c6230445a861919dd061e6018b6530de60cc3a48771082a377a0b5c6172be1049eb1593b300860ac2036c00d00fa020c9c1806d038d043e3f88163107a068c9d288fd121626fcc6098ab07622174069820f1af501e600a8078811b0034009802f052a39c203ccf711bea01e40468485081258da046c39f003501e623f845130dd007e00a801b860610ba00ac0150606006c1cb8db2803700340248df5002a0c0c542801b1c0e37b41f18e0f1916004c00f814f02aa06f4ac48125031e02246e6871f1b7e0fac1ac8e03107a0744c3782f91bc5007e7078c8b07c636fc1f58359009237d400a83030036381c6f68013003e102420e8e032a0620f46e681d110e6378c17c8dfa803f00341ac8015150a0f8c0248df5003e37fca0184852c1655bca2095010c565bb403e806d828251b200fc00d009237d400a8a85073e19c4ba78e0310e637ea00dc00d19e60f8c6df8a851c1e322c009807b285a579c2fa864502ae0804c8e97c51b66030c54389b907d61074c518125044a28a200ac0491bea2da400a95e70bea59940ab86b7003637fc9de950d10e21ef4a998e02803700345b4801502ae59940248df5150a0e7c338931d31a653f4701816b007e21cc6fd808f2d0900560068e0f191601246fa83e31b7e068c5428ded1c0e176c00a8dff073e18043388e0307de22f4c378de306be0c1425c8db31b9a058c45540159c1e322c0248df507c636fc009807b1012500c24297b508120c146d983eb19e60bb48e1400d80f2049c586806d00f20ea409386870d161a3c340867918b62c24093808d001a10dc343868b003e1a3c21a801b0cf200541528b03002601ecc1395470eb21794c7089e705fe2b7c3a28a212e6a18cc05a80d31eda043c1d24127811a003421b86870d16007c3478435003619e400a812710ee21d41058afb054a004c0c3420b80da01e41d4412780da01e4343868b0d1e1a0433c8127160e0ea462d4127802601e4046800d086e1a1c345801f0d1e10d400d8679002a049c57f886d161e061ec1395470eb263843a297351eda0c141d2412780da5f04046406d80da0234ae1806d011a10dc21a81270ab631e2093c01300da012400686870cf21cfc30898e1076501b6009807b0d1601e433c87dd011a10cc00684370d0e007c347843500361a0400a8c5b00da049c5868b0915ea0a944388187304e25e43ac80d10e8a2b7c4f38acf2e6a02d421d8f6d219a0e2c1d24127802601ec03c808d0866003421b8687086a006c33c887710da2bcc5838b0f304e25e4aa389e3159a034456e8745016a433a036c6810d1e1a2c33c868718b601e40468437086a2bfc5778b03063e2bec152982712f2551c31289d915922b64290806c80f301e409382c9001a1a1c00d8679002601ec3a0837b041610ac613834484170dec10586810d1e1a2c18586790d0e316c1648079024e004c3a0807b0866003400f83e3038606f44d1820d065229fc8998ac5254e0cfc980437b860601e2105c2c900f2049c343867900261d04046800d086e007c347801b002a0e947b6855901d206c41f1820b02490c2e03c808d0aba51ea164cc8300f1061e04684352a8e2c4203cc015003e004c00d800d030e3db4185807b011a1a1c340867906f601e43d4873f041a1bfc2a680d1149101e603c82c90a2d0e2e3d4862486f7005400f8013003600340c38f6d0616023432984330d0e1a2c33c837b10920e2c5488423262620521c5c01300f600343438679041a2604182873e830f0c2c009902f030e6384323838b0d0219e434393890d16))))) (q (q (q (ReplayFast.packedGroup 6 0x45220f4d17922ba0ccc8b341a582e606940f482010226004c70e841f0e6207aa089c049022507aea1b87d52b1a5bb20d2c20502e705cc0f5826f1c3a0802029d271157a09e497a402387c6004c0d298af09f6014c0e0802284df0034163841f04de07ac0b98013027a352426f800b009208040de83011bea281ca1b89ef0f760bbc6004301801a0b1c0b98013037a080420f826f03d604f46a484df0016121443c943713de301c3dd82efaed6047ca5542c7802601ec26f8a4902e6107c024820105de37d41638a0685df0b1c242426f82e6004c26f813d1a9207ac8f2421b80260f8c0fa41eb82e607a6211801300f604f46a484df009207a4bc98cec83d31074211801300f604f46a484df099e121443c839b073e33cc6df8db3180e0bbc0f592f514960fac6454147b0d2051a0b9c3e30092004c03d8019061607e4191841f02e6582c04341738646108c20f826f037a004c03d830b03f20c040b98013074a0ea408f8f7e82e706540b9821b03d10ea61d2811f28e50e9621184df0092004c03d80252eda2f9c5f6887917d10c8e009807b0602137c5fd430b89be463c0098301004a01ea180c26f0032123c26f801300f6268c3428baf001203940fa83032d8909be009807b00320c8c56d840104de07e4572800b0092054404342ff86020a1c9828279060109be00c83230616004c56d87fb07362b942168bad05fe09bc3e4943f2c7d09be1d2826f311e44ea1d2c13727424192137c4df04de623c93e4345a2523c7c1d2430b8026002c191801915b62b940a8830a8647137c0098a4900f50c2e024813285ff235417f41f183e2449a17fc7d506465e145bd93e10cee11920f8d13904ea411a00cc4df002601ec0f8801914910b262538542803307c426f801300f60b2400c426f802601ec6cb8145091900660f884df002601ec13792a715960cc400c426f89be07c4009807b083e06f413782ff224e44ac898913907565c3c71f87251c850bfe26f801300f60094b39426f85fe0cec1a3967304de4ae217fc8f704de451c19791448593108c5fd41f185fe07c4164801308460c2a164c1f108460d12152c2d7286e00f20f8c1f105fe137c009807b05920c7c152801303e20b2403d84df063e0af4431801300f607e402480868593004c16483a8854b0af415d80490f7e0a946d043a98026137c03d8d4d074f004c03d8af706f60e94b398281074e0cc47a881f520ed0e9e7a681f520e90e96009807b22723c7414081f52dc50dee7a98f4f06623c7a18fc31f037a0dec1d282871b2242921d2d2d9065e4b8a1bdc27916b10c7e5ad8af683e3107c20e82ff002602b426f807b06de07c41bd831f07162d4c0de8af704f659cc790431f837606e418f438b8c5a23cc41985c9314e27243f0437b8386070418fcaf704f209ecb3996e283e30bfc1b7801305a2107c20e80ad09be01ec18f8b531a1607c40e0852515ee0cc42f841f1802601ec26f841f06b229a431682d30cea1a145bb81b903e21f948998125025217cc24c949286df10241b7431f883e0bfc009830b815a137c03d81bb0386268c33a871d314e2ffa17fc4df002601ec17f841d083e089217fc01305fe0c2c18f834486b33d244338f02868b137c009822900f50c7e0de8d2f1a7a07d2185c00d002601ec26f82ff001601240fc831f0616268c33a8947010d0c7e13c8287260a0cf496c430b8602363419e827b21450c0686b827b216108965328a55037a089217fc049002601ec21182bb057a0a9417f81f9010d0bfe00982c985760af4056830303e30124b8e88a503e2462a152c01300f660cc5c58c090e3e038c547857b03e20e040fc925a8457004c03d841d083e2954112c431184a2ba485e833d20ed087667a8cf683eb02b405081bb03862c120f8c1f503e2087429485331d41087611581f58a4e07d42988535173107d62938b970a923a420f8ceb90a1614fc7494035801a002c0248423083e2a3c3ea849b006a587c04341df9dce0f640d58e5c820b4abc84e405b87be567c9224053815a0b44c5d81de8017002c542805b009229e46ab887710f22a0400ed6210279002e00e800b00b60124009807b0d1a1a240f981ef03e219ec029841d08120fec424810503f20e047b28acb0f163d444c6874480a700741ac800b00b60124009807b0d1a1a240f981ef0cf607d410e8a3f14660f8c513831310ee33dc9538a3b038606f40dd873f0e8a139cb10842d28fa21241cf81df00a508760f8801300f607e40fa81ef06c5007600e821d08022a8a10ec05b003a012410e8a9910da1024553421d88020076005805b0092087400e8a99154628443b3886d154d0076005805b0092004c03d868d0d1207cc0f7867b03ea64441cd87df003a1d141f1822519ee031c15282c90f9a4b6c95e826324a90b260f78a3b07f22782152c1ef147e0fe44f2422583e607bc1128a3f054a2afa112c1f303de089443b8a3b15760a960fc9187075645f2112c1f303de2acc5198afd03f21f341129274803b016c009807b03e607bc0fa92a7003a220a10ec00b00b60124009807b0d1a1a240f981ef0cf607d439f92a711060b24c88839b0fbe0076980833f003306f4562400b801a016c024868d0d12007400580190cf6107c211821d054a0c1416442a5802601ec02d841f08460bfc33d868d054a1f94bd985f30092) (ReplayFast.packedGroup 6 0xb4041808d024e01240998883034a10740448863059e1c6c18d83bd031e51f2093c02d023a0e7c041808d002601240d2841d275e604ca4082272a022184099408d805a020c06381a481135f6c3814083823a0e7c016801301061c0c044808d026a5aec2b2812c811b004c093811d01061cc403d9207005a0e7cbc881310855020e093801301065b9c2244083801a049c08e800b0732004c0b380a1042a01f40419383011a2b6c1e0842a809f05cc934804f25d905ce0b98277050a4bf20b9d27704fe48fa0b3c127023a457c18d82cd0249049e0168013024e0ab43a18013024e01ec0639592826b2d44b5d870308ce13cc2789650823b04742174131802631d208ec00d085a002c0098c0b005a05cc03d97fd2a0a031c3238035110602b416884ff024a59b416585b6805b0c3c1cb802c817b0bfcb1d409d861a0b0a016c09d005a0c3cb73409d87c600b204cd6b70f550236006818f08f500b6005802d084a0c3c009807b011a027420e948b026202f456d8099021b003440086730cea1d9cb9d825f001e087a04cc117013207e408682c318fa0c4c925410d823a0c3418983eb249502f609880bd002601ec1878210817b0034098808d013a1074009800b005a0c3c0e181bd0376031c05e80c300da5404b1e9487032e00342df800b002659aca458425061e01ec17c956f013204d43f0930115c204344db83eb061901b6006800b05e6031c090806d064a19dc33f86850e021d143d94135a79e1d14263978911e504c604e8013061e01ec2248208813b00b4212830f002601ec21584090002045c1ea8098811b4f74009809d00ca04c421f830f1b325a0c0058135011a06540928155029e03a2046c00d013a0194098843f00160c3c03e80832d5a5ae4c8e808d0f5504d61878347037a0654b78807d2daa086c1274131801a002c18796b72d5e00140078011032a4f740de8d6a813b0c3c04e93dd068e10b204ec00d0026366418785b7013a17fc04d802d2dea17d4005842500f604c444186a9052a1d12098cd990b6e17fcb7a85f50fc22b6c12f80a7024a06445328116813b004c6cc8131061e16dc7b2800b005a109403d809d013604d42b587a3085e10b41a381172fa2220c3f08adb044904d600696f5061e004c03d8135025228b406e80831ad6097c2c4816711061aa43644135802604d4b6a8c7b061e0b8c16f8797068e0ab209ac00d1ac6522204ec57117ca512404484a9013a1392098c30f0b6e3d9400985c10ba617442e386cb1ac635bc17c8470805b0c3c2888131045600b2098c3e308a100b6006839f012a0c3c3008d63132e087c2db86f90de63d940058451002601ec3e189bd05f20c0423882d1024a04a404198fb0f464e0c016813112360a1c9718223251104c620c823504f2422a016c013015a0e7c0bd807b15d60d646858351263a00b4b768345287e638c09a8555114e1ed4098831d06ba483c837828124350d460068601277228943b0825d10a22962115c00d073e025418786011ac6265c10f85b71eca002c228801300f607e41f187c3137a0c0405682d1024a04a404187a3270608ac1ac83a706de4ed21a3c00d0016004c1fd82f9018e070c0de80bd032a508c0368167064a066434287c50b7e56a2155c2ab06a20d1c6384351a3ce0d4c8c1434b86960d44271434ba22e4464197910e85570aac891432386463d447ca833d1f010c8e1918aed1ec10c8e19783491f1903c60788f0482df0f8c0248db91bee0fbc1f68c85282236b2086c0490219033606080cd001a525c9b1403587c600d2078c2671e9500d601a80131b4605bcc3d85f3034a20ec24d873f0e261c4415a8e7106463be407898c30ff62232191c5f30026069432181a1040201ec0248a2502ae051c04381f9071a3d4a078c00d002600d424d82b50092368c0b7987b0be6069432181a10e7e1c54388870f040201ec005826f1df205a427484f3226a0b1c20f906501e24e0a152d2b924460cec8a340f1802601ec18180f1010e0a94a85860503f201bc049838d1fc50b1e67b8af70f160cbc19882c682df004c01a849b0e7e1c4c38882b5040206943ea832307c60d2c1d2873114c90316062816f06a90e9601a83230026126c39f87130e2206943238a25037223cc2e4882c8697191c09fc48f027d0c8e2df885a806b004c089807b006a07e4185c049151d00d618580490266004c6d1811323060c8c38a93fb081200d4216432387c600341859183009204cc0098da32c1e044c03d800b0646251c354834b14ca06f410e803583da00d41c080e28697012409980131b46582c0f6842c864701242048132861700340248133002639c400586b50e7e5014387840910c50c06009821100f5045e23f811685df3c1c7a382791edd0b1e8938267208d0b1601c93e5042d0ad60068e710e7e1a243878c30818b031472c4275815625da126c2c51ac904161268bf3020a16345fa424d84d209d43dc41a582e606941f181e9802611220d2c01300f600940b98013049a137c0b981a5058e0f8c17781e9002601ec22482b483d30124009842d03d22ec43988985032a5db43ea851928d60814b7642ef87c60b1c0d2801302e6137c024841d03d22614202813317f22554bb68146858f05cc009981284df1a143958b7683d307a4137930d067e4cba137c1e906960cc499041eb97e2)) (q (ReplayFast.packedGroup 6 0x148426c82bf0342153c3a1979701fe3a1408e8ed11d4e10ec5d180b503a103fe07f88691d52369474394951da503fe75280ff0d063b3a0d0c1a11dce3ba407f8ebd07ba33441b341a185b2164cade411d98a201c474240df861a311c18580bf01be3b6c09993ab3066395412c8cb9023a2edc6c083931a6904761868c47061602fc06f81332756004c76e807b1caa0f6400082591972057c76d811307221f340d284051006218431585ed28fa050c38f84231a6a0e3c47c88b9030a019c03a94251d01037e18580bf07360c346238edd002601ec57c813d07b600040d281d31d92190c2f9811d03423b7c12c83e3197239541f78b0b0622100406f41d3802601ec76e813d07b600041868c4727d225149d2830d188e0c2c05f825907c632e472a815f0346536c0e98edf30661bd4172430d861602fc186942d026618041af430d86161db405f430b827a0bcc76e801300f60f6c00042f39dba0f8c72a813d0616311c70782f286170f8c72a813d1dba2be43f38ec903ba0bca17fc40902ed0be6b9d82e085e74f5c65c42e59b022eda161c3d507b6397a14dc33f254d0a56795829504ca098c7aa42959eee09ac7a44037962a2f7c0398c12806700dc0194287802601ec1088f011dfe6402140c0131aa1093e009807b2c56591c2248a60846b0aac9db834a845f07e4012918e81335ae404c422b8026101c5aa4091b04a024210ec22f23e2461413d91c0835b57a4b24400d801a06b2042c00d0109036600680d880d70034035404d801a0132104c00d2c3d077e006841a83630034260419f801a21420cbc00d13dd0646006880082ef00344a34173801a109a0b3c00d0f75054e00686d2829f00342d14135801a241a096c00d0e3104a6006894c824f0034c8e4121801a19c208fc00d082d0476006954082370034c2b4119801a1bc2088c00d02ed03a6006971081a30034b6940cf801a4ee2064c00d270502ce0069386815f00343484021801a008202dc30f00b501f60e2978b095900b603e93892b5e00b47568eaf10ea01b2016d5af00fa01b49c4886b005901f603e806d0092004c03d8727015e02cc49480c90db6112c23094852b860b62064c04900da01f4009807b0e4e02bc059892927120324ae18ec5030611843bf844a81930124009807b0e4e02cc49d93891fe621acae18ec2816724c43748118815f01b49c48ce1015e3b5c670938910d63b52057c06d19c221bc43a8ed880fb01b4ad9829b290a56cc9c4807981fe3a22036d5b3271252140368e872b723a0a036c07919c20124ad995af2f2e19049c4948500fa3a942918ecf002601ec3a18ee700da1ca40ef941b158501f603e8441015d01f667094852b5e292c03e807900363bac7538cc118a21fac0af8303110d02be009807b19c25214ad7807d00f202ec3e580a902223aa2054c4b5100a10ec39494a080fb203c7684079a90a4e24ae183f480db3b9c7528ecf08761ca499c402d90de3aaa00fc01f1dce1b84742401f8dba046a00dc07d001601b403c801f005a004c03d801b073e350c69887e107b6054c18591f480fb01e4016801b073e33c203cc02d003e01e47b8844e80f3202400f802d31ad01b6006801f2a0a0694172401f803e002c006830f018e541403e401f884a00b400d839f097a006c1cf8399003e00b4ba88daf00da34cc6758c6119f234c4aef8d0480db00346d797510036002c1878469073e0e64212802d02f601b403c8d291a3a350c67f8c671a1a054c482880480db033c03688771a3633c46938153096101b60648546808b5b249e7401f801a17d4187801300f6006c1cf800b07ee5994c8e82e52bce59ac022859716ee0ef4441401b80360c0c006801f001e01b40de800b02aa053c6b5401f801a01b40de800b0e0a055c0a781b1005a004c03d93b90606007c0d28469015e02b426284c301522d8405988830e8a262433b8329043902be006806d0016007c18181a5277206e40de804902aa053c01680d1013603a409480af0f460a643ea84bc816701e46718c5d19d6339467480b319cd0346006806d00160c0c9dc8155029e004c03d80e916c231a200fc00d060601b400593b9037a055c25f801f00fb2f9414a401f80da07040de804902aa055c0d8802d002601ec01a86e309fe4f1422d94c911062b941128a2b003d01b60068a87032a01f4036830f023e07140d2800b284d01b6006819500fa2a1c036804901a20474a4d406d801a065403e94fd150e06c4016801300f6002c6cc942700da07140d28121152a62d43e1830101360a641ca831f074d04860068a87001664740098d990fc20aac090406d801a065403e8a870016509c0d889bd085e06940e1802d002612f41c4806c824300b45068078823b00342fd86651ac60484a44402d860600b2046c5bd0b960672044c08924ee09ac9664089850a09cc915408389fe048c27b405b884600d2016c083005a0694063811d005a0e7c041804902660034044811d073e004c016962b0732020c0d2841d00161954046886310c21c3c2e185c92842067c00680131b46583c0d2804900f60f8c3239921320228a402d89b701c60fac164408d8016185c315947d320e063c0a782f4811304740418049073e0e64016801300f6023409388830266038c08981f90112185c1df883f10560b241898d0a8113004c03d811d073e) (q (ReplayFast.packedGroup 6 0x32c182801d0a22012400a80531bee00740b78df501964f646d687f102c60c146dc883907a63004a71815d1182231c1248901138e21743a482e1041e62ac1c3839480a70054024801d0016014c3b686f502a61014bae8c0116c65ed46e38771027a08646ee4053802a01246dc81a30026002c6d6816307d6588417981a500a62d8c17884090fe604844fb8177286e1d246008ddd176a035429a82511b8e56940338119088e117c0ba40538026012400a8df51b5a58841798725034a36e41f580c700b6004c2048303286e014c035c04b044d016e0d280c700361fdc0098035013e016c35a841d1f5218c45c58a291356061a00ec049002a004c00581171be6044c1f18db9003a2d8cbda8dad07d6102403583051bce1f8497b82ed19d90076bda801b0742026a00ac3e3003a00546de88771b7d0056081801d002a37fc08f8b670216077c0d1810102261024009800b0eda0c140c8876700d636c433986751bd6590c0b182612516601cb568a50820321e4080813c8217005400e81032822383c20593eb074236c4011810b2cce477a08fc01d0036040c242810181365ed41d04015802a006c081801d023e0e8404d8100823f5ed408940158206007400a81df2822383c20593eb0742008c08588770482477a00ac11f10ee005208fc5e5020600740058877180e2da408f94eb090a37640b4948f00d6381a0b4c5330a8a135a08fc15f12d622d49ce8cf28207007423f410190f604f200ec04903ca0e5400e816903ca047c08193d905b20c14009800b0db207544c58347002e029c0eb82ed092a006c042810083af45fc8e1841d059646fc111919683ab004c36c93d9060a08440de81d7083a5a6c36b86f90f46096421c93131c0e07541768545238d075616c8305092a075400d809102be5b0403a88c1048622d40bf8daa83af0b64009842d03ae08ca16cc3eb07de36d2119c233238621b46b042598c1637320f2d621023d075e18a91ae83ab125400d987082070794436801d107218d408f80130206075418294c483ab004c18291cb1e5e3cc442581f5239e08a435c82d904b2012c003826f01fd040e08f801302d2007400583d305d60804124815d02060fa4216839b021a36d2081c11f05d60804124801d02d2068c32483d30762243c4b788c503aa075c2d885b50cb6256c29081030a0a1ebc63b8b6b0eca2d7a100c01303b307645fd41e5823e004c0b4801d03ca588470183ef04020c1c124841d062d0c1e1758013040209241348015180e2fec5308af106ce06f4bb5420187de20f40d183d3051e05744878db3118a536c54a8c0683cb047c00e81692c42004c70183ef03460f4c00a8305180e5b0445f890d051e0924a62411f802605a400e813d03ca080443c87f716d22ac42a48233023e37b4aa4896729c227dc6f1411f801617cc08f4233884610741cd91c307d636ca0f2c1e530dd082e35281e70fa9079637a81a5018e191c09e801d02d2068c1e988791b66538c1f588bf121a0794a1b88350762092410541e5834a004c20e841f006a2b44025822882d3077c525801303be05a410081dd8016101c182802300d2093c066821082d3383ca08800b081605a409e887916d236cc6038cf330c6077470341698ece2e2a00ecdbf10f20074251412d8ece04b20acc15902d1077e0248c85191621e44368877027a3234b108c88830f1c6c07f4171833e13ba079c699090208ca06fc6d9002502fe62880bf17a60eac62989f901e6012406f840b27d6069406685c50baa191c43b8c4f283e077c2f4800d06c2189c09c83e481e703cc05f8bd30756314cae0800081e702fc5e983ab18a60f4c0098c5107b230740f283ce817f05c460e80bf01e62c841d5871f18a505c61d58c53205e07840b840bf860e02fc0098c510756314c1ec83eb030e06940d08d9708124cca0c3c307017e0fac628801307b20e8c0798b210756314cad780c702e200043fb841d17d2061c7d4960b03f20c4c269924a860f03cc59083ab18a61bd41d9817081e703cc06f8307075e02fc1d9cc5100260eac62993ab183a0f64a35862b0c2e313c0248ce11882072c3e581870fc20534b9f8be8875f0c1c62783ab18a603cc06f8c510c825c8460e95df02790c1e079938901bd03ce1d58c53030e314431a80f713f20c1c8178c1d27ae02fcc198153312a1d246148605187603cc4b843ab98a22154436806c85f302b4512426184c20be21d4c26118f507d613081f4821b098408641b584c206d215ac26111c1027e13082b480fb098403e407b84c2027a009c01300f500be130802e8427098410943a784c239c211ec26104790e961308f7e820f0984083439784c215da1c9c26108990e461308da2871f09841d7438984c233f21bac26116c10dbe1308ae486cf09845fc435d84c22b6a1acc26114cd0d56130990086a309844c8434784c25dfa1a2c26108910596130816480ef098403b431f84c2165a18ec26113110c461308374861b0984a9c430b84c2309a172c261317505e6130817885b30984a1742bf84c2267a14ec2612f150a5e13095aa81cb0984072425f84c25d6212cc2612b1902e613080b8815b0984056420d853a01ea0e9c29700f50746130820c834309843a1411d84c21d1207fc26104bd01b606f806d2712036c06f938900da004c03d80491ee21154a3b8ce10686) (ReplayFast.packedGroup 6 0x5e7205dc8170113022429b40a98152435440990b8815320444ce40a39aa620448594073858a3384a588567009252140d489731ee251dc1b880e101460c1400980a903aa0bb403986e12006401c3d1900902d20a240978fb08153148400980bb034605bc0398071163a1a6c5f187cb0151068e00987210f46068c0398b1d0d361f2c0ed41a38026077c1ed823e81470384a428ce106e251dc7b8897303520b141bf94b10ace004c02481a3060a10ac1f481dd02de1e8c0ef83d909a2028a0efd01d1022408a0eec42b07d22aa458e8869094a10240518d1f13ea30ba0d1c30501c2521467083711ee252c400981a31a2a2c7453741a389a2012421583e901c252642e18f7112e652140d4837f2962159c05197990345028e64b8c131c62340c719806f0145068e0708973290a06a4a58856703ba16046888d1f18be344c31b883d0346077a0eec04908560fa40708f71290a06a41bf94b1185a27d465240e1a8ee148467094b11ee250f4a42837112e606a41628567002601244ea82cb01c21c843d181dd17260124009856719c252c4162948512e63dc41b894770a4206a4a1e89d50596038439087a303ba52642e188692f322e520eec9d5287a1b840ee90390f9607820eec9d500ea0fc458c81dd096a118431b936a83c35e5cbf6902881c3004c2b394b119c20b14a4281a912e63dc4a1e94770a422754165837100925e5c07081e105b22c94bf6807520550b6637087cb02de01d429741e18026159ca5882c5290a06a44b98f7119c20dc4a1e94770a42275416580e100922e4c3e58869269e2e541ec81e116f103860708b930e522e1a070c04901c22c645cf807502dd038637085810e522c945d48b3700ea03840af880b29690b2e2c08b13167e2d0c5a08b29087618dc0af82cb0e522d32165c461096a4dac4068188858b33841d6429d8d6a0472147c38f002509feb68932310224c9a128c62b0483064c1aa824c847f08fc18282510482004c001827084fb005c0048dc284ef073c14e81c484e308ec137c26f04fa09dc132917d039e4162137d1a704e209ac82d81cf22fd0986300899684b3118c333800911c509460018000848b05344c04241860a004c001824100260914001821c848b094412280130db21c5421081310026000c0b1425180065c9a122c3050489092601c804103290916001842e81971ac427980ca8487004c120c14d072d08fe18280031ee24e2426a423d8192072211bc1c509a6058a11ac1c90396010407241f5874a51ca0e9c1f503a503ce33a826e803f007c54f402b805603ca0a8c1f302a108ce1c9801284470534009417f8f8a05fa10cc2dd0059084e15f8012841f0c7c0094201863a004a0fbc30b002502ce206980b01660f341c28321015d0626325818883cb0d1c11e41df8a52367a0eec9d5163210ec58b41db816a5b920d4c6410ace012400981a90621075e024898083ab2fb463385931a59060e372818324460a14960418384d609cc92f417f878e36820bac1751e923d7413f8f5482eb05d413b82851ef905d67cf827b1eed05be50b884d048905a60b7817502d23f7a0bac27b04fe3f920b7d0091fd209dc80f4169850a400a0b1c16303ee09f46cd416383ee4704141917e82bb03249e741538b86617209cc895052504a66d081371355047e1df82e4823304641a4832f1f1d04667b183331e9d045e08c8117232604661a4832f23b5045e199918082273e5c19e8f52821f27ac52e410b904a16643f041038612027e04f914b067a454a04fc33b1a95025604f8094820308fc939912281cf123c19140d7a3ce08dc8e840d382aa033c4d98128819b13b49b240cb8f8244ca052c80306f9027e04f9275067e492a04fc35306764c7a04ad15922620cf48ba40918556000a03dc48f1e4a3c6c19d8f3280cf0ee41ae405b85760ae4c574053a43a449419f9210804708d4001401db0fa0de200ad4f7030624ec4258dc48007007400181df009200540098df50016032c0d28a0708161fdca1b8b8b004656fc06696ed09a602940bb81391105007600181df00260f8c52581dc80070f8c00e8049002a004c6fa83d31b7220e40d1805302de032c6fb805b00360c3c600815f27b236b43f8806706fe107466d8213063237740878927116224bc4da8003318222fc46088c7121a24044e3828f3156516c42e4003802a0124676801b1802057c187864f002637d400583d301a6035cbf583751ba618ec39480e70122000c6e385fd00f615c424185d10fea1ec4bdb8c72800712d42f5807508c2121c291818512ba13740018f5881230054024809480cf005402493d91b5a006c600815f061e36e40d180131bea20e41e98ced01220e1c6ee806703b6034cbf583691ba6249c4da80e70f921f5404ac6d70df2371c2f580750a465142033c0150092006c6008dad19da0e1cba787f1061e004c6fa8db910720f4c45f88c1118e243448089c7051e62ac42e8249041e1d2407e82e30df2079c6e3830100ea10f445d405b8092005402980131bea032c6dc8839003a002c1e9830527b236b40b1805b083a019c60094e302ba230412488b500d20804399804d1b8e05fc1ca4067883a4f6402480151b72180403381bd033253f40ca96f10b9e0b12033c41d002a01246d683051bea20e41e9815d012a004c124821080b700540248df500a6)))) (q (q (ReplayFast.packedGroup 6 0x549c4885500c60d94001803d2d1e0e3400981f900160f8c1e980810a3a1be4326830527b203c43f8816101e6008c3d5804b0eba03f418d88e703ea03fc15740fdad720b3c1d282ae81e70c14208824b01e61ccc0cf40f38bfa1be42b188290dde04d43e4820313aa16042f0814506ae23d447c89511172117ca1a8184810300549c4847310aa018c1b280132d1e024c03a80f3000602040fc86d91f8903ce00a938910aa00f40098001047e0f541ed84d1170502a607f82c68103000c239938906ca004cb47809300ea07e41c6804b1fd23bc47778fe308463f7c560826904363f72025c3e30006004c102869d0096134c0f383452e061f544ea8423028a04140f5401580c6004c42a829301b61154a4c85670c8206a4abc80730bb217bc5ce8b35174e2c8c5c88bc513aa18ec394843b02be00542c088570311018e42a8f7105263dc442a8601007a026c1af8f71073e215401e82612d1e018c37c8081043e0c1407e40639ee22154b4780f1007a0e7c00980630fea53a4a7e935d029608fc0fc8381248e0c4c26884a12af5018e7b8968f007a026c1cf82610c02004cc4d882d0de61a740548155047e629c0fc83811ea6085c0319213035e0c1491a40f196e221b45ba40a980261a741cf8601032a542c98b882f0492071411f988f01e60f8c07f8305058d026e1cf860102ae5994c6994fd007e4f94a85402b80920712011c01303420c1401187150056004c0548003034a0f8c14c82b5023a0d1c35a86b306de026c20e80d71b42040400380a7002e01240e093932c32056c12a801b073e04e206bc1f300265ed4086409b804602a41f180130e2a04741b786b5015a0ad414c81a50006035c1918a650232289404d8da08153004c054802b02c502a60118715053a004a011c0130db200ac011830080ff0bbc078826d04c63c2a011c013015206941f184230f4a0ad436c807f0d62080441d820f30f61c4c38885f3106217342aa8a25034e008a03fc0a900261b6415a842307c6000c03f9785055502a600982770056077204ac27f01520a0c1488813102e49e2048d06d20aa0cf482e407f8006108c017c11701ad00ae0158013060a0682015c02b005e01160208013142a075c13e402f805606f4009842b000259dc137402b8056262c1f1869480570244009802b012a1ac402281a503860804107800b01e600bc15a8823104a0a3409a4045802602440e782951ece025401586b1023a011407983a500fe536204ac013034208fc04881110026068415a81c3039e0d3404a84d1064904460158091039e004cad082b50342030c20e811106520c9413e836d022a0b7a088c1cf00260ad40d08289018707249d080a5869a08fa04ac36b0855011615a800b0d62583cc3d8825023a1914afe815c8057004c03480130122073c01580c302f60ad41f18045064a0694525841d038606ec001801b00160dfc139811106362f7c5ee80a5062602547c48f87279e0802088c02f043e601c008812b0f32078a052cbdf17ba0fac5e540458122073c015817b034a1074024801b00160dfc1cd811104e602941b6831b0089029600d81ad306602943cc82db025505ee0f08012808b2fb45f5887717cd00ae009802b039e33540dd81c310760114100402b82f602441bf8013037e000c0d283e30386073c3ba82b5168a081c139825700d2336408080f706a60c941b6911f22223f04015911c84af0f8c001801319b25484080918d042a0c94408839b1a6106fe00981cf19a9024600981a1039e004c15a81bf012209c412b8428837f1ac40488013056a068408e87150e261c441528041036e06fc3ef938b27ba23cc13297c9085e1734151883084cb16f42e480011e5620c4132826b0f4a073c7a442a58d62004c08e871103420ad4048960f0fca629c07986450be657f4a6c93e50b9a4f74be44091834a06ec0de81c3012220ec1008b770d6203cc9e794d9052f17349f24091839e06f404842898202000a139c1bb037a070c1f186a90026047415a800304e60a2419283a110460402144c6a90026047415a800307361f7c0808289002509ce1f187110e26004c1398289891e0112139c003054a2bdc53282631ea61552138c341047d095e11f95c70ff9078613882fc817702ec8f741dd8326004a067c081019d075681b901d04e63fea0e8c04703a1068e8d991ed04d6462a023c04704ad060e172862c825f3f741398fe881c3260400940bb8a7646d4833826b039e4632051c1dd014602ec03980130092038421481d5005a526422a9477025e17042bc81a303050756009804900ba07540c140e183ba028c039842101c2076c076812303bf199433185c32b3903b622a896928ed03860518073002603b415e81a101c103b603981dd002600b4a3b84550af2202438194990b82028c1b884210c821964036804901da370c02081c92b4218a428f82bb0582038414b93a110de14341968d0e83bb004c024812f0499076e43288630b8626ea0eac1a10025028e0398013009207541fe89b10e2a61ac35486b10145075e024970700590756024842b03aa102401641d5a9321704024842b28ee115403980130af201a40d1c13105a60b44c6d40bb80e6004c02480bb0342087205dc0bb025f004c03981a081770dfc03988090026012422a84290e060ae405d40e183ae004a039c04900e6) (ReplayFast.packedGroup 6 0x8408d8023015a0aba01cc0bb0106005404d857300261a741f18003032a4c7426580570df2023c98b8039015102ee1828014811b06c40114085802a002c096401580160054090860101060694010c19d0b9e0234a74819500160f8c32398d301a662a425f811a802b069401a800b002a06f40dd803901824fbc0a0805700410056323800b002a4fbc04281c700ae00fc06440158106191c00a8601001601240c5803b02ae02ec08486b730aa544406740bb88fa59b463740838026000c1cf87d503ce00bc1cf98b50fea50fc4aa935d27dd01de3fb956f00c10196a1b86170fee27b40a78d6c80c30184a1b862b0c2e004c03280fb0446134c0e64065802650dc41f861717161c5c9c487f7034a002c03281650106031c03b842302e6059ca7d80eb02d501dea1b8c9300262e2c38b80768107189c11396ed02f21adc3f2407793462fea032c00b034a324c0099437107e188c3fb8b8b0caa01dca2693e11052108cb0581e701a21ab4032822680ef50dc41f8b8b001606943138617271217f403b842d0faa03443568083155e05aa03bc5f30bfa50dc00581971926004c31186170caa0e6c211960b00ee5bb40a6806480ef134c0de89ab03ca0aba030c013171601dca1b862b0c46185c3fb8c932df2002c03080bb0faa35b4211839b0db2582c07396ed13560aa205dc023286e18ac9c486d912ee02ec085c737032103eea1b8b8b0e2e324c4c083a9057a0ff205dc0bb286e18ac30b8c930c46097c4c040eb93ee15f205dd4370c56324c5c58001034201dc075897709e2262c0d18791017503ae161801881d302b40c140dda742072409d957481b302b409f83a8817b004c1f182f8813f036479440538206027c029822d0179027e04f823904420372073c0b1012103768a0928d067e4a92008c48f01420044033964103a60dac1b684030ca6060206ccf43067a3cd2066c0cd01b24c8419d917881b30d4c19e915c819b49f489c833f24a102f693c9137067e493a021c3b9015a010a04cc645024e17d44dc98d28123000c08081bd012101960de800303a6019414d8ac4810b191cc1084fe80cb02f40e993008023003c008989d01fd017e33e867f291a03fa02cc0e70005015608c81131f0500a600183b5064a299200cc23f027900361fd8428800b1074211802910462074c4d8005001a0e6cac280130d3a000c00581bd07c6015400b80dd03fe1d6c042801880ab0f8c0de80050016108c009869d083a0154074857301fe0abc091821280ab015402c82df030e0b9a006c03b0026022cbb788e700b20b7c17383e3030d001601488230846004c34e8005034a01240e081bd002a003432a8ef3010d005631098a710766142006c1b90382004c06c8280800b06f420e8029103a55bc411842300261a74002831b00ca005444a8099001a017a04cc0291046108c009869d0cae03ac140883b0046047431e811f05aa03343d84065802629c409280dd00460f8c15781870f55017e0098015112a0a0410882d5014e03d4aa78022801b004c00783e30551001620e8029103a55bc1cd88233136108c009869d0216002c07d8005001a0194008805f05ea04aa032c06500265ae404c958f0f6220ec01185d70ad601fc166812a800b004c00296b901321ec4011856b002a2254166821081f700a4411842300261a7410a40d98d620e22014c12f060a1dd43f0859b0b06162c43f8b770026036434e81bd07c65dc4009800304520aa41088201050e029c1aa84c91e2a3cc407d8f291e623cf40fe81f903f60bec0148442826b0fe425e412f96ee084c0de801308461a74114412b912a0052091c305055e04760de82a700260c1410841119e560a2c13182671e05043600587d90fb605c423780ae81e7012407981c481e303c47f28feb06723f82078c0f1201e0d3c80540f1866a0cf481140ed89e2068203ac997015d018632a86b103220e22013c02700c22e540378c2e80d73f147e782851fad018e2cf812f050a09ac7fe4061804e35dc03a8062808704fc1ac4015802a2d3a015c06100d6010c21081db01e21e84015812301d900ae088801309a600aa078c061008610840ef404380260444269802b00260444269806b03de03c402183c50cea045402480130432043208ac01300920e94320823c822301ac078801327120124051811507fa044401c816903ae00ce7b88455006504560788061009210840ed811d0461044603580f1002601241fe82ad03ae0392035c11500d604441e2811d81e2004c024805d130104560358111078a03c402482ad02a210244b6406ba6ee18fc0788013009201ac1fe82b1051e4f1427f8227046651ac12c406b8c7e03c40308013009210840ed8661057a170c159806b10c1044607880130092044402e8244822319d431f80f100260124b90810d875208ea078c0230ace004c31f80490cc2198c2e184f101e21ad4204886508560af40c94105806603f60b7801f03a903ce50a81a7064d03c64d081b51082217a030c40900c102fe15e840910c901ce02481d0806f01cc01b40818e361c3c1564073967a35d4c46406380c6020458f406380c600545938b252c4201ca040d38900c501ce43c80be80c72c8c592887510ee02fc0398b1e80972154437807300d9005600a938910aa00f4009804b060a1344215823703c2093cb3b821c8097)) (q (ReplayFast.packedGroup 6 0x107c00a800f0022005c00280030eae425408b8331065e0d6c0f88305000d00560078014802f00140018a5f037a043a008c3e3001e004400ac00500060124182822f010d004620f960b28d61f140f64007834a012403b887f01c6089ca35400580260014003800f88460c1401a400787c6003c003800503d2108c15d82bd015a000c1828303034a191c00898a7002a03fc5bb8573004217cc0ac8067002e006e0de834a802f002c02484fd09fe167422281c7053e032200ac0ad014202ac12e951109fa071c013859d29920bdc2e793811355004633a86b71152544407f400f800a107c15d82bd015a002c02e80bf10c6082460485c3060a0c0c30b82e5034a544427e844701dd001e002842303d20164003806700be0dbc18282b70042003c37e8f451a89003e0028305034a191c0bf8042800f001421181e900b2000c0248a6500aa0c1409980bd002a04a41724005802200141f1898a800b0044011863d00920f8c3238347002e029c01481c7005a001c00289ab04aa006c09c4005800e00b400883e3005218f40118647038e00141a380a7001e0124af393ff02665fac14994af1129001e00883e3005218f40118647038e00141158347000e45a4053800f015a1c540058003002a0e6cac789ab00ce160cb8185f30c6213a44d0819f2f7a027c307402d80220f8c014863d0046191c0e38005083a0d1c005802d002a01944d5402d80220f8c1a380290c7a008c32381c7000a1074005817706de1acc016841d07325d744d582cf02a65862016c01107c600a420e80d700920b2400581770d5219cc31e80230c8e071c1a3800722d2005c007800301c60c4c0168255043e0c6c547402d8022008c323871507c602b4014841d01ae0d4400581770d661aa41b786770c7a071c0028143068e001c8b480a7012e1324001858b2c32170caa2886507860b3c07b802d03f600bc96b90a3016e1692017c279216e422481f83f320a100b68789255242248cc1f9924e80530044011800b006a1cdc17f802900220f8c1a3800722d21c54001817f2ee200ba014c011004600d439b83e3068e001c8b48017015a191c31e8715001623cca20802d1076009c9db85cf0b9a2b9c0198037009a00a408487a329e500de00180490fc202741c181ad02ae0662019c40106ed00b600883e3068e001c8b480230c8e1c54001805906b2015448480668053002c09b85f300e900461f1802d0022000c050811f005210741db8131015a31b433a8067061a06f40e181bb044a0e2cbb08af704f60dea014c0110142047ca1b801500920f8c0de81bb015a268cb20842d0cea1a14636830d00ce00a441185730aaa1eac0d28087018e3be40498ef28053268c33a830d037a000c08180cd04f634bc69e81d280230f8c01980b1134619d45bb830d0022019c0484011806606f41f189a30d0a2ddc33a830d005210b40dd964101620244008836d28fa0b9c15081a480531074200802880670f8c016c5b90451009e07f9771015a25fa00fd3890056007c00c865905d221d40258e02803f3dc40138013003e0f54670804908ae00cc1d087e129321714015802d06e2012422b84550c8233840228013007e015c01b81ab07fe02cc06e85ba806f00dc035403f8c820124328803e806752642e285c328ee19040138013003e0f541ed80490ca210bcbef833700660254b088e62804f004c0228072803f01140098049003e009c05c81c4804f33843f0801f19c200ac0168049004e008c31f856726ee154c331854f008e0d344d594792fc257ec07a80f901b5011e0248013004e008c2b383910c7e154c67080dc804f0124009824d003f0114009830d00ae011c19b80270ace007a019c013008a0c3402487fd068201042874027805600b40098049014600cc1b88062803f0124009802b005a4ddc2a980930e0603f40448105004e21a400f404780ae004c022830d008e3384015800b0092196405082bd0fc2013c1d481f7094a0adc214806d00f618fc9bb85530cc21c0c1d08cdd07fe02ba027cce100261f84022830d00921a1402787fd0852571c1a0404f8e3a1a14670801300ae02843f08045061a011c01586510cb21084027806d04b60adc03d863f0aa6198406c8153074101ee009802b005a01240518107006632f480f404f805600b400980490ace370c02086410185011e0228013009210ac333804700ae0ab405081f70cfa020402787ab0f5e15b4380404f8092020401580130cb201b4bc886e7009d015e01184f10c7e198a023c04500260124217866708560ff40118553139d0116009804509a601140058057005600b40248047022a071202bc049008a004c0a6807c808b015c03f8ce10c8219dc0248bd901ba198c9c487e10d7a01ec2b38d670f520114052407f99c21904a65866300925e5c22984eb01e501eea65870280af012433b86730026002c328808d004618fc331866101da16f401fc1cb2c22094201cc07b000500863fd82b705720dcc5a58b7a803b082c1064015802a0084c49816d073a50c43fd80830c02002c1e580992cca127401f819b2e3e0072010c083002a0f8cc614015873e006c04280150106180400983e301361a742b998a9017610b401c8155037a07040dc80210316015c0fb80ad262e0a5c1c5405781061a743008111055e01fc358847d021100861f180130016) (q (ReplayFast.packedGroup 5 0xcc002c00719c251dca4c84551ee20dc42de800d0c824e2401586510042004c2b38023005200140d594a9004d00369c480210026003400880ed005d004632086510042004c19380250c5600b2003c0210026004400380110046191c0108013006a0e44001800103565684012801b09ce18744218847057e04cc01e839f0736005c01b800930ea00c201bc08700de051a003c057000d00d600880230ace00ce268800080230084008400d80560032001c01f00060002006c0db001a01c41a1400d8cb201b403c887500963a32001c003001900c600180f0805f000c035402d80060902014c003046900960019610803b000c6b9401b80060f4200cc0030855003e00196e70001002611f81b28003000c00980090002003c6dc83d91be9003e1ed83d51cb100260048013001e21e400c400f87b6002a004c009047e1214c37840900c1002600180010006004c00782770006008c00983d5003a2e0c004801b03c1007600180230026031c00d81928013000c1ea801b003a064c29985490a8a139c7258e3900120b0a00dc003131609d41a3400f80260f5401080030026003c126898100ba006a010c003048500760018277032613c40d1401b860a031200ad5ad016a24e2008c00301c100263cd8496800f000c0c9400580060934001800701420c147ad8175000a03943238009036e134407440098006001c00280e5060a191c0ba8f5b0142029400483a901d21a149d04009800e001407286472b4100160018305000e010405282710006028400480050855003e001821c8017000c000400780062602002c36b07820cac34280fe8007000c06f8013000e00140ec4007860a108c0038035083e01dc001820d03ce2ec40028049004a48145788051048e2a3a003c4230006007402483050265000e0038003002a00c40028bfb000600540638022800f108c00340038022001c1cd83e30846004c00d80050006002c01c82112d9204040dd83250f8a01a427a8bfa8017003c41d802307c6001c21180130022006c005800504225b240dd84f309ea15a4c54400f800e108c0078012803706f400a40178076063c049808b02fa052408693fe802b001c211800506010046024800b0526001c2118013026a000a005c013000e108c0028bfb0022001c20e80230016042c1c8960f074e00541f18423000601245478b51002e3ea406383f905ad005e003841d0846004432a80030b92200cb0583a100a60634a804015837a001c00282528023001c20e8076800f004c00280070422000c0de82ab0022001c002802317f500460de81c300060044065834a8023001c007c00517f5001e00180110036) (ReplayFast.packedGroup 2 0x60c0c0004003803e003a000c007000600840098005000206ac005800d07f6006415d82eb057a0adc02d9735026600f4043839f073600dc004814707b607e48c890db230e21646648eeb1dca38bc06a801506c6618c7638eaf02fe18bc25d801c801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35087 : (runProg 6 (evenMask 217) (s35087,get4 s35087 0) p35087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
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
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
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
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 33] [40] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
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
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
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
  have Z6317 := (m.poolC false [17, 30] [40] 0 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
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
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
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
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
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
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h64 h78 h80 h84 h87 h90 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u107 Z3042 107),Z6819,(R u1 Z3 1)⟩,⟨Z907,(R Z4116 u126 126),(R (R Z7384 u16 16) u80 80),Z907⟩,⟨(R u96 (R u87 Z1603 87) 96),(R Z4986 u90 90),(R u96 (R u87 Z1603 87) 96),(R u96 (R u87 Z1603 87) 96)⟩,⟨(R u107 Z2278 107),(R Z5651 u90 90),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z176,Z3320,Z6942,Z176⟩,⟨Z1111,(R Z4458 u90 90),Z7502,Z1111⟩,⟨Z1853,(R Z5239 u90 90),Z1853,Z1853⟩,⟨(R u113 Z2513 113),Z5807,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z360,Z3575,Z7138,Z360⟩,⟨(R u87 Z1231 87),(R Z4702 u126 126),Z7680,(R u87 Z1231 87)⟩,⟨Z1995,(R Z5362 u84 84),Z1995,Z1995⟩,⟨(R Z2678 u84 84),(R (R Z6040 u16 16) u80 80),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z587 u16 16),Z3799,(R (R Z7296 u16 16) u80 80),(R Z587 u16 16)⟩,⟨Z1415,Z4856,Z1415,Z1415⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5489,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,Z6494,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3092,Z6853,(R u65 Z34 65)⟩,⟨Z990,(R Z4256 u84 84),Z7412,Z990⟩,⟨(R u96 Z1656 96),(R Z5010 u126 126),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u109 Z2322 109),(R Z5700 u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3392,Z6969,(R u65 Z226 65)⟩,⟨Z1134,Z4504,Z7536,Z1134⟩,⟨Z1881,Z5281,Z1881,Z1881⟩,⟨(R u49 Z2529 49),Z5828,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z392,Z3637,(R (R Z7184 u16 16) u80 80),Z392⟩,⟨Z1293,Z4747,Z7728,Z1293⟩,⟨Z2049,(R Z5391 u84 84),Z2049,Z2049⟩,⟨Z2734,Z6220,Z2734,Z2734⟩⟩,⟨⟨Z618,Z3847,(R (R Z7316 u16 16) u80 80),Z618⟩,⟨(R (R Z1463 u84 84) u90 90),Z4882,(R (R Z1463 u84 84) u90 90),(R (R Z1463 u84 84) u90 90)⟩,⟨Z2203,Z5505,Z2203,Z2203⟩,⟨Z2876,Z6587,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 Z3145 109),Z6892,(R u65 Z66 65)⟩,⟨Z1006,(R (R Z4308 u84 84) u126 126),Z7430,Z1006⟩,⟨Z1755,Z5043,Z1755,Z1755⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5729,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u78 Z282 78),Z3463,Z7003,(R u78 Z282 78)⟩,⟨(R u87 Z1180 87),(R Z4548 u126 126),Z7593,(R u87 Z1180 87)⟩,⟨(R u109 Z1930 109),(R Z5308 u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2576 49),Z5849,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z455,Z3688,Z7210,Z455⟩,⟨Z1318,(R Z4791 u84 84),Z7783,Z1318⟩,⟨Z2065,(R Z5414 u84 84),Z2065,Z2065⟩,⟨Z2783,(R (R Z6280 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z716 78),Z3881,(R (R Z7334 u16 16) u80 80),(R u78 Z716 78)⟩,⟨Z1503,(R Z4899 u126 126),Z1503,Z1503⟩,⟨(R u107 Z2228 107),(R Z5607 u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2928 113),(R (R Z6748 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3260 u128 128),(R (R Z6924 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1095,(R Z4362 u126 126),Z7451,Z1095⟩,⟨(R u43 Z1789 43),(R Z5202 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2484 u80 80) u128 128),Z5749,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z331,Z3517,(R (R Z7058 u16 16) u80 80),Z331⟩,⟨(R u87 Z1196 87),Z4648,Z7647,(R u87 Z1196 87)⟩,⟨Z1972,(R Z5326 u84 84),Z1972,Z1972⟩,⟨Z2648,(R Z5866 u126 126),Z2648,Z2648⟩⟩,⟨⟨(R u43 Z522 43),Z3739,Z7248,(R u43 Z522 43)⟩,⟨Z1366,(R Z4832 u90 90),Z1366,Z1366⟩,⟨Z2086,Z5457,Z2086,Z2086⟩,⟨Z2819,Z6342,Z2819,Z2819⟩⟩,⟨⟨(R Z774 u80 80),Z4038,(R (R Z7355 u16 16) u80 80),(R Z774 u80 80)⟩,⟨(R u96 Z1547 96),(R Z4944 u84 84),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u43 Z2246 43),(R Z5635 u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z2995 u90 90) u126 126),Z6782,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3052,Z6825,(R u65 Z21 65)⟩,⟨(R Z932 u84 84),Z4208,(R (R Z7390 u16 16) u80 80),(R Z932 u84 84)⟩,⟨(R u96 (R u87 Z1607 87) 96),(R Z4990 u90 90),(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,⟨(R u45 Z2306 45),(R Z5661 u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z185,Z3324,Z6948,Z185⟩,⟨Z1115,(R Z4466 u90 90),Z7508,Z1115⟩,⟨Z1862,(R Z5244 u90 90),Z1862,Z1862⟩,⟨(R u113 Z2517 113),(R Z5814 u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z369,Z3585,Z7142,Z369⟩,⟨(R u96 Z1241 96),(R Z4716 u126 126),Z7689,(R u96 Z1241 96)⟩,⟨Z2012,(R Z5369 u84 84),Z2012,Z2012⟩,⟨(R u49 Z2682 49),Z6054,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z591 u16 16),Z3813,(R (R Z7300 u16 16) u80 80),(R Z591 u16 16)⟩,⟨Z1422,Z4869,Z1422,Z1422⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5493,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2852,Z6504,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3099 u128 128),Z6864,(R u1 Z38 1)⟩,⟨Z994,(R Z4272 u84 84),Z7417,Z994⟩,⟨(R (R u96 (R Z1674 u80 80) 96) u128 128),Z5025,(R (R u96 (R Z1674 u80 80) 96) u128 128),(R (R u96 (R Z1674 u80 80) 96) u128 128)⟩,⟨(R u109 Z2326 109),Z5704,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3415,Z6974,(R u65 Z233 65)⟩,⟨Z1140,Z4512,Z7568,Z1140⟩,⟨Z1885,Z5286,Z1885,Z1885⟩,⟨(R u113 Z2549 113),Z5834,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3653,Z7190,(R Z403 u80 80)⟩,⟨(R Z1305 u90 90),(R Z4768 u84 84),Z7745,(R Z1305 u90 90)⟩,⟨Z2053,(R (R Z5395 u84 84) u126 126),Z2053,Z2053⟩,⟨Z2754,(R (R Z6236 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3858,(R (R Z7321 u16 16) u80 80),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1471,(R Z4887 u126 126),Z1471,Z1471⟩,⟨(R u43 Z2210 43),(R Z5587 u90 90),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2885,Z6696,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3153 u126 126),Z6904,(R u65 Z70 65)⟩,⟨Z1042,Z4324,Z7435,Z1042⟩,⟨Z1770,Z5048,Z1770,Z1770⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5734,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z289,Z3488,Z7007,Z289⟩,⟨(R u87 Z1184 87),Z4604,Z7608,(R u87 Z1184 87)⟩,⟨Z1943,(R Z5312 u126 126),Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z5853,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z483,Z3710,Z7223,Z483⟩,⟨Z1322,(R Z4795 u84 84),Z7788,Z1322⟩,⟨Z2069,(R Z5435 u90 90),Z2069,Z2069⟩,⟨Z2787,Z6302,Z2787,Z2787⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z3984,(R (R Z7338 u16 16) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1513,(R Z4903 u126 126),Z1513,Z1513⟩,⟨(R u107 Z2233 107),(R Z5621 u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2946,(R (R Z6766 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z148,(R u64 Z3265 64),(R (R Z6928 u16 16) u80 80),Z148⟩,⟨Z1099,(R Z4424 u90 90),Z7456,Z1099⟩,⟨(R u107 Z1819 107),(R Z5207 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2491 49),Z5789,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3545,(R (R Z7063 u16 16) u80 80),(R u87 Z336 87)⟩,⟨(R u87 Z1200 87),Z4664,Z7653,(R u87 Z1200 87)⟩,⟨Z1981,(R (R Z5345 u84 84) u90 90),Z1981,Z1981⟩,⟨Z2653,Z5870,Z2653,Z2653⟩⟩,⟨⟨(R u107 Z545 107),Z3759,Z7255,(R u107 Z545 107)⟩,⟨Z1385,(R (R Z4836 u90 90) u126 126),Z1385,Z1385⟩,⟨Z2090,(R Z5462 u126 126),Z2090,Z2090⟩,⟨(R u87 Z2823 87),Z6366,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4048,(R (R Z7362 u16 16) u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1572,(R Z4948 u84 84),Z1572,Z1572⟩,⟨(R u43 Z2250 43),(R Z5639 u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2999,Z6789,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3063 64),Z6839,(R u65 Z25 65)⟩,⟨Z956,Z4232,Z7400,Z956⟩,⟨Z1611,Z5001,Z1611,Z1611⟩,⟨(R u45 Z2312 45),Z5684,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3339,Z6955,(R Z191 u84 84)⟩,⟨Z1126,Z4480,Z7522,Z1126⟩,⟨Z1869,Z5253,Z1869,Z1869⟩,⟨(R u113 Z2521 113),Z5818,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3598,(R (R Z7174 u16 16) u80 80),(R Z378 u16 16)⟩,⟨Z1254,(R Z4732 u126 126),Z7697,Z1254⟩,⟨Z2020,(R Z5382 u84 84),Z2020,Z2020⟩,⟨(R u113 Z2712 113),Z6068,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z606,Z3820,(R (R Z7304 u16 16) u80 80),Z606⟩,⟨Z1429,Z4873,Z1429,Z1429⟩,⟨Z2177,(R Z5497 u126 126),Z2177,Z2177⟩,⟨(R u64 Z2857 64),Z6552,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3103 u128 128),Z6870,(R u1 Z42 1)⟩,⟨Z998,(R Z4292 u84 84),Z7421,Z998⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5030,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2330 45),Z5717,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z247,Z3432,Z6980,Z247⟩,⟨Z1145,Z4532,Z7572,Z1145⟩,⟨Z1889,(R Z5296 u126 126),Z1889,Z1889⟩,⟨(R u113 Z2553 113),Z5839,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3672,Z7194,(R u1 Z408 1)⟩,⟨Z1310,Z4778,Z7771,Z1310⟩,⟨Z2057,(R Z5405 u84 84),Z2057,Z2057⟩,⟨Z2759,(R (R Z6248 u16 16) u80 80),Z2759,Z2759⟩⟩,⟨⟨(R u109 Z660 109),Z3866,(R (R Z7325 u16 16) u80 80),(R u109 Z660 109)⟩,⟨Z1490,Z4891,Z1490,Z1490⟩,⟨(R u43 Z2214 43),(R Z5595 u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2891 u128 128),Z6719,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3176,Z6912,(R u1 Z91 1)⟩,⟨(R Z1065 u23 23),Z4340,Z7440,(R Z1065 u23 23)⟩,⟨Z1775,(R Z5052 u126 126),Z1775,Z1775⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5740,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z296,Z3495,Z7020,Z296⟩,⟨(R u87 Z1188 87),Z4620,Z7628,(R u87 Z1188 87)⟩,⟨Z1960,(R Z5318 u84 84),Z1960,Z1960⟩,⟨(R u113 Z2616 113),(R Z5858 u126 126),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z489,Z3716,Z7234,Z489⟩,⟨Z1326,Z4805,Z7819,Z1326⟩,⟨Z2078,(R (R Z5441 u90 90) u126 126),Z2078,Z2078⟩,⟨(R Z2809 u23 23),Z6310,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z724,Z4008,(R (R Z7343 u16 16) u80 80),Z724⟩,⟨Z1517,Z4928,Z1517,Z1517⟩,⟨(R u107 Z2238 107),(R Z5626 u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2965,(R (R Z6772 u16 16) u80 80),Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z159,(R u64 Z3270 64),Z6933,Z159⟩,⟨Z1103,(R Z4440 u90 90),Z7464,Z1103⟩,⟨Z1833,Z5214,Z1833,Z1833⟩,⟨(R u49 Z2505 49),Z5796,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3553,Z7071,(R u87 Z345 87)⟩,⟨Z1217,Z4680,Z7657,Z1217⟩,⟨Z1985,(R (R Z5349 u84 84) u90 90),Z1985,Z1985⟩,⟨Z2662,Z5972,Z2662,Z2662⟩⟩,⟨⟨(R u107 Z554 107),Z3763,Z7261,(R u107 Z554 107)⟩,⟨Z1395,Z4844,Z1395,Z1395⟩,⟨Z2094,Z5478,Z2094,Z2094⟩,⟨(R u87 Z2833 87),Z6416,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4088,(R (R Z7366 u16 16) u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1591,Z4959,Z1591,Z1591⟩,⟨(R u107 Z2270 107),(R Z5643 u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3018 43),Z6797,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3076,Z6849,(R u65 Z29 65)⟩,⟨(R Z962 u23 23),(R Z4246 u126 126),Z7406,(R Z962 u23 23)⟩,⟨(R u87 Z1616 87),Z5006,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2317 109),Z5694,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3375,Z6962,(R u1 Z200 1)⟩,⟨Z1130,Z4494,Z7532,Z1130⟩,⟨Z1876,Z5260,Z1876,Z1876⟩,⟨(R u49 Z2525 49),Z5824,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z383,Z3620,(R (R Z7178 u16 16) u80 80),Z383⟩,⟨Z1266,Z4743,Z7707,Z1266⟩,⟨Z2044,(R Z5386 u84 84),Z2044,Z2044⟩,⟨(R u113 Z2719 113),Z6136,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z614 u80 80),Z3825,(R (R Z7309 u16 16) u80 80),(R Z614 u80 80)⟩,⟨(R u96 Z1445 96),Z4878,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2197,(R Z5501 u126 126),Z2197,Z2197⟩,⟨Z2869,Z6582,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u45 Z3115 45),Z6876,(R u65 Z62 65)⟩,⟨Z1002,(R Z4300 u84 84),Z7426,Z1002⟩,⟨Z1731,Z5035,Z1731,Z1731⟩,⟨(R u45 Z2335 45),(R Z5723 u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z272 u14 14),Z3437,Z6996,(R Z272 u14 14)⟩,⟨(R u87 Z1176 87),Z4540,Z7578,(R u87 Z1176 87)⟩,⟨(R u45 Z1905 45),Z5303,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2557 113),Z5843,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3680,Z7198,(R u65 Z437 65)⟩,⟨Z1314,(R Z4784 u84 84),Z7778,Z1314⟩,⟨Z2061,(R (R Z5410 u84 84) u126 126),Z2061,Z2061⟩,⟨Z2773,(R (R Z6260 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u78 Z703 78),Z3875,(R (R Z7329 u16 16) u80 80),(R u78 Z703 78)⟩,⟨Z1497,Z4895,Z1497,Z1497⟩,⟨(R u43 Z2223 43),(R Z5603 u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),(R (R Z6732 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 Z3220 64),(R (R Z6919 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u87 Z1082 87),Z4352,Z7445,(R u87 Z1082 87)⟩,⟨Z1780,(R Z5056 u126 126),Z1780,Z1780⟩,⟨Z2435,(R Z5745 u126 126),Z2435,Z2435⟩⟩,⟨⟨(R Z323 u23 23),Z3501,Z7044,(R Z323 u23 23)⟩,⟨(R u87 Z1192 87),Z4632,Z7639,(R u87 Z1192 87)⟩,⟨Z1965,(R Z5322 u84 84),Z1965,Z1965⟩,⟨Z2636,(R Z5862 u126 126),Z2636,Z2636⟩⟩,⟨⟨(R u78 Z503 78),Z3724,Z7240,(R u78 Z503 78)⟩,⟨Z1360,(R Z4811 u126 126),Z7844,Z1360⟩,⟨Z2082,Z5451,Z2082,Z2082⟩,⟨Z2815,Z6317,Z2815,Z2815⟩⟩,⟨⟨(R Z749 u16 16),Z4032,(R (R Z7349 u16 16) u80 80),(R Z749 u16 16)⟩,⟨Z1528,(R Z4937 u84 84),Z1528,Z1528⟩,⟨Z2242,(R (R Z5630 u90 90) u126 126),Z2242,Z2242⟩,⟨Z2975,(R (R Z6777 u16 16) u80 80),Z2975,Z2975⟩⟩⟩,⟨⟨⟨Z164,(R u64 Z3278 64),Z6937,Z164⟩,⟨Z1107,(R Z4450 u90 90),Z7481,Z1107⟩,⟨Z1847,Z5219,Z1847,Z1847⟩,⟨(R u113 Z2509 113),Z5801,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z354,Z3569,Z7098,Z354⟩,⟨(R (R Z1225 u23 23) u32 32),Z4694,Z7669,(R (R Z1225 u23 23) u32 32)⟩,⟨Z1991,(R Z5357 u84 84),Z1991,Z1991⟩,⟨Z2671,Z6005,Z2671,Z2671⟩⟩,⟨⟨Z559,Z3773,Z7288,Z559⟩,⟨Z1410,Z4850,Z1410,Z1410⟩,⟨Z2098,Z5484,Z2098,Z2098⟩,⟨(R u64 Z2842 64),Z6460,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z894,Z4106,(R (R Z7377 u16 16) u80 80),Z894⟩,⟨(R u96 Z1599 96),(R Z4964 u126 126),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u107 Z2274 107),(R Z5647 u90 90),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3033 107),Z6812,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u107 Z3044 107),Z6820,(R u1 Z18 1)⟩,⟨Z908,Z4120,(R (R Z7385 u16 16) u80 80),Z908⟩,⟨(R u96 Z1604 96),(R Z4987 u90 90),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u45 Z2297 45),(R (R Z5652 u90 90) u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z178,Z3321,Z6943,Z178⟩,⟨Z1112,(R Z4460 u90 90),Z7503,Z1112⟩,⟨Z1856,(R Z5241 u90 90),Z1856,Z1856⟩,⟨(R u113 Z2514 113),Z5811,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z363,Z3578,Z7139,Z363⟩,⟨(R u96 (R u87 Z1235 87) 96),(R Z4704 u126 126),Z7682,(R u96 (R u87 Z1235 87) 96)⟩,⟨Z1996,(R Z5364 u84 84),Z1996,Z1996⟩,⟨(R Z2679 u84 84),Z6042,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z588 u16 16),Z3800,(R (R Z7297 u16 16) u80 80),(R Z588 u16 16)⟩,⟨Z1416,(R Z4857 u126 126),Z1416,Z1416⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5490,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z2848 64),Z6496,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨Z35,Z3093,Z6854,Z35⟩,⟨Z991,(R (R Z4264 u84 84) u90 90),Z7413,Z991⟩,⟨(R u96 Z1662 96),Z5011,(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨(R u109 Z2323 109),Z5701,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3395,Z6971,(R u65 Z227 65)⟩,⟨Z1137,(R Z4506 u126 126),Z7557,Z1137⟩,⟨Z1882,Z5282,Z1882,Z1882⟩,⟨(R u49 Z2530 49),(R Z5830 u126 126),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z395,Z3639,(R (R Z7186 u16 16) u80 80),Z395⟩,⟨(R Z1301 u90 90),Z4748,Z7736,(R Z1301 u90 90)⟩,⟨Z2050,(R Z5392 u84 84),Z2050,Z2050⟩,⟨Z2748,(R (R Z6233 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u45 Z634 45),Z3848,(R (R Z7317 u16 16) u80 80),(R u45 Z634 45)⟩,⟨Z1466,Z4884,Z1466,Z1466⟩,⟨Z2204,(R Z5506 u126 126),Z2204,Z2204⟩,⟨Z2878,Z6588,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 Z3147 109),Z6897,(R u65 Z67 65)⟩,⟨Z1007,(R Z4310 u84 84),Z7431,Z1007⟩,⟨Z1756,Z5044,Z1756,Z1756⟩,⟨(R u109 Z2360 109),(R Z5730 u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u78 Z284 78),Z3464,Z7004,(R u78 Z284 78)⟩,⟨(R u87 Z1181 87),Z4552,Z7599,(R u87 Z1181 87)⟩,⟨(R u109 Z1931 109),Z5309,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2579 49),(R Z5850 u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z459,Z3691,Z7215,Z459⟩,⟨Z1319,(R Z4792 u84 84),Z7784,Z1319⟩,⟨Z2066,(R (R Z5415 u84 84) u126 126),Z2066,Z2066⟩,⟨(R Z2784 u126 126),(R (R Z6288 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u78 Z717 78),Z3882,(R (R Z7335 u16 16) u80 80),(R u78 Z717 78)⟩,⟨Z1506,Z4900,Z1506,Z1506⟩,⟨(R u107 Z2229 107),(R Z5617 u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2934 113),Z6758,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3261 u128 128),(R (R Z6925 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1096,(R Z4364 u126 126),Z7453,Z1096⟩,⟨(R u43 Z1804 43),(R Z5203 u84 84),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z5750 u126 126),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u87 Z332 87),Z3519,(R (R Z7059 u16 16) u80 80),(R u87 Z332 87)⟩,⟨(R u87 Z1197 87),Z4652,Z7648,(R u87 Z1197 87)⟩,⟨Z1973,(R (R Z5341 u84 84) u90 90),Z1973,Z1973⟩,⟨Z2649,Z5867,Z2649,Z2649⟩⟩,⟨⟨(R u43 Z531 43),Z3741,Z7249,(R u43 Z531 43)⟩,⟨Z1371,(R Z4833 u90 90),Z1371,Z1371⟩,⟨Z2087,Z5459,Z2087,Z2087⟩,⟨(R u87 Z2820 87),Z6344,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z775 u80 80),Z4040,(R (R Z7357 u16 16) u80 80),(R Z775 u80 80)⟩,⟨(R u96 (R u78 Z1548 78) 96),(R Z4945 u84 84),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u43 Z2247 43),(R (R Z5636 u90 90) u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2996 u90 90),Z6783,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3053 64),Z6830,(R u65 Z22 65)⟩,⟨(R (R Z933 u84 84) u90 90),Z4212,(R (R Z7392 u16 16) u80 80),(R (R Z933 u84 84) u90 90)⟩,⟨(R u96 Z1608 96),Z4998,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u45 Z2308 45),Z5676,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3325,Z6949,(R Z188 u84 84)⟩,⟨Z1122,(R Z4468 u90 90),Z7513,Z1122⟩,⟨Z1863,(R (R Z5245 u90 90) u126 126),Z1863,Z1863⟩,⟨(R u113 Z2518 113),Z5815,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z372,Z3589,Z7143,Z372⟩,⟨(R u96 Z1242 96),Z4720,Z7691,(R u96 Z1242 96)⟩,⟨Z2015,(R Z5370 u84 84),Z2015,Z2015⟩,⟨(R u49 Z2688 49),Z6056,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z593,Z3816,(R (R Z7301 u16 16) u80 80),Z593⟩,⟨Z1423,Z4870,Z1423,Z1423⟩,⟨Z2155,Z5494,Z2155,Z2155⟩,⟨Z2853,Z6520,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3100 u128 128),Z6865,(R u1 Z39 1)⟩,⟨Z995,(R Z4280 u84 84),Z7418,Z995⟩,⟨(R (R u96 (R Z1675 u80 80) 96) u128 128),Z5026,(R (R u96 (R Z1675 u80 80) 96) u128 128),(R (R u96 (R Z1675 u80 80) 96) u128 128)⟩,⟨(R u109 Z2327 109),(R Z5705 u126 126),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3417,Z6975,(R u65 Z237 65)⟩,⟨Z1142,Z4520,Z7569,Z1142⟩,⟨Z1886,Z5289,Z1886,Z1886⟩,⟨(R u113 Z2550 113),(R Z5835 u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3654,Z7191,(R Z404 u80 80)⟩,⟨Z1306,(R Z4771 u90 90),Z7749,Z1306⟩,⟨Z2054,(R Z5396 u84 84),Z2054,Z2054⟩,⟨Z2755,(R (R Z6242 u16 16) u80 80),Z2755,Z2755⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3859,(R (R Z7322 u16 16) u80 80),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1477,Z4888,Z1477,Z1477⟩,⟨(R u43 Z2211 43),(R Z5591 u90 90),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z2888 u128 128),(R (R Z6715 u16 16) u80 80),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 Z3169 64),Z6905,(R u65 Z71 65)⟩,⟨Z1051,Z4328,Z7436,Z1051⟩,⟨Z1771,(R Z5049 u126 126),Z1771,Z1771⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5736 u126 126),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u78 Z290 78),Z3489,Z7012,(R u78 Z290 78)⟩,⟨(R u87 Z1185 87),Z4608,Z7614,(R u87 Z1185 87)⟩,⟨Z1949,(R (R Z5314 u84 84) u90 90),Z1949,Z1949⟩,⟨(R u113 Z2604 113),Z5854,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z484 u14 14),Z3712,Z7227,(R Z484 u14 14)⟩,⟨Z1323,(R Z4796 u84 84),Z7789,Z1323⟩,⟨Z2072,(R Z5438 u90 90),Z2072,Z2072⟩,⟨Z2795,Z6304,Z2795,Z2795⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),(R Z3998 u90 90),(R (R Z7339 u16 16) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨Z1514,(R Z4921 u84 84),Z1514,Z1514⟩,⟨(R u107 Z2234 107),(R Z5622 u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2958,(R (R Z6767 u16 16) u80 80),Z2958,Z2958⟩⟩⟩,⟨⟨⟨Z150,(R u64 Z3266 64),(R (R Z6929 u16 16) u80 80),Z150⟩,⟨Z1100,(R Z4426 u90 90),Z7457,Z1100⟩,⟨(R u107 Z1827 107),(R Z5209 u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2494 49),Z5790,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3546,(R (R Z7064 u16 16) u80 80),(R u87 Z340 87)⟩,⟨Z1201,(R Z4668 u126 126),Z7654,Z1201⟩,⟨Z1982,(R (R Z5346 u84 84) u90 90),Z1982,Z1982⟩,⟨Z2654,(R Z5871 u126 126),Z2654,Z2654⟩⟩,⟨⟨(R u107 Z547 107),Z3760,Z7258,(R u107 Z547 107)⟩,⟨Z1387,(R Z4837 u90 90),Z1387,Z1387⟩,⟨Z2091,Z5463,Z2091,Z2091⟩,⟨(R u87 Z2828 87),Z6368,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4056,(R (R Z7363 u16 16) u80 80),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1584,(R Z4949 u84 84),Z1584,Z1584⟩,⟨(R u43 Z2251 43),(R Z5640 u90 90),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3005 43),Z6791,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3065 64),Z6842,(R u65 Z26 65)⟩,⟨(R Z958 u23 23),Z4236,Z7401,(R Z958 u23 23)⟩,⟨(R u87 Z1612 87),Z5003,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2314 109),Z5686,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3357,Z6959,(R Z192 u84 84)⟩,⟨Z1127,Z4484,Z7525,Z1127⟩,⟨Z1870,Z5254,Z1870,Z1870⟩,⟨Z2522,Z5819,Z2522,Z2522⟩⟩,⟨⟨(R Z379 u16 16),Z3601,(R (R Z7175 u16 16) u80 80),(R Z379 u16 16)⟩,⟨Z1255,(R Z4735 u84 84),Z7700,Z1255⟩,⟨Z2021,(R Z5383 u84 84),Z2021,Z2021⟩,⟨(R u113 Z2713 113),(R (R Z6105 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z611,Z3821,(R (R Z7305 u16 16) u80 80),Z611⟩,⟨Z1433,(R Z4874 u126 126),Z1433,Z1433⟩,⟨Z2178,Z5498,Z2178,Z2178⟩,⟨(R u64 Z2858 64),Z6556,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3104 u128 128),Z6871,(R u1 Z43 1)⟩,⟨Z999,(R Z4294 u84 84),Z7423,Z999⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5032,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2331 45),Z5718,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z257,Z3433,Z6987,Z257⟩,⟨Z1146,Z4534,Z7573,Z1146⟩,⟨Z1890,Z5299,Z1890,Z1890⟩,⟨(R u113 Z2554 113),Z5840,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3674,Z7195,(R u1 Z411 1)⟩,⟨Z1311,Z4780,Z7772,Z1311⟩,⟨Z2058,(R (R Z5406 u84 84) u126 126),Z2058,Z2058⟩,⟨Z2763,(R (R Z6250 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨(R u109 Z663 109),Z3868,(R (R Z7326 u16 16) u80 80),(R u109 Z663 109)⟩,⟨Z1492,(R Z4892 u126 126),Z1492,Z1492⟩,⟨(R u43 Z2216 43),(R (R Z5596 u90 90) u126 126),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2892 u128 128),Z6722,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3183,Z6913,(R u1 Z100 1)⟩,⟨Z1067,Z4344,Z7441,Z1067⟩,⟨Z1776,Z5053,Z1776,Z1776⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5742,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z300,Z3496,Z7027,Z300⟩,⟨(R u87 Z1189 87),Z4624,Z7633,(R u87 Z1189 87)⟩,⟨Z1961,(R Z5319 u84 84),Z1961,Z1961⟩,⟨(R u113 Z2617 113),Z5859,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3718,Z7236,(R u78 Z492 78)⟩,⟨Z1327,Z4808,Z7823,Z1327⟩,⟨Z2079,(R Z5442 u90 90),Z2079,Z2079⟩,⟨(R Z2810 u23 23),Z6312,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z746 u16 16),Z4016,(R (R Z7344 u16 16) u80 80),(R Z746 u16 16)⟩,⟨Z1519,Z4933,Z1519,Z1519⟩,⟨(R u107 Z2239 107),(R Z5627 u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2970,(R (R Z6773 u16 16) u80 80),Z2970,Z2970⟩⟩⟩,⟨⟨⟨Z160,(R u64 Z3272 64),Z6934,Z160⟩,⟨Z1104,(R Z4442 u90 90),Z7465,Z1104⟩,⟨Z1837,Z5216,Z1837,Z1837⟩,⟨(R u113 Z2506 113),Z5798,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3557,Z7073,(R u87 Z346 87)⟩,⟨Z1220,Z4684,Z7658,Z1220⟩,⟨Z1988,(R (R (R Z5350 u84 84) u90 90) u126 126),Z1988,Z1988⟩,⟨Z2665,Z5984,Z2665,Z2665⟩⟩,⟨⟨(R u107 Z556 107),Z3764,Z7263,(R u107 Z556 107)⟩,⟨Z1407,Z4845,Z1407,Z1407⟩,⟨Z2095,(R Z5479 u126 126),Z2095,Z2095⟩,⟨Z2834,Z6452,Z2834,Z2834⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4092,(R (R Z7367 u16 16) u80 80),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1594 u23 23) u32 32),Z4961,(R (R Z1594 u23 23) u32 32),(R (R Z1594 u23 23) u32 32)⟩,⟨(R u107 Z2271 107),(R Z5644 u90 90),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3019 43),Z6800,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3080,Z6850,(R u65 Z30 65)⟩,⟨(R u87 Z980 87),(R Z4248 u126 126),Z7407,(R u87 Z980 87)⟩,⟨(R u87 Z1618 87),Z5007,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2319 109),Z5695,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3378,Z6963,(R u1 Z206 1)⟩,⟨Z1131,Z4496,Z7533,Z1131⟩,⟨Z1877,Z5263,Z1877,Z1877⟩,⟨(R u49 Z2526 49),Z5825,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z385,Z3632,(R (R Z7179 u16 16) u80 80),Z385⟩,⟨Z1275,Z4744,Z7708,Z1275⟩,⟨Z2046,(R Z5387 u84 84),Z2046,Z2046⟩,⟨(R u113 Z2720 113),(R (R Z6170 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z615,Z3830,(R (R Z7311 u16 16) u80 80),Z615⟩,⟨(R u96 Z1446 96),Z4879,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2200,Z5502,Z2200,Z2200⟩,⟨Z2870,Z6584,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u45 Z3117 45),Z6879,(R u65 Z63 65)⟩,⟨Z1003,(R Z4302 u84 84),Z7427,Z1003⟩,⟨Z1742,Z5038,Z1742,Z1742⟩,⟨(R u45 Z2337 45),Z5726,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z273 u14 14),Z3439,Z6997,(R Z273 u14 14)⟩,⟨(R u87 Z1177 87),Z4542,Z7584,(R u87 Z1177 87)⟩,⟨(R u109 Z1918 109),(R Z5305 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2558 113),(R Z5845 u126 126),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3682,Z7200,(R u65 Z440 65)⟩,⟨Z1315,(R (R Z4786 u84 84) u90 90),Z7779,Z1315⟩,⟨Z2062,(R Z5411 u84 84),Z2062,Z2062⟩,⟨Z2776,(R (R Z6261 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R u78 Z705 78),Z3876,(R (R Z7330 u16 16) u80 80),(R u78 Z705 78)⟩,⟨Z1499,(R Z4896 u126 126),Z1499,Z1499⟩,⟨(R u43 Z2225 43),(R Z5604 u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2916,Z6739,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3229,(R (R Z6920 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u87 Z1083 87),Z4354,Z7447,(R u87 Z1083 87)⟩,⟨Z1781,(R Z5193 u84 84),Z1781,Z1781⟩,⟨(R Z2457 u16 16),Z5746,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z328,Z3503,(R (R Z7053 u16 16) u80 80),Z328⟩,⟨(R u87 Z1193 87),Z4636,Z7641,(R u87 Z1193 87)⟩,⟨Z1966,(R Z5323 u84 84),Z1966,Z1966⟩,⟨Z2645,Z5863,Z2645,Z2645⟩⟩,⟨⟨(R Z509 u90 90),Z3733,Z7242,(R Z509 u90 90)⟩,⟨Z1361,Z4812,Z1361,Z1361⟩,⟨Z2083,(R Z5452 u126 126),Z2083,Z2083⟩,⟨Z2816,Z6332,Z2816,Z2816⟩⟩,⟨⟨Z750,Z4033,(R (R Z7351 u16 16) u80 80),Z750⟩,⟨Z1537,(R (R Z4939 u84 84) u90 90),Z1537,Z1537⟩,⟨(R u43 Z2243 43),(R Z5631 u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2986,Z6779,Z2986,Z2986⟩⟩⟩,⟨⟨⟨Z165,(R u64 Z3281 64),Z6938,Z165⟩,⟨Z1108,(R Z4452 u90 90),Z7483,Z1108⟩,⟨Z1849,(R Z5220 u126 126),Z1849,Z1849⟩,⟨(R u113 Z2510 113),Z5803,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z356,Z3570,Z7109,Z356⟩,⟨(R (R Z1226 u23 23) u32 32),Z4696,Z7671,(R (R Z1226 u23 23) u32 32)⟩,⟨Z1992,(R Z5358 u84 84),Z1992,Z1992⟩,⟨Z2675,Z6007,Z2675,Z2675⟩⟩,⟨⟨Z565,Z3793,(R (R Z7293 u16 16) u80 80),Z565⟩,⟨Z1411,Z4853,Z1411,Z1411⟩,⟨Z2099,Z5485,Z2099,Z2099⟩,⟨Z2843,Z6476,Z2843,Z2843⟩⟩,⟨⟨Z900,Z4108,(R (R Z7378 u16 16) u80 80),Z900⟩,⟨(R u96 (R u87 Z1600 87) 96),Z4965,(R u96 (R u87 Z1600 87) 96),(R u96 (R u87 Z1600 87) 96)⟩,⟨(R u107 Z2275 107),(R (R Z5648 u90 90) u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3035 107),Z6813,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u107 Z3045 107),Z6823,(R u65 Z19 65)⟩,⟨(R (R Z930 u84 84) u90 90),Z4196,(R (R Z7388 u16 16) u80 80),(R (R Z930 u84 84) u90 90)⟩,⟨(R u96 Z1605 96),(R Z4988 u90 90),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u45 Z2299 45),Z5658,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z180,Z3322,Z6944,Z180⟩,⟨Z1113,(R (R Z4462 u90 90) u126 126),Z7506,Z1113⟩,⟨Z1858,(R Z5242 u90 90),Z1858,Z1858⟩,⟨(R u113 Z2515 113),(R Z5812 u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z365,Z3579,Z7140,Z365⟩,⟨(R u96 (R u87 Z1236 87) 96),Z4708,Z7683,(R u96 (R u87 Z1236 87) 96)⟩,⟨Z2000,(R Z5367 u84 84),Z2000,Z2000⟩,⟨(R Z2680 u84 84),Z6044,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z589,Z3810,(R (R Z7298 u16 16) u80 80),Z589⟩,⟨Z1417,Z4858,Z1417,Z1417⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5491,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z2849 64),Z6500,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3094,Z6857,(R u1 Z36 1)⟩,⟨Z992,(R Z4268 u84 84),Z7414,Z992⟩,⟨(R u96 (R Z1672 u80 80) 96),Z5022,(R u96 (R Z1672 u80 80) 96),(R u96 (R Z1672 u80 80) 96)⟩,⟨(R u109 Z2324 109),Z5702,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3399,Z6972,(R u65 Z231 65)⟩,⟨Z1138,(R Z4508 u126 126),Z7559,Z1138⟩,⟨Z1883,(R Z5283 u126 126),Z1883,Z1883⟩,⟨(R u49 Z2531 49),Z5832,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3641,Z7188,(R Z400 u80 80)⟩,⟨(R Z1302 u90 90),(R Z4749 u126 126),Z7737,(R Z1302 u90 90)⟩,⟨Z2051,(R Z5393 u84 84),Z2051,Z2051⟩,⟨Z2749,(R (R Z6234 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3849,(R (R Z7318 u16 16) u80 80),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1467,Z4885,Z1467,Z1467⟩,⟨Z2205,Z5507,Z2205,Z2205⟩,⟨Z2879,Z6594,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u109 Z3150 109),(R (R Z6901 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1008,(R Z4312 u84 84),Z7432,Z1008⟩,⟨Z1768,(R Z5045 u126 126),Z1768,Z1768⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5731,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u78 Z287 78),Z3465,Z7005,(R u78 Z287 78)⟩,⟨(R u87 Z1182 87),Z4592,Z7600,(R u87 Z1182 87)⟩,⟨(R u109 Z1936 109),(R Z5310 u126 126),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2588 49),Z5851,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z475,Z3707,Z7216,Z475⟩,⟨Z1320,(R Z4793 u84 84),Z7785,Z1320⟩,⟨Z2067,(R Z5416 u84 84),Z2067,Z2067⟩,⟨(R Z2785 u126 126),Z6296,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z3883,(R (R Z7336 u16 16) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨Z1507,(R Z4901 u126 126),Z1507,Z1507⟩,⟨(R u107 Z2230 107),(R Z5619 u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3262 u128 128),(R (R Z6926 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1097,Z4366,Z7454,Z1097⟩,⟨(R u107 Z1815 107),(R Z5205 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2486 u80 80) u128 128),Z5751,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z333,Z3521,(R (R Z7060 u16 16) u80 80),Z333⟩,⟨(R u87 Z1198 87),Z4656,Z7650,(R u87 Z1198 87)⟩,⟨Z1976,(R (R Z5343 u84 84) u90 90),Z1976,Z1976⟩,⟨Z2650,(R Z5868 u126 126),Z2650,Z2650⟩⟩,⟨⟨(R u43 Z532 43),Z3756,Z7251,(R u43 Z532 43)⟩,⟨Z1378,(R Z4834 u90 90),Z1378,Z1378⟩,⟨Z2088,Z5460,Z2088,Z2088⟩,⟨Z2821,Z6356,Z2821,Z2821⟩⟩,⟨⟨Z776,(R Z4042 u126 126),(R (R Z7358 u16 16) u80 80),Z776⟩,⟨(R u78 Z1553 78),(R Z4946 u84 84),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2248 43),(R Z5637 u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z6784,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3057 64),Z6833,(R u65 Z23 65)⟩,⟨(R Z934 u90 90),Z4220,(R (R Z7393 u16 16) u80 80),(R Z934 u90 90)⟩,⟨(R u87 Z1609 87),Z4999,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2310 45),Z5681,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z189,Z3326,Z6950,Z189⟩,⟨Z1124,Z4470,Z7517,Z1124⟩,⟨Z1866,(R Z5246 u90 90),Z1866,Z1866⟩,⟨(R u113 Z2519 113),(R Z5816 u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3591,Z7160,(R Z375 u16 16)⟩,⟨Z1243,(R Z4724 u126 126),Z7693,Z1243⟩,⟨Z2017,(R (R Z5371 u84 84) u126 126),Z2017,Z2017⟩,⟨(R u49 Z2694 49),Z6064,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z599,Z3817,(R (R Z7302 u16 16) u80 80),Z599⟩,⟨Z1427,Z4871,Z1427,Z1427⟩,⟨Z2175,Z5495,Z2175,Z2175⟩,⟨(R u64 Z2854 64),Z6526,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3101 u128 128),Z6867,(R u1 Z40 1)⟩,⟨Z996,(R Z4284 u84 84),Z7419,Z996⟩,⟨(R (R u96 (R Z1676 u80 80) 96) u128 128),(R Z5027 u126 126),(R (R u96 (R Z1676 u80 80) 96) u128 128),(R (R u96 (R Z1676 u80 80) 96) u128 128)⟩,⟨(R u109 Z2328 109),Z5706,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3418,Z6977,(R u65 Z239 65)⟩,⟨Z1143,Z4524,Z7570,Z1143⟩,⟨Z1887,(R Z5290 u126 126),Z1887,Z1887⟩,⟨(R u113 Z2551 113),Z5836,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3656,Z7192,(R Z405 u80 80)⟩,⟨Z1308,Z4773,Z7761,Z1308⟩,⟨Z2055,(R (R Z5401 u84 84) u126 126),Z2055,Z2055⟩,⟨Z2756,(R (R Z6244 u16 16) u80 80),Z2756,Z2756⟩⟩,⟨⟨(R u109 Z657 109),Z3861,(R (R Z7323 u16 16) u80 80),(R u109 Z657 109)⟩,⟨Z1480,Z4889,Z1480,Z1480⟩,⟨(R u43 Z2212 43),(R Z5593 u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2889,Z6716,Z2889,Z2889⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3171 64),Z6908,Z88⟩,⟨(R Z1063 u23 23),Z4337,Z7438,(R Z1063 u23 23)⟩,⟨Z1772,Z5050,Z1772,Z1772⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5738,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u78 Z291 78),Z3491,Z7017,(R u78 Z291 78)⟩,⟨(R u87 Z1186 87),Z4612,Z7623,(R u87 Z1186 87)⟩,⟨Z1950,(R Z5315 u84 84),Z1950,Z1950⟩,⟨(R u113 Z2605 113),(R Z5855 u126 126),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z485 u14 14),Z3713,Z7228,(R Z485 u14 14)⟩,⟨Z1324,(R (R Z4797 u84 84) u126 126),Z7791,Z1324⟩,⟨Z2076,(R Z5439 u90 90),Z2076,Z2076⟩,⟨Z2801,Z6306,Z2801,Z2801⟩⟩,⟨⟨(R u78 Z722 78),(R Z4000 u90 90),(R (R Z7340 u16 16) u80 80),(R u78 Z722 78)⟩,⟨Z1515,(R Z4924 u90 90),Z1515,Z1515⟩,⟨(R u107 Z2236 107),(R (R Z5623 u90 90) u126 126),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2959,(R (R Z6769 u16 16) u80 80),Z2959,Z2959⟩⟩⟩,⟨⟨⟨Z156,(R u64 Z3267 64),(R (R Z6930 u16 16) u80 80),Z156⟩,⟨Z1101,(R Z4434 u90 90),Z7458,Z1101⟩,⟨(R u107 Z1828 107),Z5211,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2495 49),Z5792,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3547,(R (R Z7065 u16 16) u80 80),(R u87 Z342 87)⟩,⟨Z1213,Z4672,Z7655,Z1213⟩,⟨Z1983,(R (R Z5347 u84 84) u90 90),Z1983,Z1983⟩,⟨Z2659,(R Z5872 u126 126),Z2659,Z2659⟩⟩,⟨⟨(R u107 Z548 107),Z3761,Z7259,(R u107 Z548 107)⟩,⟨Z1388,Z4838,Z1388,Z1388⟩,⟨Z2092,Z5476,Z2092,Z2092⟩,⟨Z2830,Z6384,Z2830,Z2830⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4060 u84 84),(R (R Z7364 u16 16) u80 80),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1585,(R (R Z4950 u84 84) u126 126),Z1585,Z1585⟩,⟨(R u43 Z2252 43),(R (R Z5641 u90 90) u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3007 43),Z6794,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3067,Z6843,(R u65 Z27 65)⟩,⟨(R Z959 u23 23),Z4240,Z7402,(R Z959 u23 23)⟩,⟨(R u87 Z1613 87),Z5004,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2315 109),Z5689,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3359,Z6960,(R Z193 u84 84)⟩,⟨Z1128,Z4488,Z7526,Z1128⟩,⟨Z1873,(R Z5256 u126 126),Z1873,Z1873⟩,⟨(R u49 Z2523 49),(R Z5821 u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z380,Z3610,(R (R Z7176 u16 16) u80 80),Z380⟩,⟨Z1260,Z4740,Z7701,Z1260⟩,⟨Z2032,(R Z5384 u84 84),Z2032,Z2032⟩,⟨(R u113 Z2714 113),(R (R Z6108 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z612 u80 80),Z3822,(R (R Z7307 u16 16) u80 80),(R Z612 u80 80)⟩,⟨(R Z1434 u32 32),Z4875,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨Z2179,Z5499,Z2179,Z2179⟩,⟨(R u64 Z2860 64),Z6562,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3105,Z6872,(R u1 Z44 1)⟩,⟨Z1000,(R Z4296 u84 84),Z7424,Z1000⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5033,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2332 45),Z5720,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z263,Z3434,Z6988,Z263⟩,⟨Z1147,Z4536,Z7574,Z1147⟩,⟨(R u45 Z1892 45),Z5300,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2555 113),(R Z5841 u126 126),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3675,Z7196,(R u1 Z414 1)⟩,⟨Z1312,Z4781,Z7776,Z1312⟩,⟨Z2059,(R Z5408 u84 84),Z2059,Z2059⟩,⟨Z2764,(R (R Z6252 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u109 Z664 109),Z3873,(R (R Z7327 u16 16) u80 80),(R u109 Z664 109)⟩,⟨Z1493,Z4893,Z1493,Z1493⟩,⟨(R u43 Z2218 43),(R Z5597 u90 90),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2893,Z6725,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3211,(R (R Z6917 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z1068 u23 23),Z4348,Z7442,(R Z1068 u23 23)⟩,⟨Z1778,(R Z5054 u126 126),Z1778,Z1778⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5743,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z309,Z3498,Z7029,Z309⟩,⟨(R u87 Z1190 87),Z4626,Z7635,(R u87 Z1190 87)⟩,⟨Z1962,(R Z5320 u84 84),Z1962,Z1962⟩,⟨Z2626,(R Z5860 u126 126),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z496 78),Z3719,Z7238,(R u78 Z496 78)⟩,⟨Z1330,Z4809,Z7828,Z1330⟩,⟨Z2080,Z5449,Z2080,Z2080⟩,⟨(R Z2811 u23 23),Z6314,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z747 u16 16),Z4026,(R (R Z7345 u16 16) u80 80),(R Z747 u16 16)⟩,⟨Z1524,Z4934,Z1524,Z1524⟩,⟨(R u107 Z2240 107),(R Z5628 u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2971,(R (R Z6774 u16 16) u80 80),Z2971,Z2971⟩⟩⟩,⟨⟨⟨Z161,(R u64 Z3275 64),Z6935,Z161⟩,⟨Z1105,(R Z4444 u90 90),Z7466,Z1105⟩,⟨Z1840,Z5217,Z1840,Z1840⟩,⟨(R u113 Z2507 113),Z5799,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z348,Z3563,Z7086,Z348⟩,⟨(R (R Z1223 u23 23) u32 32),(R Z4688 u126 126),Z7663,(R (R Z1223 u23 23) u32 32)⟩,⟨Z1989,(R (R Z5351 u84 84) u90 90),Z1989,Z1989⟩,⟨Z2666,Z5996,Z2666,Z2666⟩⟩,⟨⟨(R u107 Z557 107),Z3765,Z7270,(R u107 Z557 107)⟩,⟨Z1408,(R Z4847 u126 126),Z1408,Z1408⟩,⟨Z2096,Z5480,Z2096,Z2096⟩,⟨Z2840,Z6456,Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4100,(R (R Z7368 u16 16) u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1596 u23 23) u32 32),Z4962,(R (R Z1596 u23 23) u32 32),(R (R Z1596 u23 23) u32 32)⟩,⟨(R u107 Z2272 107),(R (R Z5645 u90 90) u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3028 107),Z6801,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3082,Z6851,(R u65 Z31 65)⟩,⟨Z982,Z4252,Z7409,Z982⟩,⟨(R u96 Z1652 96),Z5008,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u109 Z2320 109),Z5698,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3380,Z6964,(R u65 Z221 65)⟩,⟨Z1132,Z4498,Z7534,Z1132⟩,⟨Z1879,Z5264,Z1879,Z1879⟩,⟨(R u49 Z2527 49),(R Z5826 u126 126),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z386,Z3633,(R (R Z7181 u16 16) u80 80),Z386⟩,⟨Z1278,Z4745,Z7709,Z1278⟩,⟨Z2047,(R (R Z5388 u84 84) u126 126),Z2047,Z2047⟩,⟨(R u113 Z2725 113),Z6174,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z616 u80 80),Z3837,(R (R Z7313 u16 16) u80 80),(R Z616 u80 80)⟩,⟨Z1449,Z4880,Z1449,Z1449⟩,⟨Z2201,Z5503,Z2201,Z2201⟩,⟨Z2872,Z6585,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 Z3121 45),(R (R Z6885 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1004,(R Z4304 u84 84),Z7428,Z1004⟩,⟨Z1745,Z5039,Z1745,Z1745⟩,⟨(R u109 Z2356 109),Z5727,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u78 Z275 78),Z3460,Z6999,(R u78 Z275 78)⟩,⟨(R u87 Z1178 87),Z4544,Z7586,(R u87 Z1178 87)⟩,⟨(R u109 Z1924 109),Z5306,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2574,Z5847,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z446 65),Z3683,Z7204,(R u65 Z446 65)⟩,⟨Z1316,(R Z4788 u84 84),Z7780,Z1316⟩,⟨Z2063,(R Z5412 u84 84),Z2063,Z2063⟩,⟨(R Z2781 u126 126),(R (R Z6268 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u78 Z714 78),Z3878,(R (R Z7332 u16 16) u80 80),(R u78 Z714 78)⟩,⟨Z1500,Z4897,Z1500,Z1500⟩,⟨(R u107 Z2226 107),(R Z5605 u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2921 113),Z6740,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3237,(R (R Z6921 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u87 Z1084 87),Z4356,Z7448,(R u87 Z1084 87)⟩,⟨Z1782,(R (R Z5195 u84 84) u90 90),Z1782,Z1782⟩,⟨(R Z2482 u128 128),Z5747,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u87 Z329 87),Z3505,(R (R Z7056 u16 16) u80 80),(R u87 Z329 87)⟩,⟨(R u87 Z1194 87),Z4640,Z7643,(R u87 Z1194 87)⟩,⟨Z1967,(R Z5324 u84 84),Z1967,Z1967⟩,⟨Z2646,(R Z5864 u126 126),Z2646,Z2646⟩⟩,⟨⟨Z512,Z3735,Z7244,Z512⟩,⟨Z1362,(R Z4830 u90 90),Z1362,Z1362⟩,⟨Z2084,Z5453,Z2084,Z2084⟩,⟨(R u87 Z2817 87),Z6334,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z772 u80 80),Z4035,(R (R Z7353 u16 16) u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1540 u14 14) u32 32),(R Z4940 u84 84),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨(R u43 Z2244 43),(R Z5633 u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2993 u126 126),Z6780,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨Z172,Z3317,Z6939,Z172⟩,⟨Z1109,(R Z4454 u90 90),Z7484,Z1109⟩,⟨Z1850,Z5221,Z1850,Z1850⟩,⟨(R u113 Z2511 113),Z5804,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z357,Z3572,Z7119,Z357⟩,⟨(R Z1227 u32 32),Z4698,Z7678,(R Z1227 u32 32)⟩,⟨Z1993,(R Z5359 u84 84),Z1993,Z1993⟩,⟨(R Z2676 u84 84),Z6012,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z579,Z3794,(R (R Z7294 u16 16) u80 80),Z579⟩,⟨Z1412,Z4854,Z1412,Z1412⟩,⟨Z2100,(R Z5486 u126 126),Z2100,Z2100⟩,⟨Z2844,Z6478,Z2844,Z2844⟩⟩,⟨⟨Z901,Z4112,(R (R Z7379 u16 16) u80 80),Z901⟩,⟨(R u96 Z1601 96),(R Z4982 u90 90),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u107 Z2276 107),(R Z5649 u90 90),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3037 107),Z6814,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3047,Z6824,(R u65 Z20 65)⟩,⟨(R (R Z931 u84 84) u90 90),Z4206,(R (R Z7389 u16 16) u80 80),(R (R Z931 u84 84) u90 90)⟩,⟨(R u96 (R u87 Z1606 87) 96),(R (R Z4989 u90 90) u126 126),(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,⟨(R u45 Z2301 45),Z5659,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z182,Z3323,Z6947,Z182⟩,⟨Z1114,(R (R Z4464 u90 90) u126 126),Z7507,Z1114⟩,⟨Z1859,(R Z5243 u90 90),Z1859,Z1859⟩,⟨(R u113 Z2516 113),Z5813,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z366,Z3581,Z7141,Z366⟩,⟨(R u87 Z1237 87),Z4712,Z7688,(R u87 Z1237 87)⟩,⟨Z2006,(R Z5368 u84 84),Z2006,Z2006⟩,⟨Z2681,Z6052,Z2681,Z2681⟩⟩,⟨⟨(R Z590 u16 16),Z3811,(R (R Z7299 u16 16) u80 80),(R Z590 u16 16)⟩,⟨Z1421,Z4868,Z1421,Z1421⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5492 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z2851 64),Z6502,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3098,Z6863,(R u1 Z37 1)⟩,⟨Z993,(R Z4270 u84 84),Z7415,Z993⟩,⟨(R (R u96 Z1673 96) u128 128),Z5023,(R (R u96 Z1673 96) u128 128),(R (R u96 Z1673 96) u128 128)⟩,⟨(R u109 Z2325 109),(R Z5703 u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3412,Z6973,(R u65 Z232 65)⟩,⟨Z1139,Z4510,Z7567,Z1139⟩,⟨Z1884,Z5284,Z1884,Z1884⟩,⟨(R u49 Z2532 49),(R Z5833 u126 126),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z402,Z3652,Z7189,Z402⟩,⟨(R Z1304 u90 90),Z4750,Z7739,(R Z1304 u90 90)⟩,⟨Z2052,(R Z5394 u84 84),Z2052,Z2052⟩,⟨Z2750,(R (R Z6235 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3854,(R (R Z7320 u16 16) u80 80),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1468,Z4886,Z1468,Z1468⟩,⟨Z2206,(R Z5508 u126 126),Z2206,Z2206⟩,⟨Z2882,Z6596,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 Z3151 109),Z6902,(R u65 Z69 65)⟩,⟨Z1009,(R Z4320 u90 90),Z7434,Z1009⟩,⟨Z1769,Z5047,Z1769,Z1769⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5733,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u78 Z288 78),Z3467,Z7006,(R u78 Z288 78)⟩,⟨(R u87 Z1183 87),Z4596,Z7601,(R u87 Z1183 87)⟩,⟨Z1939,Z5311,Z1939,Z1939⟩,⟨(R u113 Z2602 113),(R Z5852 u126 126),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3708,Z7217,(R Z480 u14 14)⟩,⟨Z1321,(R Z4794 u84 84),Z7787,Z1321⟩,⟨Z2068,(R (R Z5417 u84 84) u126 126),Z2068,Z2068⟩,⟨(R Z2786 u126 126),Z6300,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z3886,(R (R Z7337 u16 16) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1510,Z4902,Z1510,Z1510⟩,⟨(R u107 Z2232 107),(R Z5620 u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2942,(R (R Z6765 u16 16) u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z141,Z3263,(R (R Z6927 u16 16) u80 80),Z141⟩,⟨Z1098,Z4368,Z7455,Z1098⟩,⟨(R u107 Z1818 107),(R (R Z5206 u84 84) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2490 49),(R Z5752 u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3524,(R (R Z7061 u16 16) u80 80),(R u87 Z334 87)⟩,⟨(R u87 Z1199 87),Z4660,Z7652,(R u87 Z1199 87)⟩,⟨Z1979,(R (R Z5344 u84 84) u90 90),Z1979,Z1979⟩,⟨Z2651,(R Z5869 u126 126),Z2651,Z2651⟩⟩,⟨⟨(R u107 Z542 107),Z3758,Z7253,(R u107 Z542 107)⟩,⟨Z1383,(R Z4835 u90 90),Z1383,Z1383⟩,⟨Z2089,Z5461,Z2089,Z2089⟩,⟨(R u87 Z2822 87),Z6364,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4044 u126 126),(R (R Z7360 u16 16) u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 (R u78 Z1559 78) 96),(R Z4947 u84 84),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨(R u43 Z2249 43),(R Z5638 u90 90),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z2998 u90 90) u126 126),Z6788,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3061,Z6837,(R u65 Z24 65)⟩,⟨Z936,Z4224,Z7399,Z936⟩,⟨Z1610,(R Z5000 u126 126),Z1610,Z1610⟩,⟨(R u45 Z2311 45),Z5683,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3328,Z6954,(R Z190 u84 84)⟩,⟨Z1125,Z4472,Z7520,Z1125⟩,⟨Z1867,Z5247,Z1867,Z1867⟩,⟨(R u113 Z2520 113),Z5817,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3595,(R (R Z7173 u16 16) u80 80),(R Z377 u16 16)⟩,⟨(R u96 Z1247 96),Z4728,Z7695,(R u96 Z1247 96)⟩,⟨Z2018,(R Z5372 u84 84),Z2018,Z2018⟩,⟨(R u113 Z2708 113),Z6066,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z605,Z3818,(R (R Z7303 u16 16) u80 80),Z605⟩,⟨Z1428,Z4872,Z1428,Z1428⟩,⟨Z2176,Z5496,Z2176,Z2176⟩,⟨(R u64 Z2855 64),Z6528,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3102,Z6869,(R u1 Z41 1)⟩,⟨Z997,(R Z4288 u84 84),Z7420,Z997⟩,⟨(R (R u96 (R Z1677 u80 80) 96) u128 128),Z5028,(R (R u96 (R Z1677 u80 80) 96) u128 128),(R (R u96 (R Z1677 u80 80) 96) u128 128)⟩,⟨Z2329,(R Z5707 u126 126),Z2329,Z2329⟩⟩,⟨⟨Z244,Z3420,Z6978,Z244⟩,⟨Z1144,Z4528,Z7571,Z1144⟩,⟨Z1888,Z5291,Z1888,Z1888⟩,⟨(R u113 Z2552 113),(R Z5837 u126 126),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z406,Z3671,Z7193,Z406⟩,⟨Z1309,Z4776,Z7764,Z1309⟩,⟨Z2056,(R Z5404 u84 84),Z2056,Z2056⟩,⟨Z2757,(R (R Z6246 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u109 Z659 109),Z3864,(R (R Z7324 u16 16) u80 80),(R u109 Z659 109)⟩,⟨Z1489,Z4890,Z1489,Z1489⟩,⟨(R u43 Z2213 43),(R Z5594 u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2890 u128 128),Z6717,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 Z3173 64),Z6910,(R u1 Z89 1)⟩,⟨(R Z1064 u23 23),Z4338,Z7439,(R Z1064 u23 23)⟩,⟨Z1774,Z5051,Z1774,Z1774⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5739,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u78 Z293 78),Z3493,Z7018,(R u78 Z293 78)⟩,⟨(R u87 Z1187 87),(R Z4616 u126 126),Z7625,(R u87 Z1187 87)⟩,⟨Z1955,(R Z5316 u84 84),Z1955,Z1955⟩,⟨(R u113 Z2614 113),Z5857,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3715,Z7229,(R u78 Z486 78)⟩,⟨Z1325,(R Z4798 u84 84),Z7792,Z1325⟩,⟨Z2077,(R Z5440 u90 90),Z2077,Z2077⟩,⟨Z2808,Z6308,Z2808,Z2808⟩⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z4004,(R (R Z7341 u16 16) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨Z1516,Z4926,Z1516,Z1516⟩,⟨(R u107 Z2237 107),(R Z5624 u90 90),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2962,(R (R Z6770 u16 16) u80 80),Z2962,Z2962⟩⟩⟩,⟨⟨⟨Z158,(R u64 Z3269 64),Z6932,Z158⟩,⟨Z1102,(R Z4436 u90 90),Z7459,Z1102⟩,⟨(R u107 Z1830 107),Z5213,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2496 49),(R Z5794 u126 126),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3551,(R (R Z7066 u16 16) u80 80),(R u87 Z343 87)⟩,⟨Z1214,Z4676,Z7656,Z1214⟩,⟨Z1984,(R (R Z5348 u84 84) u90 90),Z1984,Z1984⟩,⟨Z2660,Z5970,Z2660,Z2660⟩⟩,⟨⟨(R u107 Z551 107),Z3762,Z7260,(R u107 Z551 107)⟩,⟨Z1394,Z4843,Z1394,Z1394⟩,⟨Z2093,Z5477,Z2093,Z2093⟩,⟨(R u87 Z2831 87),Z6404,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4080,(R (R Z7365 u16 16) u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1588,(R Z4951 u84 84),Z1588,Z1588⟩,⟨(R u107 Z2269 107),(R Z5642 u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3009 43),Z6796,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 Z3070 64),Z6848,(R u65 Z28 65)⟩,⟨Z960,Z4244,Z7405,Z960⟩,⟨Z1614,Z5005,Z1614,Z1614⟩,⟨(R u109 Z2316 109),(R Z5691 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z194,Z3372,Z6961,Z194⟩,⟨Z1129,Z4492,Z7531,Z1129⟩,⟨Z1875,Z5259,Z1875,Z1875⟩,⟨(R u49 Z2524 49),Z5823,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z382,Z3613,(R (R Z7177 u16 16) u80 80),Z382⟩,⟨Z1261,Z4742,Z7703,Z1261⟩,⟨Z2043,(R Z5385 u84 84),Z2043,Z2043⟩,⟨(R u113 Z2718 113),Z6134,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z613 u80 80),Z3823,(R (R Z7308 u16 16) u80 80),(R Z613 u80 80)⟩,⟨(R Z1435 u32 32),Z4876,(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨Z2195,Z5500,Z2195,Z2195⟩,⟨Z2867,Z6564,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u45 Z3108 45),Z6874,(R u1 Z45 1)⟩,⟨Z1001,(R Z4298 u84 84),Z7425,Z1001⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5034 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2334 45),Z5721,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3436,Z6990,(R Z269 u14 14)⟩,⟨(R u87 Z1175 87),Z4538,Z7576,(R u87 Z1175 87)⟩,⟨(R u45 Z1904 45),(R Z5301 u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2556 113),Z5842,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3677,Z7197,(R u65 Z434 65)⟩,⟨Z1313,(R Z4782 u126 126),Z7777,Z1313⟩,⟨Z2060,(R Z5409 u84 84),Z2060,Z2060⟩,⟨Z2772,(R (R Z6258 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z702 78),Z3874,(R (R Z7328 u16 16) u80 80),(R u78 Z702 78)⟩,⟨Z1494,Z4894,Z1494,Z1494⟩,⟨(R u43 Z2222 43),(R Z5600 u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2898 49),Z6726,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 Z3216 64),(R (R Z6918 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u87 Z1070 87),Z4350,Z7444,(R u87 Z1070 87)⟩,⟨Z1779,Z5055,Z1779,Z1779⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5744,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z318,Z3500,Z7032,Z318⟩,⟨(R u87 Z1191 87),Z4628,Z7636,(R u87 Z1191 87)⟩,⟨Z1964,(R Z5321 u84 84),Z1964,Z1964⟩,⟨Z2628,Z5861,Z2628,Z2628⟩⟩,⟨⟨(R u78 Z498 78),Z3721,Z7239,(R u78 Z498 78)⟩,⟨Z1333,Z4810,Z7838,Z1333⟩,⟨Z2081,Z5450,Z2081,Z2081⟩,⟨(R Z2812 u23 23),Z6316,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R Z748 u16 16),Z4028,(R (R Z7348 u16 16) u80 80),(R Z748 u16 16)⟩,⟨Z1526,(R Z4935 u126 126),Z1526,Z1526⟩,⟨(R u107 Z2241 107),(R Z5629 u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2972,(R (R Z6775 u16 16) u80 80),Z2972,Z2972⟩⟩⟩,⟨⟨⟨Z163,(R u64 Z3276 64),Z6936,Z163⟩,⟨Z1106,(R Z4448 u90 90),Z7479,Z1106⟩,⟨Z1841,Z5218,Z1841,Z1841⟩,⟨(R u113 Z2508 113),(R Z5800 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z353,Z3564,Z7087,Z353⟩,⟨(R Z1224 u23 23),Z4692,Z7665,(R Z1224 u23 23)⟩,⟨Z1990,(R Z5355 u84 84),Z1990,Z1990⟩,⟨Z2668,Z6001,Z2668,Z2668⟩⟩,⟨⟨(R u107 Z558 107),Z3769,Z7279,(R u107 Z558 107)⟩,⟨Z1409,Z4848,Z1409,Z1409⟩,⟨Z2097,Z5482,Z2097,Z2097⟩,⟨Z2841,Z6458,Z2841,Z2841⟩⟩,⟨⟨Z883,Z4104,(R (R Z7373 u16 16) u80 80),Z883⟩,⟨(R (R Z1597 u23 23) u32 32),Z4963,(R (R Z1597 u23 23) u32 32),(R (R Z1597 u23 23) u32 32)⟩,⟨(R u107 Z2273 107),(R Z5646 u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3031 107),Z6809,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3087,Z6852,(R u65 Z32 65)⟩,⟨(R Z986 u84 84),(R Z4254 u84 84),Z7411,(R Z986 u84 84)⟩,⟨(R u96 Z1653 96),Z5009,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u109 Z2321 109),Z5699,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3388,Z6967,(R u65 Z225 65)⟩,⟨Z1133,Z4500,Z7535,Z1133⟩,⟨Z1880,Z5267,Z1880,Z1880⟩,⟨(R u49 Z2528 49),Z5827,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z391,Z3635,(R (R Z7183 u16 16) u80 80),Z391⟩,⟨Z1279,Z4746,Z7710,Z1279⟩,⟨Z2048,(R Z5389 u84 84),Z2048,Z2048⟩,⟨(R u113 Z2726 113),Z6176,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z617 u80 80),Z3845,(R (R Z7315 u16 16) u80 80),(R Z617 u80 80)⟩,⟨(R u96 Z1458 96),(R Z4881 u126 126),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2202,(R Z5504 u126 126),Z2202,Z2202⟩,⟨Z2873,Z6586,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 Z3143 109),Z6890,(R u65 Z65 65)⟩,⟨Z1005,(R (R Z4306 u84 84) u126 126),Z7429,Z1005⟩,⟨Z1754,(R Z5040 u126 126),Z1754,Z1754⟩,⟨(R u109 Z2357 109),Z5728,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u78 Z281 78),Z3462,Z7002,(R u78 Z281 78)⟩,⟨(R u87 Z1179 87),(R Z4546 u126 126),Z7588,(R u87 Z1179 87)⟩,⟨(R u109 Z1925 109),Z5307,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2575,(R Z5848 u126 126),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z449 65),Z3684,Z7206,(R u65 Z449 65)⟩,⟨Z1317,(R Z4790 u84 84),Z7782,Z1317⟩,⟨Z2064,(R (R Z5413 u84 84) u126 126),Z2064,Z2064⟩,⟨(R Z2782 u126 126),(R (R Z6278 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z715 78),Z3880,(R (R Z7333 u16 16) u80 80),(R u78 Z715 78)⟩,⟨Z1501,Z4898,Z1501,Z1501⟩,⟨(R u107 Z2227 107),(R (R Z5606 u90 90) u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2924 113),Z6742,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3258 u128 128),(R (R Z6923 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1093,Z4360,Z7449,Z1093⟩,⟨Z1784,(R Z5199 u84 84),Z1784,Z1784⟩,⟨(R Z2483 u80 80),(R Z5748 u126 126),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z330,Z3506,(R (R Z7057 u16 16) u80 80),Z330⟩,⟨(R u87 Z1195 87),(R Z4644 u126 126),Z7646,(R u87 Z1195 87)⟩,⟨Z1969,(R (R Z5325 u84 84) u126 126),Z1969,Z1969⟩,⟨Z2647,Z5865,Z2647,Z2647⟩⟩,⟨⟨(R u43 Z519 43),Z3737,Z7246,(R u43 Z519 43)⟩,⟨Z1365,(R Z4831 u90 90),Z1365,Z1365⟩,⟨Z2085,Z5456,Z2085,Z2085⟩,⟨Z2818,Z6336,Z2818,Z2818⟩⟩,⟨⟨(R Z773 u80 80),Z4036,(R (R Z7354 u16 16) u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1545 u14 14) u32 32),(R Z4941 u84 84),(R (R Z1545 u14 14) u32 32),(R (R Z1545 u14 14) u32 32)⟩,⟨(R u43 Z2245 43),(R Z5634 u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z2994 u90 90) u126 126),Z6781,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨Z174,Z3318,Z6941,Z174⟩,⟨Z1110,(R Z4456 u90 90),Z7492,Z1110⟩,⟨Z1852,(R Z5235 u90 90),Z1852,Z1852⟩,⟨(R u113 Z2512 113),(R Z5805 u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z359,Z3574,Z7129,Z359⟩,⟨(R u96 (R u87 Z1229 87) 96),Z4700,Z7679,(R u96 (R u87 Z1229 87) 96)⟩,⟨Z1994,(R (R Z5361 u84 84) u126 126),Z1994,Z1994⟩,⟨(R Z2677 u84 84),(R (R Z6038 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z586 u16 16),Z3795,(R (R Z7295 u16 16) u80 80),(R Z586 u16 16)⟩,⟨Z1413,Z4855,Z1413,Z1413⟩,⟨Z2101,Z5487,Z2101,Z2101⟩,⟨(R u64 Z2845 64),Z6480,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z906,(R Z4114 u126 126),(R (R Z7381 u16 16) u80 80),Z906⟩,⟨(R u96 Z1602 96),(R Z4985 u90 90),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u107 Z2277 107),(R (R Z5650 u90 90) u126 126),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3041 107),Z6818,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35087 ok35087)
