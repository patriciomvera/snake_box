import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s38887 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727597867061) (lf 882809985133166652) (lf 57349)) (node (lf 86441664369572064459407374) (lf 3178869) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1482805) (lf 138551351017536) (lf 1482805) (lf 1482805)) (node (lf 1071970524325265550) (lf 639588116927201292) (lf 1071970524325265550) (lf 1071970524325265550))) (node (node (lf 40133852274697) (lf 139105067245805) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241189) (lf 954870335063883822) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015911276715) (lf 7600842277067709333544) (lf 105015911276715) (lf 105015911276715)) (node (lf 778333) (lf 1152998479011381260) (lf 778333) (lf 778333))) (node (node (lf 25839664226315) (lf 3457297) (lf 25839664226315) (lf 25839664226315)) (node (lf 59926672416805) (lf 9297969740255699828752) (lf 59926672416805) (lf 59926672416805)) (node (lf 105015911243935) (lf 7527136375461634375738) (lf 105015911243935) (lf 105015911243935)) (node (lf 7315726437) (lf 765702100633337892) (lf 7315726437) (lf 7315726437))) (node (node (lf 3422724115) (lf 3244351) (lf 3422724115) (lf 3422724115)) (node (lf 105015105872015) (lf 100066832859176) (lf 105015105872015) (lf 105015105872015)) (node (lf 57729796874311) (lf 6272631650169745866760) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792478797) (lf 7010555475006696325162) (lf 68726792478797) (lf 68726792478797)))) (node (node (node (lf 1138823) (lf 1135041812513980596) (lf 140746078945340) (lf 1138823)) (node (lf 1351843) (lf 3416479) (lf 1351843) (lf 1351843)) (node (lf 99517816152213) (lf 14228062292) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 738667310071709708) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 110510650499205) (lf 141304358985919) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318121824393) (lf 1144030866671910996) (lf 97318121824393) (lf 97318121824393)) (node (lf 33539064504365) (lf 7600959370658021179432) (lf 33539064504365) (lf 33539064504365)) (node (lf 1663131) (lf 7010555459613533536270) (lf 1663131) (lf 1663131))) (node (node (lf 113810124972175) (lf 3195173) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304007577765) (lf 1143993478646005776) (lf 130304007577765) (lf 130304007577765)) (node (lf 70922862583869) (lf 9371873836529263165504) (lf 70922862583869) (lf 70922862583869)) (node (lf 15906676901) (lf 9002812838871671652388) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516071190661) (lf 3375437) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737416572945) (lf 112161729380396) (lf 35737416572945) (lf 35737416572945)) (node (lf 1044953874296258756) (lf 6494019600652427411464) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906480301) (lf 8707718980185845383210) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 4630618117) (lf 70926621122665) (lf 9003083069142965534782) (lf 4630618117)) (node (lf 125905692598437) (lf 1135014318682636312) (lf 125905692598437) (lf 125905692598437)) (node (lf 16577388723) (lf 6715398556030482104350) (lf 16577388723) (lf 16577388723)) (node (lf 729171) (lf 8781415867995595816972) (lf 729171) (lf 729171))) (node (node (lf 2885787659) (lf 2105599) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 113259361976336) (lf 1400875) (lf 1400875)) (node (lf 69823350956091) (lf 9372080991117006307372) (lf 69823350956091) (lf 69823350956091)) (node (lf 17248788697) (lf 7010501419716539875348) (lf 17248788697) (lf 17248788697))) (node (node (lf 9346855575561) (lf 3309867) (lf 9346855575561) (lf 9346855575561)) (node (lf 34637904994319) (lf 139648178307096) (lf 34637904994319) (lf 34637904994319)) (node (lf 1663171) (lf 1062965521542905892) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1044925280483409956) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268893319) (lf 3539285) (lf 10268893319) (lf 10268893319)) (node (lf 106114751766697) (lf 139649654702126) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535388872717) (lf 8560090965708674318344) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040714415) (lf 96762392444976) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1006706695) (lf 17114816755) (lf 1006706695) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 14228676692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953493657) (lf 7600923336363444011038) (lf 12953493657) (lf 12953493657)) (node (lf 1630359) (lf 1062926485121630220) (lf 1630359) (lf 1630359))) (node (node (lf 9887797121270128132100) (lf 3350935) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8633859947400709554314) (lf 7600815242275805528080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 69823216607263) (lf 1144009971320422446) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892581) (lf 1062930883168141332) (lf 1892581) (lf 1892581))) (node (node (lf 3288473609) (lf 3359031) (lf 3288473609) (lf 3288473609)) (node (lf 97318524510375) (lf 94568603549726) (lf 97318524510375) (lf 97318524510375)) (node (lf 8412670170696942895236) (lf 7231754255613330292744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1049465172316979368) (lf 9445525690541763067942) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14563877001) (lf 3178857) (lf 14563877001) (lf 14563877001)) (node (lf 92487031319405306755432466) (lf 12214796342) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1062970472097415308) (lf 1044909887320621064) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130857723297968) (lf 1044931877553176624) (lf 130857723297968) (lf 130857723297968))))) (node (node (node (node (lf 90119) (lf 68727329169461) (lf 1071961172301299772) (lf 90119)) (node (lf 104464276209806) (lf 3252619) (lf 104464276209806) (lf 104464276209806)) (node (lf 29140480991253) (lf 116561655005256) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535388905489) (lf 9445372553860781031436) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 79791760605864921497911300) (lf 1153060609606975724) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 1135014320695902262) (lf 26940786647049) (lf 26940786647049)) (node (lf 138001528610987) (lf 7084360464600666636328) (lf 138001528610987) (lf 138001528610987)) (node (lf 679963) (lf 9445777877827245113356) (lf 679963) (lf 679963))) (node (node (lf 43433863667727) (lf 3293461) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538124849165) (lf 7600923328666862616592) (lf 33538124849165) (lf 33538124849165)) (node (lf 140200551833775) (lf 9371846811632964010042) (lf 140200551833775) (lf 140200551833775)) (node (lf 7852630117) (lf 8707628904894762926116) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013756563) (lf 3473729) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 112161460944936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 57729259970569) (lf 738665111048454152) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824868412175078228012) (lf 8707655929791062081578) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 1335435) (lf 1135041811574325428) (lf 1153049056546455612) (lf 1335435)) (node (lf 1351717) (lf 3359103) (lf 1351717) (lf 1351717)) (node (lf 16443154581) (lf 17046683768) (lf 16443154581) (lf 16443154581)) (node (lf 102762974708232082422267924) (lf 9002749775282748817420) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 92919001391241) (lf 1153061709118619838) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402121) (lf 7822104113566684741648) (lf 128104447402121) (lf 128104447402121)) (node (lf 68723839311925) (lf 1134999473396580392) (lf 68723839311925) (lf 68723839311925)) (node (lf 6241820749) (lf 855761998687207438) (lf 6241820749) (lf 6241820749))) (node (node (lf 113811198697611) (lf 3326245) (lf 113811198697611) (lf 113811198697611)) (node (lf 1062946280693907620) (lf 94568200896536) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 4362575921) (lf 9298113886230101524552) (lf 4362575921) (lf 4362575921)) (node (lf 9003074085041038983332) (lf 90165322678308) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 810731505810817156) (lf 3359055) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11215908654132681342992) (lf 138550008840236) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1044953874296242312) (lf 8560054936911655288840) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1957999) (lf 9445615764733333897258) (lf 1957999) (lf 1957999)))) (node (node (node (lf 9463472261) (lf 13872496543863466164312) (lf 8781695121958818873412) (lf 9463472261)) (node (lf 99517413499013) (lf 12080930868) (lf 99517413499013) (lf 99517413499013)) (node (lf 12282290327) (lf 9297942726354516951070) (lf 12282290327) (lf 12282290327)) (node (lf 680007) (lf 7010555458514021908492) (lf 680007) (lf 680007))) (node (node (lf 11476770955) (lf 17249050817) (lf 11476770955) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 139647641436176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 35738356146207) (lf 7084387489496965791790) (lf 35738356146207) (lf 35738356146207)) (node (lf 2097372) (lf 765693304540315668) (lf 2097372) (lf 2097372))) (node (node (lf 1140973577) (lf 3178801) (lf 1140973577) (lf 1140973577)) (node (lf 25841409253391) (lf 774702706844860440) (lf 25841409253391) (lf 25841409253391)) (node (lf 97926681079912863791333380) (lf 14160625724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500754985) (lf 8781713118765142343716) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10671546503) (lf 3490135) (lf 10671546503) (lf 10671546503)) (node (lf 11879686289) (lf 109963242962996) (lf 11879686289) (lf 11879686289)) (node (lf 100344237589254090412032012) (lf 1044909887320457224) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960233) (lf 1098975073886765104) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 10134560903) (lf 16846250171) (lf 10134560903) (lf 10134560903)) (node (lf 127005338443943) (lf 1597560) (lf 127005338443943) (lf 127005338443943)) (node (lf 105565331554456) (lf 9371810767442782191646) (lf 105565331554456) (lf 105565331554456)) (node (lf 5973385289) (lf 855760900383555596) (lf 5973385289) (lf 5973385289))) (node (node (lf 112711552835723) (lf 3227913) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055131685) (lf 6641602564839673528336) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115691405487) (lf 864790092555223092) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876131) (lf 1098959680724140052) (lf 1876131) (lf 1876131))) (node (node (lf 82209907429028706310520840) (lf 3506487) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 105015240155303) (lf 102265185058846) (lf 105015240155303) (lf 105015240155303)) (node (lf 6912811079) (lf 6124958618387998687240) (lf 6912811079) (lf 6912811079)) (node (lf 7449960491) (lf 1044926379994873894) (lf 7449960491) (lf 7449960491))) (node (node (lf 3959644179) (lf 3178861) (lf 3959644179) (lf 3959644179)) (node (lf 102816485367955) (lf 109963645616186) (lf 102816485367955) (lf 102816485367955)) (node (lf 100949364644900102929465414) (lf 1152996279988125704) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1990771) (lf 8707908134668730171440) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 548875) (lf 139104664576213) (lf 1044942872669356092) (lf 548875)) (node (lf 4362330137) (lf 3449251) (lf 4362330137) (lf 4362330137)) (node (lf 64325524299813) (lf 116561923440716) (lf 64325524299813) (lf 64325524299813)) (node (lf 1513254010252492816) (lf 8559955859918876213260) (lf 1513254010252492816) (lf 1513254010252492816))) (node (node (lf 84122371432583) (lf 1153060609204256988) (lf 84122371432583) (lf 84122371432583)) (node (lf 10920940888539839889416) (lf 107215269593152) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1126004372998078634) (lf 7084387486198430908456) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810643) (lf 6272631653468280750094) (lf 1810643) (lf 1810643))) (node (node (lf 81605370723245044590043142) (lf 3522841) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 90673421238059478307602444) (lf 7527172381168909221904) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9371810785588751548590) (lf 900825486644019264) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7852564517) (lf 7231916400593078714404) (lf 7852564517) (lf 7852564517))) (node (node (lf 46730922074117) (lf 3195205) (lf 46730922074117) (lf 46730922074117)) (node (lf 1450033) (lf 138549740404776) (lf 1450033) (lf 1450033)) (node (lf 99135754527523827993837576) (lf 9445471630853560107016) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906726061) (lf 855777391849996330) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 7158066364012550996100) (lf 8523800631) (lf 1153052355081388092) (lf 7158066364012550996100)) (node (lf 55528088969221) (lf 3473791) (lf 55528088969221) (lf 55528088969221)) (node (lf 34638307680295) (lf 6715371534432717832222) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330671253) (lf 9445480640251838119948) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 6198790635083801870468) (lf 2105473) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342749833) (lf 94567664025616) (lf 11342749833) (lf 11342749833)) (node (lf 95509714830349899919687724) (lf 9297942734051098345516) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1810637) (lf 1062927584633257998) (lf 1810637) (lf 1810637))) (node (node (lf 113811198828687) (lf 3260711) (lf 113811198828687) (lf 113811198828687)) (node (lf 1433647) (lf 102264782405656) (lf 1433647) (lf 1433647)) (node (lf 11806492703664705601584) (lf 116007872462860) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7449927719) (lf 1098968476816998436) (lf 7449927719) (lf 7449927719))) (node (node (lf 954862087049461892) (lf 3539279) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106114751783085) (lf 102266258800686) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772262603) (lf 7231916385199915925512) (lf 15772262603) (lf 15772262603)) (node (lf 17114718443) (lf 8781713122063677227050) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 10000375941) (lf 8523849851) (lf 1153051255569743952) (lf 10000375941)) (node (lf 8412526040113757855906) (lf 13087752250) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9076653868811560468630) (lf 9297969747952281223198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777875) (lf 8707655913298387664908) (lf 1777875) (lf 1777875))) (node (node (lf 11476885643) (lf 3195139) (lf 11476885643) (lf 11476885643)) (node (lf 96218878664843) (lf 7084261372214724771856) (lf 96218878664843) (lf 96218878664843)) (node (lf 34638576148511) (lf 864786794020339758) (lf 34638576148511) (lf 34638576148511)) (node (lf 942181) (lf 9445525680646158417940) (lf 942181) (lf 942181))) (node (node (lf 5435957263) (lf 3309873) (lf 5435957263) (lf 5435957263)) (node (lf 61026049810447) (lf 7600923333064909127704) (lf 61026049810447) (lf 61026049810447)) (node (lf 125907840344261) (lf 1098986069003329604) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282196222757368004648) (lf 6494019617145101828134) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13745439023113) (lf 3318163) (lf 13745439023113) (lf 13745439023113)) (node (lf 7084346957107568115856) (lf 138550545711156) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 130306960629957) (lf 1152996279987961864) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040927409) (lf 8560145030894435418160) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 11208351879) (lf 70926889492541) (lf 11208351879) (lf 11208351879)) (node (lf 6715398561535624495238) (lf 16913031292) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1531963) (lf 9371873817837565493278) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 882782498147827724) (lf 5973286937) (lf 5973286937))) (node (node (lf 112711552835717) (lf 3195149) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538124898341) (lf 6862972500923845558288) (lf 33538124898341) (lf 33538124898341)) (node (lf 106115691372703) (lf 7084387493895012302902) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892515) (lf 6494001601647080685604) (lf 1892515) (lf 1892515))) (node (node (lf 97316510998665) (lf 3522875) (lf 97316510998665) (lf 97316510998665)) (node (lf 131404458762415) (lf 113260301500446) (lf 131404458762415) (lf 131404458762415)) (node (lf 15503794375) (lf 8559928836122088685576) (lf 15503794375) (lf 15503794375)) (node (lf 15906726059) (lf 8560172046994641551398) (lf 15906726059) (lf 15906726059))) (node (node (lf 12550660251) (lf 3162479) (lf 12550660251) (lf 12550660251)) (node (lf 133603213631667) (lf 12483231802) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532717255) (lf 9445777875628221857800) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 9445804919216218685488) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1138821) (lf 139104664461493) (lf 127550328799292) (lf 1138821)) (node (lf 303139) (lf 3187075) (lf 303139) (lf 303139)) (node (lf 11363716799950764670996) (lf 116562057658446) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1728707) (lf 6493992581253686394892) (lf 1728707) (lf 1728707))) (node (node (lf 110511187370119) (lf 115457138711704186634616894) (lf 110511187370119) (lf 110511187370119)) (node (lf 11342766245) (lf 1135017070347386952) (lf 11342766245) (lf 11342766245)) (node (lf 9224227823600260169882) (lf 7600923341861002149928) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728715) (lf 8560036925811680657422) (lf 1728715) (lf 1728715))) (node (node (lf 87420906365063) (lf 3490079) (lf 87420906365063) (lf 87420906365063)) (node (lf 95119232770189) (lf 927820696129224720) (lf 95119232770189) (lf 95119232770189)) (node (lf 9371806279240076607646) (lf 918839885153534016) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15638241477) (lf 9002803831672416895012) (lf 15638241477) (lf 15638241477))) (node (node (lf 10182981059645083369476) (lf 3375433) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 26941189333009) (lf 100067101294636) (lf 26941189333009) (lf 26941189333009)) (node (lf 128107668906181) (lf 8560036922513145774088) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676941) (lf 1062942977796046890) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 2483101701) (lf 17114783927) (lf 9002893917958615629886) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 9664225296) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11437512784544503480342) (lf 774706005379743774) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8117540287063797563540) (lf 7231889365801174908940) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 7379454317793767399558) (lf 70926889590849) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15637815465) (lf 102264245534736) (lf 15637815465) (lf 15637815465)) (node (lf 1564735) (lf 7527136367765052981292) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 6272631656766815633428) (lf 16980353229) (lf 16980353229))) (node (node (lf 7600842271574581174410) (lf 3162411) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 61026184060971) (lf 113259898847256) (lf 61026184060971) (lf 61026184060971)) (node (lf 140750441922736) (lf 1153037512614084622) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638257831) (lf 882795692287361060) (lf 15638257831) (lf 15638257831))) (node (node (lf 3691192343) (lf 3391829) (lf 3691192343) (lf 3691192343)) (node (lf 11879702697) (lf 113261375242286) (lf 11879702697) (lf 11879702697)) (node (lf 8634004080183119200394) (lf 9002803816279254106120) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911055) (lf 9445831937515448074282) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 13221666949) (lf 17114833147) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 13423370312) (lf 1368103) (lf 1368103)) (node (lf 12953510057) (lf 7084387480700872769566) (lf 12953510057) (lf 12953510057)) (node (lf 1728711) (lf 855760899175579660) (lf 1728711) (lf 1728711))) (node (node (lf 9887652990688889487364) (lf 3260675) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129205167055019) (lf 6420223621556246741008) (lf 129205167055019) (lf 129205167055019)) (node (lf 69823216705567) (lf 7600977388355065577518) (lf 69823216705567) (lf 69823216705567)) (node (lf 942187) (lf 9445534687845413175316) (lf 942187) (lf 942187))) (node (node (lf 44531361882121) (lf 3277107) (lf 44531361882121) (lf 44531361882121)) (node (lf 61027123585039) (lf 1134990677303558168) (lf 61027123585039) (lf 61027123585039)) (node (lf 125908377247941) (lf 6051162634893771505672) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257833) (lf 792724799251415078) (lf 15638257833) (lf 15638257833))) (node (node (lf 10268893333) (lf 3228003) (lf 10268893333) (lf 10268893333)) (node (lf 63225878454323) (lf 109963377180726) (lf 63225878454323) (lf 63225878454323)) (node (lf 1062970472097464516) (lf 9445588724443871952904) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17248919729) (lf 8560172052492199690288) (lf 17248919729) (lf 17248919729)))) (node (node (node (lf 7305658333200028598407) (lf 114852675792889672658288700) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 1134999473396146216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 33539064422427) (lf 7527046293573482151976) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564368537) (lf 1044912086343876620) (lf 14564368537) (lf 14564368537))) (node (node (lf 918828891648401546) (lf 3162383) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59927477723179) (lf 9297942718657935556624) (lf 59927477723179) (lf 59927477723179)) (node (lf 140200686117023) (lf 9371846809433940754486) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990851) (lf 8707610890496253411364) (lf 1990851) (lf 1990851))) (node (node (lf 96766755192972) (lf 3277117) (lf 96766755192972) (lf 96766755192972)) (node (lf 131403384971431) (lf 139648580960286) (lf 131403384971431) (lf 131403384971431)) (node (lf 8486430125394151096454) (lf 666607515668217864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 1153012772662542374) (lf 16846250155) (lf 16846250155))) (node (node (lf 4228112411) (lf 3285391) (lf 4228112411) (lf 4228112411)) (node (lf 8929061901273753084066) (lf 112163071557696) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 130855776895174) (lf 6051171644292049518604) (lf 130855776895174) (lf 130855776895174)) (node (lf 2007157) (lf 1098976173398392882) (lf 2007157) (lf 2007157)))))) (node (node (node (node (node (lf 90117) (lf 66528306045013) (lf 104458973855804) (lf 90117)) (node (lf 105014032031887) (lf 3228021) (lf 105014032031887) (lf 105014032031887)) (node (lf 33538661834789) (lf 139650862661696) (lf 33538661834789) (lf 33538661834789)) (node (lf 44535523156041) (lf 639588118269378572) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 40134926016521) (lf 141304224719085) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663433) (lf 1135002771931029550) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015911276699) (lf 9297942731852075089960) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007709) (lf 8707908114877520871436) (lf 1007709) (lf 1007709))) (node (node (lf 25840603766799) (lf 3178773) (lf 25840603766799) (lf 25840603766799)) (node (lf 33538393350157) (lf 9371765723749927010320) (lf 33538393350157) (lf 33538393350157)) (node (lf 140200551866543) (lf 7822284280641524072506) (lf 140200551866543) (lf 140200551866543)) (node (lf 7852597349) (lf 7010528450110397169700) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 131404458746023) (lf 102265856147496) (lf 131404458746023) (lf 131404458746023)) (node (lf 57729259986953) (lf 6493992579054663139336) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 7231916403891613597738) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 1204359) (lf 1135041812513849524) (lf 1062977062656868412) (lf 1204359)) (node (lf 1368227) (lf 3441021) (lf 1368227) (lf 1368227)) (node (lf 134702322573477) (lf 138552693194836) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632900) (lf 8560027917512914272268) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 92919001325701) (lf 141304358887615) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289447) (lf 1144052856904466556) (lf 128104984289447) (lf 128104984289447)) (node (lf 68723570860085) (lf 7822320299542938452008) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056347) (lf 792711605111881742) (lf 2056347) (lf 2056347))) (node (node (lf 113811198713999) (lf 3227941) (lf 113811198713999) (lf 113811198713999)) (node (lf 130304007577741) (lf 9372080975723843518480) (lf 130304007577741) (lf 130304007577741)) (node (lf 4362592305) (lf 954868682172563520) (lf 4362592305) (lf 4362592305)) (node (lf 16443547845) (lf 9445534696641506197540) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108257235077) (lf 3391821) (lf 117108257235077) (lf 117108257235077)) (node (lf 91880723694654925561987088) (lf 113261241024556) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 972888033719779464) (lf 765686707470549000) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104127590573) (lf 9002866885365735079978) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 2483200005) (lf 113643749955258445950943320) (lf 1098986069003206724) (lf 2483200005)) (node (lf 99517145063557) (lf 13087522846) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292327) (lf 6862972508620426952734) (lf 12819292327) (lf 12819292327)) (node (lf 778329) (lf 9002776796880513089548) (lf 778329) (lf 778329))) (node (node (lf 2885804043) (lf 17249067201) (lf 2885804043) (lf 2885804043)) (node (lf 32438747504683) (lf 116557896908816) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738356211759) (lf 7527082325669036064814) (lf 35738356211759) (lf 35738356211759)) (node (lf 17181671640) (lf 9002749779680795328532) (lf 17181671640) (lf 17181671640))) (node (node (lf 1140973581) (lf 3326251) (lf 1140973581) (lf 1140973581)) (node (lf 61027123601455) (lf 6198817661073102192664) (lf 61027123601455) (lf 61027123601455)) (node (lf 1613893) (lf 116010288382000) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1062939679261327396) (lf 15503777959) (lf 15503777959))) (node (node (lf 12282175639) (lf 3359063) (lf 12282175639) (lf 12282175639)) (node (lf 11879686313) (lf 100067638165556) (lf 11879686313) (lf 11879686313)) (node (lf 59928820162573) (lf 855758700152324104) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407143362735) (lf 1044931877553012784) (lf 131407143362735) (lf 131407143362735)))) (node (node (node (lf 2617319431) (lf 17114816747) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 983075) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12148088985) (lf 7822284265248361283614) (lf 12148088985) (lf 12148088985)) (node (lf 2023575) (lf 1071933684510588940) (lf 2023575) (lf 2023575))) (node (node (lf 9887797121270329483268) (lf 3547567) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8633913990596238000266) (lf 7822176171160722800656) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 96111964126363120197550110) (lf 9372080992216517935150) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1925349) (lf 1098959680723976212) (lf 1925349) (lf 1925349))) (node (node (lf 5435957257) (lf 3408183) (lf 5435957257) (lf 5435957257)) (node (lf 105015240155307) (lf 95668115193886) (lf 105015240155307) (lf 105015240155307)) (node (lf 8412670172895966150788) (lf 630578719991365640) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 855775192826740774) (lf 1925227) (lf 1925227))) (node (node (lf 972861642219094152) (lf 3211625) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 102816619602099) (lf 138550679928886) (lf 102816619602099) (lf 102816619602099)) (node (lf 1695823) (lf 1062924286098538504) (lf 1695823) (lf 1695823)) (node (lf 140753462198448) (lf 1062946276331094064) (lf 140753462198448) (lf 140753462198448))))) (node (node (node (node (lf 155655) (lf 112434676557187077582389300) (lf 1098982770468175932) (lf 155655)) (node (lf 104464276177038) (lf 3375481) (lf 104464276177038) (lf 104464276177038)) (node (lf 64324987412517) (lf 13422755912) (lf 64324987412517) (lf 64324987412517)) (node (lf 1513254010252525640) (lf 6272559594774731063308) (lf 1513254010252525640) (lf 1513254010252525640))) (node (node (lf 79791760605869319544422404) (lf 1153060609606975708) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 900827140743299136) (lf 57727649128485) (lf 57727649128485)) (node (lf 102816351084699) (lf 7822230227550390878248) (lf 102816351084699) (lf 102816351084699)) (node (lf 614427) (lf 8781713105571002810380) (lf 614427) (lf 614427))) (node (node (lf 81604190059559036492267526) (lf 3375385) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 59927477723173) (lf 864770301345923088) (lf 59927477723173) (lf 59927477723173)) (node (lf 140200551833759) (lf 7527172407557188288576) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315693637) (lf 8781415881189735350308) (lf 7315693637) (lf 7315693637))) (node (node (lf 7748434236364146507923) (lf 3522881) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781442908838841073806) (lf 113260972589096) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 57729796874249) (lf 8560027915313891016712) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429788191944442740780) (lf 9002803834970951778346) (lf 13429788191944442740780) (lf 13429788191944442740780)))) (node (node (node (lf 1597579) (lf 2023543) (lf 1071986461069115452) (lf 1597579)) (node (lf 29140078370853) (lf 3383707) (lf 29140078370853) (lf 29140078370853)) (node (lf 134702322458773) (lf 139654889193596) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 9445471633052583362572) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 110511187435657) (lf 1153061709118554302) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879653541) (lf 684626316250775568) (lf 11879653541) (lf 11879653541)) (node (lf 68723839311917) (lf 6641611587432091074604) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389369941) (lf 882783596854083598) (lf 8389369941) (lf 8389369941))) (node (node (lf 96217938911367) (lf 3162407) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062946280693907596) (lf 95667712540696) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 70922862567473) (lf 116007604191240) (lf 70922862567473) (lf 70922862567473)) (node (lf 1892455) (lf 1044925280483246116) (lf 1892455) (lf 1892455))) (node (node (lf 954846693886673028) (lf 3408207) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11215908654132681310224) (lf 139649520484396) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1663051) (lf 8707628889501600137224) (lf 1663051) (lf 1663051)) (node (lf 69826438094895) (lf 1044928579018293290) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 10000343173) (lf 13872528070710259417176) (lf 9445795923012080205892) (lf 10000343173)) (node (lf 125906229502117) (lf 12215148598) (lf 125906229502117) (lf 125906229502117)) (node (lf 16577388711) (lf 9371729702649489375262) (lf 16577388711) (lf 16577388711)) (node (lf 679959) (lf 7231916387398939181068) (lf 679959) (lf 679959))) (node (node (lf 13624254603) (lf 17249050817) (lf 13624254603) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 6420178585559972954128) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 69823350956079) (lf 9371783754641110941742) (lf 69823350956079) (lf 69823350956079)) (node (lf 2097368) (lf 792714902304587796) (lf 2097368) (lf 2097368))) (node (node (lf 26939175854089) (lf 3211569) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026049810471) (lf 9297933715856727310360) (lf 61026049810471) (lf 61026049810471)) (node (lf 97926681115941660810297348) (lf 129756532932668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738633) (lf 9003074047650059616292) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12282224791) (lf 3359067) (lf 12282224791) (lf 12282224791)) (node (lf 12953460905) (lf 112162266251316) (lf 12953460905) (lf 12953460905)) (node (lf 130305886871749) (lf 1062924286098374664) (lf 130305886871749) (lf 130305886871749)) (node (lf 17248936173) (lf 1153018270220517424) (lf 17248936173) (lf 17248936173)))) (node (node (node (lf 11208302727) (lf 2072701) (lf 11208302727) (lf 11208302727)) (node (lf 127005875314855) (lf 16912449571) (lf 127005875314855) (lf 127005875314855)) (node (lf 100067639099544) (lf 9371846796239801221150) (lf 100067639099544) (lf 100067639099544)) (node (lf 8120901717) (lf 8560145011103226118156) (lf 8120901717) (lf 8120901717))) (node (node (lf 95117487743109) (lf 3293449) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538393350187) (lf 7527046280379342618640) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115691405471) (lf 9298023803242437673012) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925351) (lf 9003056024455457079316) (lf 1925351) (lf 1925351))) (node (node (lf 79724190736521) (lf 3522871) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524477583) (lf 105563719991326) (lf 97318524477583) (lf 97318524477583)) (node (lf 6912860231) (lf 6493893499862860808200) (lf 6912860231) (lf 6912860231)) (node (lf 16040960235) (lf 1062940778772791334) (lf 16040960235) (lf 16040960235))) (node (node (lf 3959644171) (lf 3244397) (lf 3959644171) (lf 3959644171)) (node (lf 133603213615283) (lf 112162668904506) (lf 133603213615283) (lf 133603213615283)) (node (lf 100948774286038799349235726) (lf 8707908112678497615880) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679219) (lf 9445777897618454413360) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 548883) (lf 139104664576181) (lf 1062957271447273532) (lf 548883)) (node (lf 4362330129) (lf 3473785) (lf 4362330129) (lf 4362330129)) (node (lf 64325524299797) (lf 13691191372) (lf 64325524299797) (lf 64325524299797)) (node (lf 1513254010118275088) (lf 8707529812508821061644) (lf 1513254010118275088) (lf 1513254010118275088))) (node (node (lf 92918464454791) (lf 2089087) (lf 92918464454791) (lf 92918464454791)) (node (lf 10920940892388331929608) (lf 1135014321366990912) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1126004372998078618) (lf 9371783751342576058408) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810635) (lf 738668408241160206) (lf 1810635) (lf 1810635))) (node (node (lf 87420906365067) (lf 3408159) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390292645) (lf 7822320286348798918672) (lf 97318390292645) (lf 97318390292645)) (node (lf 9371810785588751548574) (lf 9298059838636526469184) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6778560549) (lf 792723699739787300) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801155093) (lf 3227973) (lf 46732801155093) (lf 46732801155093)) (node (lf 26941189365801) (lf 139649252048936) (lf 26941189365801) (lf 26941189365801)) (node (lf 99135754527527676485877768) (lf 6494001586253917896712) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104127639725) (lf 882798990016872490) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 1089541) (lf 17114783987) (lf 1153055653616320572) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 3506559) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11437260579116744491030) (lf 6862945487022662680606) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 134705007206549) (lf 6494019602851450667020) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 7379382255801213173892) (lf 70927023841401) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637749925) (lf 95667175669776) (lf 15637749925) (lf 15637749925)) (node (lf 11658900736126696767532) (lf 9371729710346070769708) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2072797) (lf 1071934784022216718) (lf 2072797) (lf 2072797))) (node (node (lf 6420178585566483398790) (lf 3309863) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189349415) (lf 105563317338136) (lf 26941189349415) (lf 26941189349415)) (node (lf 12953575601) (lf 1062965519932293132) (lf 12953575601) (lf 12953575601)) (node (lf 16040927463) (lf 1153011673150750756) (lf 16040927463) (lf 16040927463))) (node (node (lf 954862087250813060) (lf 3211601) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 97318524526737) (lf 105564793733166) (lf 97318524526737) (lf 97318524526737)) (node (lf 13758980235) (lf 792708306576998408) (lf 13758980235) (lf 13758980235)) (node (lf 16040943823) (lf 9003074050948594499626) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 11074117765) (lf 8389615675) (lf 1153055653616320592) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 12886237248) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953510069) (lf 6863008537417445982238) (lf 12953510069) (lf 12953510069)) (node (lf 1777863) (lf 9002803818478277361676) (lf 1777863) (lf 1777863))) (node (node (lf 13624500363) (lf 3219847) (lf 13624500363) (lf 13624500363)) (node (lf 129204361732267) (lf 711647914015047696) (lf 129204361732267) (lf 129204361732267)) (node (lf 69823216705591) (lf 9298023799943902789678) (lf 69823216705591) (lf 69823216705591)) (node (lf 827459) (lf 801722101559345172) (lf 827459) (lf 827459))) (node (node (lf 44533509398543) (lf 3162419) (lf 44533509398543) (lf 44533509398543)) (node (lf 34637770711055) (lf 9298023787849274884120) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713432342661) (lf 134148203896912) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282128667113555558440) (lf 765703200144965670) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1677910025) (lf 3514795) (lf 1677910025) (lf 1677910025)) (node (lf 1466419) (lf 139650057355316) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 7231979435594699227144) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248936113) (lf 8707718983484380266544) (lf 17248936113) (lf 17248936113)))) (node (node (node (lf 13355835527) (lf 68727329366077) (lf 13355835527) (lf 13355835527)) (node (lf 8486322024707362447522) (lf 17046986878) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 34638710399027) (lf 954849990474891294) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901657) (lf 8560172032700990390284) (lf 8120901657) (lf 8120901657))) (node (node (lf 774698310208405636) (lf 3244301) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 24741897609229) (lf 7084333429808762830864) (lf 24741897609229) (lf 24741897609229)) (node (lf 140200686117047) (lf 9371783759039157452854) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990891) (lf 747687702123823140) (lf 1990891) (lf 1990891))) (node (node (lf 792713258540826760) (lf 3178813) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131403519221903) (lf 116558836432926) (lf 131403519221903) (lf 131403519221903)) (node (lf 13490512007) (lf 8707502788712033533960) (lf 13490512007) (lf 13490512007)) (node (lf 16846282987) (lf 1044926379995037734) (lf 16846282987) (lf 16846282987))) (node (node (lf 12550627475) (lf 3211631) (lf 12550627475) (lf 12550627475)) (node (lf 133602945163411) (lf 138550948364346) (lf 133602945163411) (lf 133602945163411)) (node (lf 113813078204559) (lf 9003074032256896827400) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 9445831940813982957616) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1204357) (lf 139104664330421) (lf 129749620490300) (lf 1204357)) (node (lf 319523) (lf 3219847) (lf 319523) (lf 319523)) (node (lf 12148170917) (lf 13825409102) (lf 12148170917) (lf 12148170917)) (node (lf 1990867) (lf 738667308729532428) (lf 1990867) (lf 1990867))) (node (node (lf 110512261111943) (lf 115457138711704186097745982) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919941079177) (lf 112163273244748) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738222026805) (lf 7822284270745919422504) (lf 35738222026805) (lf 35738222026805)) (node (lf 2056403) (lf 765690006005432334) (lf 2056403) (lf 2056403))) (node (node (lf 96216999387271) (lf 3522847) (lf 96216999387271) (lf 96216999387271)) (node (lf 130303739125925) (lf 9298086833846011674640) (lf 130303739125925) (lf 130303739125925)) (node (lf 1581121) (lf 9298077853035035983936) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 9445525689442251440164) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516071190675) (lf 3408201) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622097) (lf 102266124582956) (lf 35737416622097) (lf 35737416622097)) (node (lf 119310502109321) (lf 8707610875103090622472) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676909) (lf 1071950177185005610) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 4630585349) (lf 16577781943) (lf 1044939574134571070) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 13087408144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292339) (lf 9297933719155262193694) (lf 12819292339) (lf 12819292339)) (node (lf 9003002018649834406036) (lf 765688907835981836) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 7379454317793767399556) (lf 17249067261) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104984289417) (lf 105562780467216) (lf 128104984289417) (lf 128104984289417)) (node (lf 35738356244535) (lf 9371900847131911159852) (lf 35738356244535) (lf 35738356244535)) (node (lf 778319) (lf 6493992585651732906004) (lf 778319) (lf 778319))) (node (node (lf 7600842271574581174406) (lf 3195179) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34637904994343) (lf 116558433779736) (lf 34637904994343) (lf 34637904994343)) (node (lf 565315) (lf 1098959680724262932) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 8560172045895129923620) (lf 16577847527) (lf 16577847527))) (node (node (lf 3691241495) (lf 3424597) (lf 3691241495) (lf 3691241495)) (node (lf 106114751783057) (lf 116559910174766) (lf 106114751783057) (lf 106114751783057)) (node (lf 1679437) (lf 9445525674049088651272) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 801737494722134064) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 13221798021) (lf 16980599027) (lf 13221798021) (lf 13221798021)) (node (lf 30239724216359) (lf 13691805772) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953510041) (lf 9371783745845017919518) (lf 12953510041) (lf 12953510041)) (node (lf 2023635) (lf 882782497342455820) (lf 2023635) (lf 2023635))) (node (node (lf 9887797105876965343236) (lf 3285391) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129205167022219) (lf 7084306408210998558736) (lf 129205167022219) (lf 129205167022219)) (node (lf 34638307647519) (lf 927837188803641390) (lf 34638307647519) (lf 34638307647519)) (node (lf 876611) (lf 855765297222090772) (lf 876611) (lf 876611))) (node (node (lf 3288473613) (lf 3309875) (lf 3288473613) (lf 3288473613)) (node (lf 91276186993368266130636814) (lf 1143997876692516888) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8412670172896167502018) (lf 6272523563778688778248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241481) (lf 8560081975002093977638) (lf 15638241481) (lf 15638241481))) (node (node (lf 10268893321) (lf 3260771) (lf 10268893321) (lf 10268893321)) (node (lf 92484965266054652776169490) (lf 112162400469046) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 990904631520952460) (lf 882780299124572168) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17248886961) (lf 8707746005082144538672) (lf 17248886961) (lf 17248886961)))) (node (node (node (lf 1122313) (lf 114852675792889672121417788) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 918828887084204067) (lf 1384489) (lf 1384489)) (node (lf 34638576115755) (lf 6641611585233067819048) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777865) (lf 1062926485121794060) (lf 1777865) (lf 1777865))) (node (node (lf 918828891447050372) (lf 3211535) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926403964941) (lf 9371729694952907980816) (lf 59926403964941) (lf 59926403964941)) (node (lf 105015911309487) (lf 9371900852629469298742) (lf 105015911309487) (lf 105015911309487)) (node (lf 1990819) (lf 8781397866791225835556) (lf 1990819) (lf 1990819))) (node (node (lf 96766755192968) (lf 3326269) (lf 96766755192968) (lf 96766755192968)) (node (lf 105015105904783) (lf 94569274638376) (lf 105015105904783) (lf 105015105904783)) (node (lf 1646665) (lf 666607517010395144) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 8781695105466144456742) (lf 15772246187) (lf 15772246187))) (node (node (lf 4228112407) (lf 3309935) (lf 4228112407) (lf 4228112407)) (node (lf 8929043885775664726162) (lf 113262583201856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 113813011087502) (lf 6124958620587021942796) (lf 113813011087502) (lf 113813011087502)) (node (lf 66528306159701) (lf 1153019369732145202) (lf 66528306159701) (lf 66528306159701)))))) (node (node (node (node (node (lf 155653) (lf 66528305913909) (lf 1044939574134423612) (lf 155653)) (node (lf 87421510402190) (lf 3277173) (lf 87421510402190) (lf 87421510402190)) (node (lf 33538661834773) (lf 112163608428616) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523155985) (lf 8559928838321111941132) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 40134926082057) (lf 141304224719069) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128487) (lf 1135014320159031342) (lf 57727649128487) (lf 57727649128487)) (node (lf 138001528610995) (lf 9371729708147047514152) (lf 138001528610995) (lf 138001528610995)) (node (lf 761883) (lf 8781695091172493295628) (lf 761883) (lf 761883))) (node (node (lf 43432789811215) (lf 3227925) (lf 43432789811215) (lf 43432789811215)) (node (lf 59927477755949) (lf 7084387473004291375120) (lf 59927477755949) (lf 59927477755949)) (node (lf 140200551866527) (lf 864793391090106426) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047258181) (lf 765702101975515172) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013707411) (lf 3375425) (lf 12013707411) (lf 12013707411)) (node (lf 131403384938639) (lf 105564391079976) (lf 131403384938639) (lf 131403384938639)) (node (lf 57729796874309) (lf 738665109706276872) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429788191944845590572) (lf 792726998274670634) (lf 13429788191944845590572) (lf 13429788191944845590572)))) (node (node (node (lf 1597575) (lf 1103514964915290292) (lf 1071984262045827132) (lf 1597575)) (node (lf 1400995) (lf 3506557) (lf 1400995) (lf 1400995)) (node (lf 12148056213) (lf 139652204838996) (lf 12148056213) (lf 12148056213)) (node (lf 102762089264516544363790356) (lf 8707601870102859120652) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 110511187370117) (lf 140204578824383) (lf 110511187370117) (lf 110511187370117)) (node (lf 11342766217) (lf 83572547584016) (lf 11342766217) (lf 11342766217)) (node (lf 68723570860077) (lf 900812292504485928) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126020867216195738) (lf 9002803819577788989454) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 96217938911371) (lf 3260709) (lf 96217938911371) (lf 96217938911371)) (node (lf 130303739076749) (lf 86871619387416) (lf 130303739076749) (lf 130303739076749)) (node (lf 70922862583857) (lf 9298113881832055013440) (lf 70922862583857) (lf 70922862583857)) (node (lf 16443547813) (lf 855774093315112996) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136316053) (lf 3440973) (lf 117110136316053) (lf 117110136316053)) (node (lf 11215908654132681343016) (lf 116559775957036) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1044945627757707400) (lf 7231889363602151653384) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127393965) (lf 882798990822244394) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 4630683653) (lf 13872528070710259515496) (lf 1153029265336959044) (lf 4630683653)) (node (lf 125906229469349) (lf 11275624488) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292311) (lf 7084333437505344225310) (lf 12819292311) (lf 12819292311)) (node (lf 974937) (lf 9445498654650347634700) (lf 974937) (lf 974937))) (node (node (lf 9597722763) (lf 17249067201) (lf 9597722763) (lf 9597722763)) (node (lf 90067113590792198824411146) (lf 9664659472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 35738356211743) (lf 9297969756748374245422) (lf 35738356211743) (lf 35738356211743)) (node (lf 1802456) (lf 9445471637450629873684) (lf 1802456) (lf 1802456))) (node (node (lf 26939175854093) (lf 3457325) (lf 26939175854093) (lf 26939175854093)) (node (lf 61026184060943) (lf 7822176175558769311768) (lf 61026184060943) (lf 61026184060943)) (node (lf 46734412161093) (lf 1062965522348212272) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 8707908128071660404772) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671546515) (lf 3408215) (lf 10671546515) (lf 10671546515)) (node (lf 106114751766673) (lf 102266661453876) (lf 106114751766673) (lf 106114751766673)) (node (lf 59928551661581) (lf 882780298319200264) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773255855) (lf 1062946276330930224) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 2617368583) (lf 17114816699) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120685952352403462) (lf 1335416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953395353) (lf 864777997927317534) (lf 12953395353) (lf 12953395353)) (node (lf 1108004269683425430) (lf 1098955282677465100) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 95117487743115) (lf 3178761) (lf 95117487743115) (lf 95117487743115)) (node (lf 8633913991695749628042) (lf 756683910288834576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 96114251527134608856891438) (lf 7379562419573154644020) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1990885) (lf 1153002877057728532) (lf 1990885) (lf 1990885))) (node (node (lf 44533509398537) (lf 3424567) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318524510351) (lf 98966650126366) (lf 97318524510351) (lf 97318524510351)) (node (lf 1630279) (lf 8559919828922833928200) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 882796790993616934) (lf 7449976939) (lf 7449976939))) (node (node (lf 1269787) (lf 3309929) (lf 1269787) (lf 1269787)) (node (lf 100617462112403) (lf 139650191573046) (lf 100617462112403) (lf 100617462112403)) (node (lf 61028331806735) (lf 1071931485487497224) (lf 61028331806735) (lf 61028331806735)) (node (lf 140753462165680) (lf 1098975073886928944) (lf 140753462165680) (lf 140753462165680))))) (node (node (node (node (lf 548871) (lf 112434676543674628493180980) (lf 1153025966801928252) (lf 548871)) (node (lf 855771350710796430) (lf 3408249) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 64324987412501) (lf 138551887888456) (lf 64324987412501) (lf 64324987412501)) (node (lf 12396576851988690042896) (lf 6493920523659648335884) (lf 12396576851988690042896) (lf 12396576851988690042896))) (node (node (lf 79791760605869320014209030) (lf 1153060609606910172) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 918841539252813888) (lf 57727112224777) (lf 57727112224777)) (node (lf 138001260109995) (lf 9297969753449839362088) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007643) (lf 9003074034455920082956) (lf 1007643) (lf 1007643))) (node (node (lf 81605370723237347941498886) (lf 3408153) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 59926403915789) (lf 9298023783451228373008) (lf 59926403915789) (lf 59926403915789)) (node (lf 140200551768223) (lf 7600959383852160712768) (lf 140200551768223) (lf 140200551768223)) (node (lf 7315693605) (lf 9445498667844487168036) (lf 7315693605) (lf 7315693605))) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651726) (lf 116559507521576) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 99135754527527676485877828) (lf 8707601867903835865096) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16980484331) (lf 9445525692740786323498) (lf 16980484331) (lf 16980484331)))) (node (node (node (lf 1335443) (lf 8523817079) (lf 1099008059235991612) (lf 1335443)) (node (lf 24741763391493) (lf 3408255) (lf 24741763391493) (lf 24741763391493)) (node (lf 1098977826827436180) (lf 6420223629252828135454) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704738771093) (lf 747674507984289804) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 110512261177481) (lf 1153061708850118846) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318121808009) (lf 86871082516496) (lf 97318121808009) (lf 97318121808009)) (node (lf 68723570810925) (lf 7084333445201925619756) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389369933) (lf 78070694772750) (lf 8389369933) (lf 8389369933))) (node (node (lf 113810124955783) (lf 3211559) (lf 113810124955783) (lf 113810124955783)) (node (lf 1062944631225090188) (lf 98966247473176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8657575997) (lf 1098953083654397960) (lf 8657575997) (lf 8657575997)) (node (lf 7449944167) (lf 1062939679261163556) (lf 7449944167) (lf 7449944167))) (node (node (lf 954862087250813074) (lf 3440975) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11215908654132547092496) (lf 98967723868206) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 5302231115) (lf 792708305234821128) (lf 5302231115) (lf 5302231115)) (node (lf 13503584176538450182190) (lf 1062942977796210730) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 11074084997) (lf 13872528070710125199448) (lf 9445831951809099235396) (lf 11074084997)) (node (lf 125906229436549) (lf 13087719478) (lf 125906229436549) (lf 125906229436549)) (node (lf 105015642841255) (lf 7822230222052832739358) (lf 105015642841255) (lf 105015642841255)) (node (lf 974871) (lf 792710505600253964) (lf 974871) (lf 974871))) (node (node (lf 11476787339) (lf 2105537) (lf 11476787339) (lf 11476787339)) (node (lf 90068884532267569981440010) (lf 6715326490739862650896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 69823350956063) (lf 7527136368864564609070) (lf 69823350956063) (lf 69823350956063)) (node (lf 843877) (lf 7010555462912068419604) (lf 843877) (lf 843877))) (node (node (lf 44531361898505) (lf 3244337) (lf 44531361898505) (lf 44531361898505)) (node (lf 34637770743823) (lf 9371720692151699734552) (lf 34637770743823) (lf 34637770743823)) (node (lf 97926681115943859833552900) (lf 134154579509308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500509225) (lf 9445795905419894161444) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12282159239) (lf 3391835) (lf 12282159239) (lf 12282159239)) (node (lf 11879653521) (lf 116560312827956) (lf 11879653521) (lf 11879653521)) (node (lf 112713566560397) (lf 1071931485487333384) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960177) (lf 7231979457584931782704) (lf 16040960177) (lf 16040960177)))) (node (node (node (lf 13355786375) (lf 70926889558125) (lf 13355786375) (lf 13355786375)) (node (lf 100617059360903) (lf 16912769148) (lf 100617059360903) (lf 100617059360903)) (node (lf 105565331456152) (lf 927828392710619166) (lf 105565331456152) (lf 105565331456152)) (node (lf 5973385241) (lf 8707718963693170966540) (lf 5973385241) (lf 5973385241))) (node (node (lf 112709673787525) (lf 3326217) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131661) (lf 6641611572038928285712) (lf 26941055131661) (lf 26941055131661)) (node (lf 140200686117051) (lf 9298059832039456702516) (lf 140200686117051) (lf 140200686117051)) (node (lf 1990887) (lf 9445831925420820168724) (lf 1990887) (lf 1990887))) (node (node (lf 97316511015053) (lf 3391803) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403519221927) (lf 109961766567966) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302181895) (lf 639585917903945736) (lf 5302181895) (lf 5302181895)) (node (lf 16846266603) (lf 1153012772662378534) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671579283) (lf 3260781) (lf 10671579283) (lf 10671579283)) (node (lf 133602810945683) (lf 113262180548666) (lf 133602810945683) (lf 133602810945683)) (node (lf 100949364644900102929465358) (lf 8781695088973470040072) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 9003074054247129382960) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 77978150488493595035746308) (lf 134706483601589) (lf 1098986069003108412) (lf 77978150488493595035746308)) (node (lf 4362280977) (lf 3506553) (lf 4362280977) (lf 4362280977)) (node (lf 64324987297813) (lf 138552156323916) (lf 64324987297813) (lf 64324987297813)) (node (lf 696403) (lf 6125057699778824273932) (lf 696403) (lf 696403))) (node (node (lf 110510650499207) (lf 70927023726655) (lf 110510650499207) (lf 110510650499207)) (node (lf 10920940892388331913224) (lf 1144021520621748288) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1126004372998013082) (lf 7379562412976084877352) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056413) (lf 8707601871202370748430) (lf 2056413) (lf 2056413))) (node (node (lf 96216999387275) (lf 3440927) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318390292621) (lf 900799098364952592) (lf 97318390292621) (lf 97318390292621)) (node (lf 9371810785588751483038) (lf 9371846814931498893376) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15906709733) (lf 8560081973902582349860) (lf 15906709733) (lf 15906709733))) (node (node (lf 10182836929063844724740) (lf 3260741) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737416622125) (lf 95669054717996) (lf 35737416622125) (lf 35737416622125)) (node (lf 128106595147973) (lf 747672308961034248) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307900154029) (lf 93463857561642) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 872488965) (lf 16577880247) (lf 882809985938522174) (lf 872488965)) (node (lf 88255274414894044227608610) (lf 3539327) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11437512784544503578662) (lf 9371702681051725103134) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134704470204565) (lf 765688906493804556) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 7379454313395251101828) (lf 70927023841345) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 98965710602256) (lf 128104447385737) (lf 128104447385737)) (node (lf 11658900734477227950124) (lf 7527082324569524437036) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 14832804045) (lf 1152999578522845198) (lf 14832804045) (lf 14832804045))) (node (node (lf 7600770206283894702214) (lf 3326247) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637904994347) (lf 109961363914776) (lf 34637904994347) (lf 34637904994347)) (node (lf 17248559295) (lf 1098955282677653516) (lf 17248559295) (lf 17248559295)) (node (lf 16577798375) (lf 8707718976887310499876) (lf 16577798375) (lf 16577798375))) (node (node (lf 1237015) (lf 3342673) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 109962840309806) (lf 11879702701) (lf 11879702701)) (node (lf 15772278987) (lf 8560081958509419560968) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 9445795908718429044778) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 13221601413) (lf 8523833451) (lf 9445831971600308535400) (lf 13221601413)) (node (lf 8412526037914533249156) (lf 13087801408) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12282405033) (lf 7084369466302363254814) (lf 12282405033) (lf 12282405033)) (node (lf 2023641) (lf 9445525676248111906828) (lf 2023641) (lf 2023641))) (node (node (lf 1155085) (lf 3227907) (lf 1155085) (lf 1155085)) (node (lf 102815948431499) (lf 9297870661063897497616) (lf 102815948431499) (lf 102815948431499)) (node (lf 34638576082975) (lf 9371810776238875213870) (lf 34638576082975) (lf 34638576082975)) (node (lf 876647) (lf 7010564470111323176980) (lf 876647) (lf 876647))) (node (node (lf 1140957193) (lf 3195187) (lf 1140957193) (lf 1140957193)) (node (lf 61027123585063) (lf 7822320290746845429784) (lf 61027123585063) (lf 61027123585063)) (node (lf 125908377215173) (lf 140746078969936) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751456828358694338600) (lf 792724797909237798) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1677893641) (lf 3162467) (lf 1677893641) (lf 1677893641)) (node (lf 32439284441139) (lf 102266795671606) (lf 32439284441139) (lf 32439284441139)) (node (lf 130305886822541) (lf 855758701360300040) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248919785) (lf 9002866888664269963312) (lf 17248919785) (lf 17248919785)))) (node (node (node (lf 11208417415) (lf 114852675792889672658419804) (lf 11208417415) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 17047249022) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 34638710399019) (lf 9298113863140357341214) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777877) (lf 8707745985290935238668) (lf 1777877) (lf 1777877))) (node (node (lf 918813498284261508) (lf 3260685) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59926403964965) (lf 7600842263873569800208) (lf 59926403964965) (lf 59926403964965)) (node (lf 106115691307167) (lf 7527136373262611120182) (lf 106115691307167) (lf 106115691307167)) (node (lf 1925315) (lf 747687703466000420) (lf 1925315) (lf 1925315))) (node (node (lf 79724123619464) (lf 3195197) (lf 79724123619464) (lf 79724123619464)) (node (lf 105015105904807) (lf 10604183582) (lf 105015105904807) (lf 105015105904807)) (node (lf 15503843527) (lf 9002650693891923230728) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 1062940778772955174) (lf 16040943819) (lf 16040943819))) (node (node (lf 12550627467) (lf 3244399) (lf 12550627467) (lf 12550627467)) (node (lf 133603213598867) (lf 139650460008506) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405532717199) (lf 9445795890026731372552) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 855781789896507442) (lf 16846315699) (lf 16846315699))))) (node (node (node (node (lf 1335429) (lf 134705544077493) (lf 130849266335804) (lf 1335429)) (node (lf 352291) (lf 3375485) (lf 352291) (lf 352291)) (node (lf 12148170901) (lf 138552290541646) (lf 12148170901) (lf 12148170901)) (node (lf 1728659) (lf 7010501415318493364236) (lf 1728659) (lf 1728659))) (node (node (lf 84122371432581) (lf 115457138711701987074490430) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402149) (lf 1144026468625399884) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738222026797) (lf 9298023796645367906344) (lf 35738222026797) (lf 35738222026797)) (node (lf 1728667) (lf 8707628892800135020558) (lf 1728667) (lf 1728667))) (node (node (lf 113809185431687) (lf 3277089) (lf 113809185431687) (lf 113809185431687)) (node (lf 130303739125901) (lf 954842293893496848) (lf 130303739125901) (lf 130303739125901)) (node (lf 35738356260913) (lf 9371864829330008408128) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443613413) (lf 801730897652367396) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108257235091) (lf 3424585) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416605737) (lf 105564659515436) (lf 35737416605737) (lf 35737416605737)) (node (lf 128106595131529) (lf 8781397851398063046664) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484301) (lf 1098971775351881770) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 1409392645) (lf 1144050111280365750) (lf 1098982770468323390) (lf 1409392645)) (node (lf 99517413531813) (lf 774698305241579536) (lf 99517413531813) (lf 99517413531813)) (node (lf 12282388647) (lf 9371720695450234617886) (lf 12282388647) (lf 12282388647)) (node (lf 9002984002601856041108) (lf 8560054939110678544396) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 1138699) (lf 17249067261) (lf 1138699) (lf 1138699)) (node (lf 15637749897) (lf 109960827043856) (lf 15637749897) (lf 15637749897)) (node (lf 35738356244527) (lf 1135001672419835948) (lf 35738356244527) (lf 35738356244527)) (node (lf 1040479) (lf 6567779561946705330196) (lf 1040479) (lf 1040479))) (node (node (lf 7600842271574514024582) (lf 3244331) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941189316623) (lf 10201530392) (lf 26941189316623) (lf 26941189316623)) (node (lf 1614019) (lf 950356289404665892) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 8707745998485074772004) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268893331) (lf 3473749) (lf 10268893331) (lf 10268893331)) (node (lf 12953460911) (lf 11677925422) (lf 12953460911) (lf 12953460911)) (node (lf 59928551710789) (lf 801715504489578504) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718415) (lf 855780690384879664) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 7231862348606289805445) (lf 16980599019) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88858040197222780681601030) (lf 13826023502) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12282306713) (lf 7379562407478526738462) (lf 12282306713) (lf 12282306713)) (node (lf 1728663) (lf 76971183144972) (lf 1728663) (lf 1728663))) (node (node (lf 81000834017446539126980612) (lf 3293443) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6862972516324592599178) (lf 7379454313390888255504) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 69823216672815) (lf 9298086850338686091310) (lf 69823216672815) (lf 69823216672815)) (node (lf 942147) (lf 81369229656084) (lf 942147) (lf 942147))) (node (node (lf 5435957261) (lf 3424565) (lf 5435957261) (lf 5435957261)) (node (lf 91277957943850287122169870) (lf 9372080980121890029592) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7822338331541218279556) (lf 6493884492663606050824) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241449) (lf 8707655927592038826022) (lf 15638241449) (lf 15638241449))) (node (node (lf 10268876937) (lf 3309923) (lf 10268876937) (lf 10268876937)) (node (lf 92487031319406406334308386) (lf 113261912113206) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1062962225558880396) (lf 8560172030501967134728) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140753462198504) (lf 9002893910262034235440) (lf 140753462198504) (lf 140753462198504)))) (node (node (node (lf 22541129293831) (lf 114852565098911132447113276) (lf 22541129293831) (lf 22541129293831)) (node (lf 26940786663461) (lf 918828892922937388) (lf 26940786663461) (lf 26940786663461)) (node (lf 94905178124558541550665754) (lf 6715398561528040243240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777817) (lf 1071933684510752780) (lf 1777817) (lf 1777817))) (node (node (lf 918828891648401540) (lf 3293455) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538393350181) (lf 7084360451406527102992) (lf 33538393350181) (lf 33538393350181)) (node (lf 105015911309471) (lf 9372080996614564446262) (lf 105015911309471) (lf 105015911309471)) (node (lf 8929278100447367282850) (lf 9445480653445977653284) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96766755176584) (lf 3162431) (lf 96766755176584) (lf 96766755176584)) (node (lf 131404458746027) (lf 95668786282536) (lf 131404458746027) (lf 131404458746027)) (node (lf 57729259987013) (lf 9002677715489687502856) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 9445831935316424818726) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 4228112399) (lf 3342703) (lf 4228112399) (lf 4228112399)) (node (lf 8929061900174174208146) (lf 116561118134336) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 130855776895118) (lf 6272532573176966791180) (lf 130855776895118) (lf 130855776895118)) (node (lf 68727329415253) (lf 8707718984583891894322) (lf 68727329415253) (lf 68727329415253)))))) (node (node (node (node (node (lf 548869) (lf 68727329300565) (lf 1062953972912341052) (lf 548869)) (node (lf 104464276209814) (lf 3309941) (lf 104464276209814) (lf 104464276209814)) (node (lf 64325524299827) (lf 113263120072776) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535523123217) (lf 8707502790911056789516) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 79790579942186610048679940) (lf 139104664527069) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 918841538447507508) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911211163) (lf 6862999535715749363752) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007699) (lf 9003056020057410568204) (lf 1007699) (lf 1007699))) (node (node (lf 43433863553039) (lf 3277077) (lf 43433863553039) (lf 43433863553039)) (node (lf 59926672416781) (lf 9371783738148436525072) (lf 59926672416781) (lf 59926672416781)) (node (lf 105015642808479) (lf 9371810782835944980538) (lf 105015642808479) (lf 105015642808479)) (node (lf 7047258149) (lf 8560054952304818077732) (lf 7047258149) (lf 7047258149))) (node (node (lf 12013723795) (lf 3440961) (lf 12013723795) (lf 12013723795)) (node (lf 131404458745999) (lf 109962437656616) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535120437257) (lf 7231862342004387381256) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429720636300764741676) (lf 8560081977201117233194) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1204363) (lf 9298262528114529304756) (lf 1099005860212703292) (lf 1204363)) (node (lf 1466531) (lf 3539325) (lf 1466531) (lf 1466531)) (node (lf 16443154597) (lf 16912449656) (lf 16443154597) (lf 16443154597)) (node (lf 102762974726248130400632852) (lf 8781388846397831544844) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 110512261111941) (lf 1153061709118619886) (lf 110512261111941) (lf 110512261111941)) (node (lf 15637749927) (lf 6198790635077291409424) (lf 15637749927) (lf 15637749927)) (node (lf 35738221977645) (lf 9371846801737359360040) (lf 35738221977645) (lf 35738221977645)) (node (lf 1810525) (lf 9445525677347623534606) (lf 1810525) (lf 1810525))) (node (node (lf 113810124955787) (lf 3309861) (lf 113810124955787) (lf 113810124955787)) (node (lf 792728653582860428) (lf 92369177608216) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8657575999) (lf 1135012667536113728) (lf 8657575999) (lf 8657575999)) (node (lf 15369543845) (lf 882795691481989156) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136283269) (lf 3457357) (lf 117110136283269) (lf 117110136283269)) (node (lf 11215841098488869093392) (lf 11543707692) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1044953874296258696) (lf 765686708812726280) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9298226494919463764140) (lf 8560172049193664806954) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 4630814725) (lf 13872528070710259515480) (lf 8707908145663846449220) (lf 4630814725)) (node (lf 125905424130181) (lf 13087604776) (lf 125905424130181) (lf 125905424130181)) (node (lf 16577454263) (lf 783713204634501150) (lf 16577454263) (lf 16577454263)) (node (lf 729111) (lf 792710504258076684) (lf 729111) (lf 729111))) (node (node (lf 10403029131) (lf 2105597) (lf 10403029131) (lf 10403029131)) (node (lf 90068884532267570048622626) (lf 138548129792016) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 69823350956087) (lf 6863008546213539004462) (lf 69823350956087) (lf 69823350956087)) (node (lf 17181671640) (lf 6494019607249497178132) (lf 17181671640) (lf 17181671640))) (node (node (lf 44531361898509) (lf 3457327) (lf 44531361898509) (lf 44531361898509)) (node (lf 34637770743847) (lf 756688308335345688) (lf 34637770743847) (lf 34637770743847)) (node (lf 46734412128261) (lf 1098975073886953520) (lf 46734412128261) (lf 46734412128261)) (node (lf 1908841) (lf 8781695104366632828964) (lf 1908841) (lf 1908841))) (node (node (lf 12282159251) (lf 3424599) (lf 12282159251) (lf 12282159251)) (node (lf 12953460909) (lf 105565196386356) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939109294114947140) (lf 74772159889416) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9372022478413690945710) (lf 1071953475719888944) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 9597689991) (lf 16846315707) (lf 9597689991) (lf 9597689991)) (node (lf 100617059377319) (lf 983107) (lf 100617059377319) (lf 100617059377319)) (node (lf 105565331554472) (lf 9298023791147809767454) (lf 105565331554472) (lf 105565331554472)) (node (lf 1777753) (lf 1152998479011217420) (lf 1777753) (lf 1777753))) (node (node (lf 112709673787531) (lf 3211529) (lf 112709673787531) (lf 112709673787531)) (node (lf 1417261) (lf 9371702673355143708688) (lf 1417261) (lf 1417261)) (node (lf 106115691405495) (lf 7822284277342989189172) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876163) (lf 9002893894868871446548) (lf 1876163) (lf 1876163))) (node (node (lf 5436219409) (lf 3473719) (lf 5436219409) (lf 5436219409)) (node (lf 131403519221931) (lf 100066161770526) (lf 131403519221931) (lf 131403519221931)) (node (lf 5302198343) (lf 9445363544462503018504) (lf 5302198343) (lf 5302198343)) (node (lf 7315742763) (lf 91264834306086) (lf 7315742763) (lf 7315742763))) (node (node (lf 3959676955) (lf 3342697) (lf 3959676955) (lf 3959676955)) (node (lf 133602945179827) (lf 105565599039546) (lf 133602945179827) (lf 133602945179827)) (node (lf 61028197556295) (lf 1098953083654373384) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753327947952) (lf 1153018270220681264) (lf 140753327947952) (lf 140753327947952))))) (node (node (node (node (lf 155659) (lf 112434676557187076642734132) (lf 107757508788284) (lf 155659)) (node (lf 2080579601) (lf 3424633) (lf 2080579601) (lf 2080579601)) (node (lf 33538661720085) (lf 139651399532616) (lf 33538661720085) (lf 33538661720085)) (node (lf 1513254010252525584) (lf 666609714691473420) (lf 1513254010252525584) (lf 1513254010252525584))) (node (node (lf 79791760605869320014209028) (lf 1139548161054703836) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128457) (lf 954870336271843392) (lf 57727649128457) (lf 57727649128457)) (node (lf 855786745484361882) (lf 9371765736944066543656) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608356753915930) (lf 9445795892225754628108) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 81605370723245044590043146) (lf 3424537) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 59927477723149) (lf 9371810759746200797200) (lf 59927477723149) (lf 59927477723149)) (node (lf 7084410014100092207262) (lf 7822320312737077985344) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7852564549) (lf 792723698397610020) (lf 7852564549) (lf 7852564549))) (node (node (lf 46732801122323) (lf 3178821) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715618958) (lf 11275272232) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 99135164195684672269221896) (lf 8781388844198808289288) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726093) (lf 8707664936990316838954) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 1597587) (lf 8121147447) (lf 1153051255569743932) (lf 1597587)) (node (lf 55528894308389) (lf 3441023) (lf 55528894308389) (lf 55528894308389)) (node (lf 1499191) (lf 6641584558137745408030) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 8560036924712169029644) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 110512261243017) (lf 1148555360443678910) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 92368640737296) (lf 128104984289445) (lf 128104984289445)) (node (lf 11658630518499585720364) (lf 7527055302971760164908) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1810645) (lf 1044913185855340558) (lf 1810645) (lf 1810645))) (node (node (lf 113811198697607) (lf 3227943) (lf 113811198697607) (lf 113811198697607)) (node (lf 1062946280693858444) (lf 100065759117336) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8657575985) (lf 950356287794053132) (lf 8657575985) (lf 8657575985)) (node (lf 7047274535) (lf 1071946878650122276) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230218758660702340) (lf 3457359) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318524526761) (lf 100067235512366) (lf 97318524526761) (lf 97318524526761)) (node (lf 13893214411) (lf 7010555456314998652936) (lf 13893214411) (lf 13893214411)) (node (lf 13503516619794991923246) (lf 8707908131370195288106) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 13221568645) (lf 2056315) (lf 1062977062656868432) (lf 13221568645)) (node (lf 6641602578041397330052) (lf 12483584058) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 135802505322663) (lf 810734802398773278) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038938879508502) (lf 8560081960708442816524) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 102816082665643) (lf 6862900443329807499280) (lf 102816082665643) (lf 102816082665643)) (node (lf 34638576148527) (lf 7600923345159537033262) (lf 34638576148527) (lf 34638576148527)) (node (lf 876645) (lf 8707655917696434176020) (lf 876645) (lf 876645))) (node (node (lf 3288473615) (lf 3260721) (lf 3288473615) (lf 3288473615)) (node (lf 61027123585067) (lf 7527136356769936703512) (lf 61027123585067) (lf 61027123585067)) (node (lf 117111747322053) (lf 140746078969916) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282196222757368004680) (lf 9445831934216913190948) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1253401) (lf 3490139) (lf 1253401) (lf 1253401)) (node (lf 12953460881) (lf 12080578612) (lf 12953460881) (lf 12953460881)) (node (lf 130305886871693) (lf 1098953083654209544) (lf 130305886871693) (lf 130305886871693)) (node (lf 17248936169) (lf 855780691592855600) (lf 17248936169) (lf 17248936169)))) (node (node (node (lf 10134610055) (lf 70926889558077) (lf 10134610055) (lf 10134610055)) (node (lf 127005875364007) (lf 16912449603) (lf 127005875364007) (lf 127005875364007)) (node (lf 105565197238424) (lf 9298086841542593069086) (lf 105565197238424) (lf 105565197238424)) (node (lf 8120901705) (lf 9002866868873060663308) (lf 8120901705) (lf 8120901705))) (node (node (lf 112711552868493) (lf 3178765) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926672416811) (lf 6715398548333900709904) (lf 59926672416811) (lf 59926672416811)) (node (lf 106115691372719) (lf 1135006070466347060) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892547) (lf 6272640672762163413028) (lf 1892547) (lf 1892547))) (node (node (lf 97316511015049) (lf 3440955) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015240155279) (lf 112160789856286) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893181639) (lf 639585919246123016) (lf 13893181639) (lf 13893181639)) (node (lf 15906726091) (lf 882796791798988838) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671579275) (lf 3342701) (lf 10671579275) (lf 10671579275)) (node (lf 102816619585683) (lf 116560715481146) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929432590) (lf 9003056017858387312648) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 9003083061446384140336) (lf 16846332147) (lf 16846332147))))) (node (node (node (node (lf 1106053) (lf 139104664461525) (lf 1153029265336860732) (lf 1106053)) (node (lf 1297071879068254224) (lf 3539321) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 11363716799950764785684) (lf 139651667968076) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1745107) (lf 6272631652368769122316) (lf 1745107) (lf 1745107))) (node (node (lf 92919001325703) (lf 115457138711704186634747998) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318121824421) (lf 954873085252239432) (lf 97318121824421) (lf 97318121824421)) (node (lf 1126002723126591642) (lf 7527136365566029725736) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810587) (lf 747675607495917582) (lf 1810587) (lf 1810587))) (node (node (lf 113809185431691) (lf 3473695) (lf 113809185431691) (lf 113809185431691)) (node (lf 130304007577771) (lf 7600977371862391160848) (lf 130304007577771) (lf 130304007577771)) (node (lf 9371810785588483047582) (lf 7600977398250670227520) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443580645) (lf 8707655926492527198244) (lf 16443580645) (lf 16443580645))) (node (node (lf 83418980840614172431630340) (lf 3293509) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416622121) (lf 98967589650476) (lf 35737416622121) (lf 35737416622121)) (node (lf 128106595147913) (lf 747672310303211528) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980484325) (lf 1044928579018129450) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 1409359877) (lf 17114783975) (lf 8560172060188781084734) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 10939924496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11437512784544503578646) (lf 6420241643651337650206) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002018649834406084) (lf 7010528436916257636364) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 7379454317793297612932) (lf 70927023808577) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879653513) (lf 100065222246416) (lf 11879653513) (lf 11879653513)) (node (lf 11658900736126696718380) (lf 9297969755648862617644) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 16980353237) (lf 1152999578523009038) (lf 16980353237) (lf 16980353237))) (node (node (lf 7600842263877932630150) (lf 3457321) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189349391) (lf 112160387203096) (lf 26941189349391) (lf 26941189349391)) (node (lf 17248559281) (lf 1098956382189281294) (lf 17248559281) (lf 17248559281)) (node (lf 15638257863) (lf 9002866882067200196644) (lf 15638257863) (lf 15638257863))) (node (node (lf 2080579607) (lf 3375445) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783081) (lf 112161863598126) (lf 106114751783081) (lf 106114751783081)) (node (lf 13893197963) (lf 8707655911099364409352) (lf 13893197963) (lf 13893197963)) (node (lf 17114718439) (lf 9003083058147849257002) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 11074183301) (lf 8523833403) (lf 9445831973799331790956) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 13423108168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12282405017) (lf 9371765731446508404766) (lf 12282405017) (lf 12282405017)) (node (lf 1777815) (lf 8560090967907697573900) (lf 1777815) (lf 1777815))) (node (node (lf 42334217707533) (lf 3252619) (lf 42334217707533) (lf 42334217707533)) (node (lf 129205167038635) (lf 9371657637358869921808) (lf 129205167038635) (lf 129205167038635)) (node (lf 69823216705583) (lf 7600959373956556062766) (lf 69823216705583) (lf 69823216705583)) (node (lf 942183) (lf 9002812830075578630164) (lf 942183) (lf 942183))) (node (node (lf 26939175837705) (lf 3227955) (lf 26939175837705) (lf 26939175837705)) (node (lf 61026049777679) (lf 900803496411463704) (lf 61026049777679) (lf 61026049777679)) (node (lf 117111478853765) (lf 5239505895649074839560) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257865) (lf 7231916401692590342182) (lf 15638257865) (lf 15638257865))) (node (node (lf 10330573011789929414664) (lf 3195235) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 63225610018867) (lf 105565330604086) (lf 63225610018867) (lf 63225610018867)) (node (lf 130306960629901) (lf 8560145008904202862600) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906709681) (lf 882802289357127728) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 13356032135) (lf 114852675792889672658419772) (lf 13356032135) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 954870333990141982) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 33539064487979) (lf 1134993975838441502) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368585) (lf 9445615748240659480588) (lf 14564368585) (lf 14564368585))) (node (node (lf 7527046280383705464964) (lf 3293453) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538124898317) (lf 783705508053106704) (lf 33538124898317) (lf 33538124898317)) (node (lf 140200686117039) (lf 9371810780636921724982) (lf 140200686117039) (lf 140200686117039)) (node (lf 1925283) (lf 8560036937906308562980) (lf 1925283) (lf 1925283))) (node (node (lf 792713258540826760) (lf 3244349) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 96218744414351) (lf 138549069316126) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893165191) (lf 9445372551661757775880) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 1098969576328790054) (lf 16040943787) (lf 16040943787))) (node (node (lf 1302559) (lf 3260783) (lf 1302559) (lf 1302559)) (node (lf 6863008549520194945170) (lf 109964048269376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131405532684431) (lf 9445831918823750402056) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 1062947375842558002) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1597573) (lf 1135041812513980628) (lf 134148203872316) (lf 1597573)) (node (lf 417827) (lf 3391869) (lf 417827) (lf 417827)) (node (lf 16443154611) (lf 139651802185806) (lf 16443154611) (lf 16443154611)) (node (lf 1744981) (lf 7231862344203410636812) (lf 1744981) (lf 1744981))) (node (node (lf 92918464454789) (lf 115457101795695841518534718) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879653543) (lf 1135023667417153620) (lf 11879653543) (lf 11879653543)) (node (lf 68723839311931) (lf 9371810772940340330536) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056395) (lf 792711603769704462) (lf 2056395) (lf 2056395))) (node (node (lf 96217938927759) (lf 3178789) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318390243469) (lf 1134986279257047056) (lf 97318390243469) (lf 97318390243469)) (node (lf 4362592317) (lf 927847084408291392) (lf 4362592317) (lf 4362592317)) (node (lf 15906676933) (lf 7010564478907416199204) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136283283) (lf 3457353) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416605713) (lf 109962706092076) (lf 35737416605713) (lf 35737416605713)) (node (lf 128107668906121) (lf 9445480638052814864392) (lf 128107668906121) (lf 128107668906121)) (node (lf 16980484269) (lf 1153014971685634090) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 2483134469) (lf 70926621139049) (lf 9003074061943710777406) (lf 2483134469)) (node (lf 95119098552453) (lf 13087473688) (lf 95119098552453) (lf 95119098552453)) (node (lf 12282388631) (lf 6641611579735509680158) (lf 12282388631) (lf 12282388631)) (node (lf 9003002017000365523092) (lf 8707628891700623392780) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 1006739467) (lf 141304359002305) (lf 1006739467) (lf 1006739467)) (node (lf 8560081976655523119240) (lf 112159850332176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 35738356244511) (lf 1144008871808794668) (lf 35738356244511) (lf 35738356244511)) (node (lf 778271) (lf 738671706776043540) (lf 778271) (lf 778271))) (node (node (lf 1187857) (lf 3260715) (lf 1187857) (lf 1187857)) (node (lf 61026184060967) (lf 138548666662936) (lf 61026184060967) (lf 61026184060967)) (node (lf 1630403) (lf 116009483075620) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 9445615761434799013924) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671562903) (lf 3490133) (lf 10671562903) (lf 10671562903)) (node (lf 11879702673) (lf 138550143057966) (lf 11879702673) (lf 11879702673)) (node (lf 59928820162629) (lf 801715505831755784) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718383) (lf 882802288551755824) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1105927) (lf 16980598971) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952419553314) (lf 14228414548) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953493673) (lf 7527136360068471586846) (lf 12953493673) (lf 12953493673)) (node (lf 2023623) (lf 1044912086343712780) (lf 2023623) (lf 2023623))) (node (node (lf 9887797121270329483274) (lf 3318163) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8633913991695816810658) (lf 7527028265980833103888) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 69823216672799) (lf 9371873826633658515502) (lf 69823216672799) (lf 69823216672799)) (node (lf 106994141370981130044981282) (lf 1044916484390223892) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44533509398541) (lf 3522869) (lf 44533509398541) (lf 44533509398541)) (node (lf 91277957943850287122137102) (lf 92369580261406) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8412634141899923931268) (lf 630578718649188360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638012073) (lf 9002803832771928522790) (lf 15638012073) (lf 15638012073))) (node (node (lf 14563877013) (lf 3342691) (lf 14563877013) (lf 14563877013)) (node (lf 92487031301390908245950482) (lf 116560447045686) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1062970472097464460) (lf 8707745983091911983112) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1153052362330144944) (lf 9445615768031868780592) (lf 1153052362330144944) (lf 1153052362330144944)))) (node (node (node (lf 22541666230281) (lf 114852675792886373586534460) (lf 22541666230281) (lf 22541666230281)) (node (lf 22542605918217) (lf 837765192699297838) (lf 22542605918217) (lf 22542605918217)) (node (lf 94905178124558541550600218) (lf 7527055300772736909352) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564270233) (lf 1098955282677628940) (lf 14564270233) (lf 14564270233))) (node (node (lf 1171471) (lf 3326223) (lf 1171471) (lf 1171471)) (node (lf 26941055082509) (lf 810727105817378832) (lf 26941055082509) (lf 26941055082509)) (node (lf 140200551866551) (lf 7379562422871689527354) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876069) (lf 6494019616045590200356) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 3211583) (lf 1204243) (lf 1204243)) (node (lf 131403384971407) (lf 98967321215016) (lf 131403384971407) (lf 131403384971407)) (node (lf 40136939708425) (lf 6125057697579801018376) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 792726996932493354) (lf 1941613) (lf 1941613))) (node (node (lf 34636696870935) (lf 3482023) (lf 34636696870935) (lf 34636696870935)) (node (lf 8929061901273685835922) (lf 12885884992) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 130855776862350) (lf 6493893502061884063756) (lf 130855776862350) (lf 130855776862350)) (node (lf 68727597867093) (lf 9445831941913494585394) (lf 68727597867093) (lf 68727597867093)))))))
set_option maxRecDepth 524288 in
private def p38887 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43b63a88d7b030a015c200822121da29f41fb50ed9b8e0b9c0c2805704f609346d9822109020b546ea851d21da1be4018805f05320acc6cb8de106761cbc13090f7874a43d64958a19129143b60c280570802088482e8a7d88ba06a23a8c27b080209346d987511b4e29f417382411b8e104c6f382990fe2365c87684811baa0cec28e83a51296234c4ba84b321e721ac41050ed8fe2371c1268db304420fe421d84591baa14745f34a7d94fa1c948764a7d8802088412b8019003629f41fe86f305c529f6110840104ae43bc1268db3090237546e384130a3a379c53e8459173943be0298d63049a36cc86fc3031b8d1d4686f842f0ea243ba878c949074d43be2008a7d21db379c875c4131b8d29f611087250fe2095c00d83fa8ea30b0413d8401049a0b9c12082990566365c84d8de10e5e29f46f187670e020b1c49c88cf13c227a43a8906d10d620046f390e98fe2208253ec2e7080209346d983251b8e358c2098a7d1bce24e43f890e7919e25cc410886b110612cc872c52b1bd1437e160827b049a36cc86f82e721c70a641598d9721363784397825f125a234c49d90e194fa0b1c6b18767064a378a86fc401058209ec1268db304420a641598d9721363784397825f125a234c49d8a7d1ac6014c12b87211bc61d9c17782c694fb030417682c4849b29f412650dd925a436e50d893a8bc30a5c110836121b2094c37086e30bc1436600b801904ea1bac17050d783020f6a86ac7690ece3794869c7cd1bc542ae1a390ab1b4d434646d8958a1570cc41aa83532155433e06082f7095e0b148638972a19b14f402d87270abd432e30f86211bb6242629e805b0e4e158246fc8df1211431e50c8938a18324b450d89548bc309d401082e08bbb178434985dc94fb0884190831f0626378c6e38d631b4e430453e8ddb0e4e431c1558254835f008c2b981af0cfe169a863ca7d1bb61c9c1908de31b8e0c7c6b183131b4e43043b382e7080210946bd90c7083636fa864c9d111ed431e01e853d0182087423b8181059624e446788ef120603840cc85bb0c3e158a53ec31f1ac60c4c6d380c10642378c3b3821d1b8e0b9c38585c5008229f48638dbf08ee42d61658939119e42d2863c0410a7610842118d7b1bce1884070854d218b23cc861ca09132529f618f8d6300820c846f185c50e1614ec6e383131b4e43040608767043a0b9c11082ab04aa1b943928de710e61e244f489eb119e235c49c89930596153423884770c4236fc53e8d7aa18303043b3821d05ce088400d803300b6092402b8ddb1af614ec38585c501c223bc47988cf11ae24e44c982cb0a9a11c423b86211b7e379c85fc7f107f909361558221217a376c85f80190066015c6bd824d04a2100420d84271b7e379c6e3821f03021fac31081991206233c4a983e108e211dc2398da71baa263e1b182dc849b015c6bd80531ac600cc00d80190a76088437186e50dfe1c6c3908725049a37846f18de70b8a18842a6898f1326233c46b892b13aa23cc8608da701820bec07050c185c20cc41b3836506c237946b78d970eca1cb4032821b0dbe09943f5842f07f636fa85fc2ab217a376c110824f04a61004212841b084e1b8c37f87211af636fc6f38dc71bc60604310821f0fd621cc4068a01119e254c1f0847108ee11cc6d38dd506c60b7a85ec22100b61c9c12950bb863e42e602980f2a16f27ac859ca09124542c63868043047531e63bd80d305c529f60c283fc94f703341c8874714fa095c371872105c20dfc3f04247a162365c3a38391050a31e48598dd5216e32d4397833114f629f400d803300a6091c6b18aeb2172369c1bf87e10fca1dc43d388c91b8e147465c50b9818242d4467892b1272097c162842f07aa11c41fb8dbea16b23bc07050b3a16e1d1c53e83912166369c85c825700a62bac1c387e50a6a42d285cc2850e5e1d1c1c886ff0e42378c3b3878713d21f844678387125624546b750b7850a31e422f90b59b8e14a465c50b38e8e29f41c8837d06f62bac02982570e421f82858cd9714fa0e4465790afa13642b619e833f215735bc6f280cd21531ddc17050a78f0e429649c8a1913d12bae6b183911ade05dc0a28aeaa1471abc33a86c4922b0874032834904c104ee32789151422271a09cc139004204ea850c7f10846209258ecd891b8e103c6bd4aff95fe2c744048b1ea13f018c3978260a13b03343b882e4930f283c5088986933f27fc4cf509b9b2e36cc1998da6a13319ec3625097804a005c3918560a12b185c33a8664a1270a1413e8d8aa12316bc2fd508f8b321654332508d8ef20b82845c497211321a443386fca0d341a4106908783de00c22d4c72f04c516962d486530b49421629e86350e46158a841c7750ee61a92840ca21137117262d685c8a0ff0b3c24a507d8ade17fa83dc56f0bf541e643288aaa0ef1ac436150758b5e1762839c77705c941c648c89d3146541be2c385490c2612464c88a1b1365123e24886a3091d41b63b38784a0d71cb43b487aea0d307140f6820c8f470e1413c47938f261e8c37e506783e2081a832c3d5086d418e0dc819303ad1a0633988468c87185432186810c4d032e06380cb0d49418637b86e300ae095a82fc21d069e11d4163505d830a0fea82dc219046d387e70f803f0072358270fce1f006a361a82cc05101e9) (ReplayFast.packedGroup 6 0x109c12842478e4a093411082470656014c3a8c42704a90f6685382c8848f369c39282211b8e091c23884771b7e108c85f801b04a9091e213824687af369c1268db321360cdc1eb80711add091e1928d631b8e369c10e8725001a09346d9822104aa005c1eb90cf048e146c28e8c8718f6375427d846687af369c1268db304420cc484d833904ea1cfc6f24247864a358c6e3803301820874006824d1b66438486789390742233c47780d8801b08842008c7f001a11c41ec824705ce1d4412a801b123a379c1eb90bf063636fc4a78da6923b10041ec82210ea2095402b90eb1af51d4612382e707b231fc00682210e421d446d38dc708ee43bc6df424787b210041268db304420944127872100a6378c857824687b3247463f800d08e2100411083d90e4a095c00d8057217e35ec8898dbe87b30acc6f0891d18fe00341108de707b236fc6e390ef0826369c8308d7a87b30acc6f087030532365c397891d04f631fc0068401049a08841ec83d5081a35ec02b82570e421c9c6f18ddb0a7641846d3909b0ece097c36f892d1436275a830c40120c2015c63f800d08e2088417180c921da29ea48ecc7f001a088448e8da721ce36fc6e390ef88e2100423a8dd508760fe41fb87f1030a379c2098d7aa1cf24746d38c7f001a253e23b8dc6923b08fc173827b18fe003418d83191bc6371c6b184a321ce36fc202891d080e0f546bd8de705320acc4a78d971bc21cbc12f8701126a1e2c470c8e113dd439e63f800d093609ec2388401049a36cc11090ef030a35ec2098de70fe20a6415983f91b2e3784217843b21cd43be63f800d093609ec2388401049a36cc11083f7085e0a64159843b1b2e3784873cdd50e5e0cec88783a4a16b28644954c7f8436365c14c821d1b4e10041108c7f0ea21c8418d825098ff088417390ef049d1d461eb82470ea2379a006c401049a36cc110800d18fe0b9c128824f0e42014c6f190af860e358a63fc401001a09346d9822118fe1c8412882550636006c02b8dc71b4e35ec20984051bce36fc3f883fb21f24384873893898ff10040068aeb1bb608846f183d71bce31fc12387511b4e42bc12a803300a6358c06085c5216942be00683d71bce091c3a88da71bc61c24200824d04421b946e38407082621cc6df8d7b20da41744f490f9119e24e48704aeb8442016c3938254848f0f5c6f38de3080209346d98221217a09441278ddb0dc21c6c00b805300ae37846b185dd1af61714575840d048e1f846df843d0f4531fe1eb8de71bc610041268db304421d8c3b287671bca369c3a890bd049e376c00c805305c2358c2ee837f0f4b171457547519bc610041268db304420c646e38d63080e104c6df8d7b00ae061412a86e50e361c9c82e83fd1bc2376c2ee843d08760b3c2e28d970ea237521ebcde3080209346d982210e4a094412a801b003e00cc029805b00ae358c6ed85dd1af617141eb87630eca1d9c6f28da71b8e10146df87f1217e0fec37e8481059e10f43998dd51b2e37843a8c285067631fa1ebcde30e16171429d87250f0e27ac46b89930a9a187c6e38405214236fa006d0af0ea236fc13d8401049a36cc14c82b31b2e37843979109222208fc3d2831b0632371c6f18405080e1c046bd8de707ae445c006853b0db609846ed892b210a233c2dd89e90f0d0f5e36c83d704be24ac467894913d20e942548784a22f09346d982b31bc2371c14c8d970e5e09ec88b825f1256233c8715117849a36cc1598de11bc61c046e382991b2e1cbc13d842f0862375487188cf1256275436f87651bca43f488ac26100ca35ba87ec2b3049a0dec10b50e3929243f23d2d11122120acc6f082991b2e1cbc85787511b7e09ec6d390e321c20f5c49d88d3125a098400687a51bc61c0488547a58532365c1598de10e5e09ec85791111b4e438449d88d3125a0984006893d11ae276449c88cf0ea236fc87183d7047e09048848401049a36cc6e38405080e35ec6f391151bb6421431a87a5105144564a487050dbe1da46f290e58f9643941d251118ea236fc88880571af6444e2028dc6a2231d446df84010442095c3928de7080e371a887c94d04be443646b892e94f7088412b87271bb61c846f1824d1b66358c2ee85c514f62baa885d1050ece250c36f88e113bd44261738401049a36cc11090ef04ae441e3908de3060a371a86fc05321be358a876c2e7049a36cc11080190192095c6b18721060e378a857c24d1b66088419890ed05ce0a648578d96a1db1d446df824d123a0a6484d4a7d8f0e253e2dd85c5210a376a48ec331080209346d9822114fa375414c82b31b2e0cfc19e8de51ade1ddc06682e10632371c2038de721da0c6c10bcd631b8e09ec6d9891d0a52085a48ec5350fcd085e6d987e7114611a428b81cf03ee056c1d68217129e27e448e50ed94fa3754200824d1b6634ac6e384051af60a64159845d088a111c02b8d97067e0cf46f28d6f036618b431a86650b4a14fc03985f70e7a15e253ec24d1b660cec14c8d968ea3100411087511af6015c87682570dca41740c2840114f944163b382c6a20710ec6ea50ed84f609346d982e721da369c14c909b21c224e44679101929243fe6e390fd8a520e9287dc76d0ede1a92870c2e7049a43846d950f99b4e36cc84d8335089a3752871cda705ce09ec12690e31b65)) (q (ReplayFast.packedGroup 6 0x91c1598de10532365c397821b07ae09ec006822107ba435c1ed86d10db21fac6bd800b1bce015c21582630e4a095c495831b0632233c6f18d6313d229f2471c2470566378414c8d970e5e086c13d824d1b662554469892d11c6375419d843104bd238e123827b0532365c1598de10e5e2554469892d1192086c1268db30442238c217825f0b52247419e833f00be13f46b78de5019a1ddc09982e1063205f2471c24704f60a646cb82b31bc21cbc4aa88d3125a23241eb824d1b660884471833d067e35bc6f280cd0eee0b8418d8319047a43f2481c195095e073c47ac51b08d1238e123827b12a6233c1eb824d220236ca46dcde310e612d2464c21b0662097c130843100ca37541bd8d6e87af09346d9910705ce09346d982211b8e0c0c6b1805304ae0f5c2138de687af0b9c6e3824d1b660c146f182eb1b4e1dc411083031ac6014c12b80c905c611c44648ddb11b6091c00682990566106c2128d970b4a36fc6bd821b21960f5a46dc045084a35ea464c0530baa03ea3d2d0f507551e2e0a78d6e8e93187c3108ddb0ba314f42e5c5d50ac511162e885cb0d490f5e3f5818111c5091e1268db30442091c17383d721be094a1ebc247049a441c6d94247848e379c6e38445003600cc029805b00ae358c6ed8d7b0e9221cc6f187211b8e091c6f38445003600cc0298d6300b6376c02b8d7b0e9221bc6f488731bc600341268db304421e943f487eb0f1636fc6ea841b07fa14741288471063612bc6d383d721d51e9622280571af6091c6f3805b1bb618846e380530066006400688c90492106c6df821f0302066448188cf12a60f8423b87a51b4d23266e382471bce111400d803300a6358c02d8ddb00ae35ec3a4886f1bd221cc6f18621001a09346d9822104a20c6c6d383d7043a43ac46d8dd5119236fc0c0847711c706641f089031432254a46dc51d08ea12ba464c2471bce371c222801b0066014c6b1805b1bb6015c6bd874910de37a429a880f8876119a3a4c6210e1e00341268db304421d2425b84b50a3a11c46ea878b140e06046df841b08760fda3c5c2210fd21fac6df841b08760fea3a4c62112ee25e446b88db120a23d40cc800f21f114ae4718910888b371c1238de7001a09346d98221119235ec5418de30e1221cc2228de90a56203c20d8dbf043e1fac0c08a01119e254c1f084771b4e1d2412983191ac600f425b8a0712f623843c5480f844209543a4c71b0fcd11161238de71b8e2a0c6f188730e1223246bd800d044234ac22287490db21b743f58dbf08362bac12a8ddb0e3618840228de10f0a27ac46b89931406152c407874d19161adc31f4749848e379c6e38a831bc621cc38488c91af6003411087491b7e106c575824f1bb6188402290af101a17145018d6311ae0c644f5906d1b4d1d265418445048e379c6e38de310e61c244648d7b001a087c0c08a01119e254c1f083df08e211dc239842f1b4e375429a8c830e361c9c6f08ddb0a761d246f2837d11461442641cdc7001a23246bd8181043e2804467895307c211dc6d382471bce2a0c6f188730e12088412983191ac600f4503861f0c42376c29e85630d72223c34f85de940f20340cc88df91be281a3c5ca83119235ec1238de70c3e18846ed853d0f1528061238de71b8e2a0c6f188730e1223246bd800d13d22804406861f0c42376c29e87270f17158c2dd878a950723246bd8dc7048e379c00682210e42094c12a831b0836369c1eb8dbf043a11dc3f5818107c243844ab8a09127929e640685bb21dd1d263b2872d0f0a1b7c4f48a1913a911161238de71b8e378c4398709119235ec0068221088a378438d87cf04a609546f2841b0eca36fc3c2821f0fd606044f489eb119e235c4a9890507c20f7c23b8473085e369c6ea83190a6a358c236803d039e0652222c2471bce371c6f188731af600341268db30e8e1f84646841b1b7e087c3f58181195211146ea84730a3a0f8425890a712a511161238de70fd6371c4398709049a36cc1108535114629e43a48777150611c4288851505ca11140f780cd04092a0e0c082471bce1fac10f8dc710e600341f08953119e25cc25a4749848e379c3f5821f1b8e21cc3848da707ae11dc6418a830e92442a53cc21f06620df41c18da71b2e11dc142872f14f2442a654c2471bce1fac10f8dc710e61c24006824d1b660884654880b050a28045018d97119e235c39f895313d60f841ef906d08e610bc6d38dd506fa09ca646c747001a2bac64685a519d923266e382471bce00341268221084a2bac12a871b0e4237842d28de310e61f9c4648c8d19db33b43a68cee99cb0e0c6ea48c9884a371c006824d1b6623242948c8919d21d34672488991121a544485109870235ba87cc15b01b143be30f86210ac6376a876c0730cc943ae060821d12e6233c49c82c90ed21f2c6f250e78a7a158a3c5c2471bce371c6f188730e121e2a857c53b0a9a20344ca89f91409429e50c897287b31d9c10e80c10b8a0f62830c07104e931fe47889d79436252a48ec331049a36cc110833f067a37946b780cd20e51d46138827300421bac1724247848e23bc18c8725063608843a88d631bc6003402d82491bb617742e28bca91df1c9411088ee8f4b358c6ed824d1b660884238847305c60b746ea877106f6378c2ee87a4848f1c94110824711df) (q (ReplayFast.packedGroup 6 0x147443984b0919f24e46d98227001a362410c8027003600bc0bf8189030a35ec02188cf19da0fe437286f30fd21fd43f88de70e22105411c8923124a28244fc89eb120e28148678dc7001a362420a871121c2378c4398a790f1143860068d89082a010c69581990c3e188486fcddb088a158a867c00d1b120b9c17482e31b4d33b60068d8919da42be17e8dc699db11c40068d891af6010c10c82c71b4e12046ea8dc7163a14741198c87924628244bb84ae919f00346c481851af6010c49c892b1b2e36cc10c86cf0daa097c130800900ca35bc4678471185e369c2408dd51b8e2c7417e851d047231ee4908a1b12960e92617c21905d20b12467c6cf0ec600346c481851af6010c0c38189004e36cc113821907f21fc46f384150472248450d894b19da378c46782bf18f6321c8578da70ed237941c38dd509a2081c6174ced8ec61d9c67690cb85ca369a467c00d1b1210543b188cf05ca369c3b487c91bc9233e0068d890086086436782391242286c4a58763215e369c3b482e91bca0b141c388cf1ba942be1bd82e31baa0b9c6454ced8ece1d946d3837f1bc9235e0068d89043210bc21e8d9704fa097a3c9c0c1001a36246ea82190f260b14467c4751b8d1e4e48f800d1b1200fc10c893d11ae255c3c98d97119e08ec119870d0e0e09f46768de291a7107c21f818707f5233e49e88d712ae1e4c6cb893b11a624b448f82c1001a362401f80d51baa233c19650ad8e32119c237843f0882077c853d08f0cca1cdc3b048cf880200346c48219119e379c853905b0d9a097c21784311b7e089c3f8905d1639429e0068d8904fa0a04676cdb315d31f5c6f04a018cee1992467c00d214e36223c9c91f058200346c4803f01aa375411188cf1bc21ce45008dbf15d2100467687931bb60f646f190ad0e2a1fc43cf88208f2700341968739044600346c48793215b379c853c4111b8d1e4e38c853d08021fc43c94ced880200346c486ff0e1a1c443898de31bce376c3f8853d0f271e4c4104ae98e72088c0068d89043208ec37f870d0e221c4c6f18de71bb61fc429e8a7d8f221bf2500c8cf1bc21ce4111891f001a362401f821908f6245411d82330da21c34388871304f60f741f08de31bce376c217818104ee35ec00b87a1210924560068d8911a3100c6e348cf923e00346c4803f04321c1c36dc24704750f5e03b8276848f1004111800d1b12371c58e8403082236fc6f3843d0fe24172006c24705320032126c2c900221b7a10bc1f503e600c2006c24d1b66371c294824704f60f5c10b8da71b2e093484d82b31bc21cbc0068cef119e25241d28db2801b09346d9800d042e369c84d87671bc61c8411090a708361b6c12b80531ac60f5c6558a011baa371c10e90ac8db7085c6d387691bca1d9c6f186db214e365c12382b31bc21cbc126909b043a09ec1928dc71ac6030453e90af1baa0e1c6b78065122a24b457488d302fe06144688ceca15f085c126909b1b4e08740068db3215b11d428e90ce94fb358c853841b042e093484d800d14fa36ca853cdbf048e09ec10b824d2136429c49c88cf12920f5c87f8db2a14f365c12382b31bc21cbc10b824d2136369c1eb827b001a253c8534a01842e369c11087670ed2378c6f287211401429e10e82c7058a1b64004800f04c243041f04a0184ae0e1c0298a0099df0874495893904c2002416448f1943623c2676c015007a35ea654cde3191b21cc3c44aed9456282a574c247047a085c6d3821d044224b4469893b21c211c423a910307ed2a1e3b48de494f721cc6f14a3d86ee01c417086eb04f128066b183d7001a09346d98d6f02ee0514574491d9ac6378c29e8ddb0bba171454348e383e6124a10bc3d7048e09ec1268db304420a641598d971bc2086c397821708e22474500877714f60c646e38d6311c60b941be837f1baa35bc28e8065028a09844958a1912920e8a471ca7b063228043bb8a3d048e0a646cb82d1019a238a53dca010eee28f410b8471048e0acc6f083d704420b8c00c80c914f5280612382b3049a280451e87710fc128f66e38217083636fc2398dd5084a35ec0c08247047a11c41598de10532365c397821b07ae09ec1268db304420b7c17188c906f602f4064892d1ade05dc6b188d300ca051451e803d140f234400a4a01848e0acc126821708e2088450087e10e421dc412b801905c5280e3f88de694030c6c5014217848e281c159824d042e0c6c3f04217842e36fc20d8a00940f085c6df841b048e0acc6f082991b2e1cbc10d83d704f609346d98aed1ade019419e82611256233c4a48a0706fa3754645cdc7190714741d24a07940e0c644714aed8eee106c12382991b2e00341268db3044203341bf82e120e60c642408d631baa0cec53ec17d02b62bb2501c24d048e244615987e091c7358c006824d1b6635bc0bb8145067a2bb210bc2470532365c4718a0304f60acc6f0872f042e233c49588c9140e0c6c6e38319122210c46ea824d14fa1f9a541ca0912ed29f66b1800d049a36cc29a817d0a52056c57e4a0787ae00341268db3044242b4655421791c6280c10b8a009407091c14c8d970436003421384251bce35ec3f5818107c128061eb800d172d085e12382991b2e24442188dd5085e0acc1eb827b049a36cc18d8319047a371c8718331067e085c6f2491191c6) (ReplayFast.packedGroup 6 0x362410c841f1bce1c442008043047624944fc89071246282447989211436278c48f8a1913aa0934113827b05720a7c22a8de11b2e0ffc397801b005e05fc0cc861f0c42376c46986e30ec6158c2b085bb0af603843aa80110ff61b7a469c6211bb6187c397800d1b12086438880430476248c50488f31242286c4f1891f143224ac46980e10b7615742bd875291a700346c48219017a002406082611b4e0cc417248cf862a0b8a1d1c24d080210746bd8dc7083e379c1d1800d1b12086438880430476248c50489eb067637844208de90fa61f6453d480b8ae600c21d1c7e9001a362410c8711008608ec49289f9140a202c43788731bd21f646f1433b801a362438887d10fae29ea126c227001a362410c8d2b1b66093413d827d0516365c6f0843d0e7209dc010802300ea0cec1fb83ff0802107420f86e50de61fcc6bd8de7219e010c388823b124e1d844e8857b211e265c6ed83418a7618842a5433b9b6600346c4824d04fa365c13d843d044e0a2c6f0873904ee01c46b7807500ee0094011827306620864695847106760fec200841d083e35ec6e38de700861c441a082fd1b4e08ec16c891f12461bf450c8a090e2a24e44bb8a791bc50d0610c82e901860b1449e8a09124608ea19dc6e50fe60fac332846b0cfe1d82126cdb3067610f4126847111a60cc461f8da70682432c0068d890dda1cfc39c8de51bc21c1c1d1434188e234ac00b802300ee01d403883411ade1fcc3f883eb0cca233c6f34c3f9b660cec12688d306623392469c471087a089c0068d89187e0d041388279054e1cfc6f08de50e0e0e8c6d384811b8e375417e834318f50e8e113800d1b12086417483390ed20b1c49e8a09124608d411b8401008641746bd434188e210f4113800d1b12005c010802300e20fec6b78401083e371c6f388d3123e24844918a191436282449c894b12ee0d046d38337018630ba1a0c00d1b120bf42408dd50682147453c83a31bc604fc0a28d63063a03ca61fc471087a089c69586ed07ea1fcc3f883eb04f2379c00b807700ea01c43328d6f119e369c240848b048e3754106834103fa30fa467c00d1b121c4410c833705d2030c162893d1412248c11a84151af6077c0d4424d867610f46d98227001a362410c88cf1916426c87790cf05ca369c87c86ed0fd21fc413c82731bce008c03882a70e220fdc6b78de10802030c11a8dc7123e248450c8a1b127227544a582c9049a1d9c6f290e51bc543e66458227087a43bc1728da7219e233c1fc83ff0046371c138827911a6117c395873f123e379450c876913e231ec3d68dd511261442877c2270dd61bcc13c802307fd426e6d9833b191610f44678227213643bc011807107fe35bc3798dc7219e234c48f8a19127243e46d3837518f6375284dcdb30676322c21e88cf044e00346c482190dd61bb439c90cf07f2378484d84010e0e369c11a8dc718f6247c6ea8a19070224e46b790f98186235a877cdb3067610f4467909b1b4e432e8658dc6849b1da4396824ca19700346c482e9087a089c469891f143224e446b80c31ade1e8c1c08de51baa417e3b4905ea13736cc19d843d119e33960068d8906ea37546e382fd18f7234c28e8c7a991710f44678227001a36240108027017a0fdc1ff841d0dda35ec6e3827900860bf4469891f12462864504893911e6235c6d38377019235bc6768d6291af00346c482fd04320b24617876908ea33946f248cf844e0cc44678021004e09e437683fe919f0cc411388cf04f2008c03883ff1ade1bcc19b90ca919f0cc4375873f05ca379419c8da6867736cc1138d97119e0cc419e909b067e0cec6b78de51baa03343bb848105c9233e6d988cf1432247c6e388d3801a362410c82fd11ae379c20f87f111a6378c3868235046e2c740238ddb0e46320e31a882491a7089c3f888d3083e00346c482191a561c742e58233046e2c74389870720ba376c6f084410a7a016431a908f0ac1172e38e800d1b1200cc0238043007e376c6bd8d630a7a18d42e548d784321c442088234919f365c6d98227001a362410c892b11ae233c200841d083e35ec6e38de700860bf411989211246286c504894b13d6322c6418da721de43e46f287310ed233ba87cc00d1b120bf487250ef801a36243888db305fa43ae6f190e190e641b2641c00d1b1208646d98dc705fa010c1198923141227ac3888c830eee1dc453dca7b21c5320e0068d89043236cc6e382fd008608cc4918a0911e6248450d894b21d6358c6768d6f019a0b8c8708c82a1d700346c482191b660bf40218233124a27e45028923141227ac4908a1b12961c4406482e305ca0c746f1887321c60df41bf8dd51ade147403283a304c204fc36a86d70f1220342dd862101ea01546ed50e39bc637943b28784a1c300346c48db31b8e0bf402180d5065e33b46b7837b213933b605f814501b1322e0068d89043236cc17e8d7b008608cc4908a1b1296365c23890e119da369a46bc92b001a362410c842f11ae10ec12e86cd1baa000487182371242286c4a58c8aa1c700348578d88919f365c6d98227001a362446783f707f61fc46f390af001a36243888471043243846d384811baa371c28e841118f608d2870c93912560b1c16286d500120982676c4811907320c6ea4a7988e200346c48219220a369c2408dd51b8e)))) (q (q (ReplayFast.packedGroup 6 0x431c48f433b801a36240c489d51bce1c440088471049a089c10c8485067607d424581f10906371c6d38dd514060bc41aa8a050476247c50c893920be0b146f280c10186358c6b7832302da0dcc0798ca9802e04ca502c00d1b1200cc023803f1bb6358c2ea832301f52756113841f0fe20fea1aac34d068e0d546b780711b2d12160c48011049a089c0068d8904321fd4246848507f6371c6d38dd50802107420f82f11af6379c02187110476247c50c893920be275219dc189049a089c0068d891a560cec2dd8445124a376c6b18713008e2814654909b801a36241848dc6995300346c4821901c223cc50489230476327e5018dc6940b02f406080bf1b4e35bc18b8771076f0d94170433b802211c412683b70675280e113800d1b1210042088a0307f50ede18b8da70646358c060800d1b1200fc17383b6867700441268227001a362419d84810ee2371c6ea8a0505c203240668d631ade0c243ec87cd1bd2379483c8359112a32ca502c0111b8e1204126836106ce0e8c6cb4521a16a247a1d1cde51baa00346c487d70fb20ef41dc8de11bd241e41408521112a327a19dc00d1b12369c1d18a050066005c6d3801108e20934113800d1b1208643eb87cd1bc237941238769123e286449c82c706620d2c19d4a05940a02f46d3801108e20934113800d1b1208646e382f10fae1f346f08de50e0e1da439682cb127a282449189d9048e001c02186df1af61fa420e905c848f00346c487070432091a502cda7140a03ec6b14a05802211c412680c1001a362401f8dc705e20ede10c87d70f9a37846f289030ed20b2c49e8a091246091e11d8237048e233a0c4c027003606241db8dc705ce00440068d891a560c24178830b1ac6369c6f1848d01f624962e785d70d49240e0068d890e0e2ba21dbc00d1b1206146bd804300220fd41f4818902fe00bc00d8471043234ac6e38b1d076e378c4818de70e3a2084435885f096a25dc5048923120a08ec0cc87130c3e437a481c00d1b12010c10c87110476248c4928a0913f225dc4838902878315c42d343b7830a003458e8d7b00220fa40bf824d044e28140e7846908d614cc14f83b7078237546cb90ab195528160068d89043242c449289f9120e010c0ca48cf8502365a1aac331068e0cee6cb829f04e100466e3800d1b120864008822706aa0fe43f88de70e220cec1fb81851af6010c20a823b124628244bb824d119e146c29b8de910de12da467c8cf06ab10f46cb843b1baa110421f842f067600441268227001a36246958dc71952379c3f890bf004e06146bd8b1d008628141aa8de11916208441285370d6e1b221aac00d1b120864383872f050208ec1aa8a19123d322e15c846f1042209435b8c8a9953371c21d8dd508820044126800d1b1210446548bc5178e11d4260849f097a369c5e98bd1175a21641b388ae995300346c48411087a365c21d8dd506760044126851b0a6e11646f48b7f19520a046f04ce580a206a2654c86f096e25cc50c89f118f50d560068d89043224ac49c825f0e920cc41aa8da720e63792645c679214e18e263dc7d10fae1f6c6f28de31bd21cc43b28355187f22543d64a05801a362410c86e30dfe1c5c11d8de1123e1cbc1408a191256281412f83471b4d233e19d8011044e00346c4821907f20fdc3f8817f030a379c6bd87110086105411d892513f2241c0ca81cf08d10cee1268227001a362419d8da707470bc46e3433b9b8e00346c4830906160cec6b14011849a089c0068d891b8e004418482f10616358c6d3833b9bc603243b888ce802300346c4841f1bce1c4420e8d7b0086371c200824d044e086411d891f143224ac49c83a300220cec1ff842f087610f46ea8d970e92369c18a80c9119e0b74855877714f70d946f28d6f11a71cc43aac06504c91d261a38475058e0b1436a800904c90cee0068d8904321c442008043047624944fc8907044e05fc0c48199005e006c0138d2b0c3e18846ed87490676369a3a4c315119e31e437187790ac6174c352433b8c42376c0068d8904321c44021823b124628244f5833b0e3e43aa19dc6211bb6187c017801b001a362438885630e9216ec6f188730ece1e22008c3a3001a362410c841f1bce1c44200841d1af6010c11d8923141227ac48f8a191272371c1268d630022234c6cb875505020cea53cc7350df9234e1268227087a0ffc011827106da0da41b08de51baa417c6d347559ac6004420e8d7b1b8e0e8c0068d890432107c6f387110802010c11d8923141223cc4f5891f143224ac126875511a62814397833b86763782502c227001a362410c8a0505ca009c06683ff1ade10bc0328262940b00346c4821906620d9488a48d39ac624e40068d890432369c06080d9027e234c86a82c893ab1f346f248d39b4e0034198834b068e37946ea853307a21f3419647559ac6004420e8d7b1b8e0e8c0068d890432107c6f387110802010c11d892513f2241c4918a0911e627ac48f8a19127224ac12687630eaa16ec46980d9027e27546d382c906620d2c1a38de51baa1dac299832d07a127563b1800d1b121c443b88de310e61e12469c6f50dc600346c48043044e0864004800f018206646d3861f0c421ddc6ed8de50ac61cc400d8263085e0ffa3aac763001a362438880e10182369c3b88ca8802310746bd83a3001a) (q (ReplayFast.packedGroup 6 0xd4406182c886470dac39c82a320c10b16032834904320b1413086cd0daa08d41aa8246858b0864495892d1432286c48f893b046a1b3c123424d93f225e2123c0c306920b220d7c34b0e6233ba0c4c22706d2113413940e18d5e18ea008c24d002206241f1843f087610f41f78dd51b2e038422d9067048e0b141d883c5035e0d1c1a98da71ade0b540998017035106be12680e1058a0f141d88247035e062421d8011087e419c29b8de908b6146c6e3843d1b2e37541f783e3085e11c41918da7062e0b546f18871096625cc0d48a19002e25f409984e303fa35ba191cdd5001a362410c862b14321e4c6728d62858b06bc0c4843b0022093407085371bd2146c6e3843d1b2e37542178471044e42ac1628da7172a120c49d8a1b12fe138c27281fd112a35bc1b98de4858b089c0c4843d1b2e10ec6ea90ab035e004421f824d01c2419c29b8de908821234454832303fa35bc1b2825f19661ddc1624323986e30f41b382c5912a379212fc0cd076d091e0d7824d01c2146c6e3801108e200346c482191af62c7402184af12ee282449190b10476240c6f141af849a03846e38011044e00346c48d2b05ce426c18582f11ac6378c6d380c90ee2122c24682e1124a0eec07c40e19b8e062421e8d970876375400883ef07e2110421f83e3085e0934113800d1b1203841628da7048e0b9c84d830b1ac6378c0648771035e0b82123c2c51b4e003458e8dc708e2362410c8247123e248c50c8a09125625dc12f8de7064642ac655836714f50c8e18b88da84bf11c40068d89043234ac4ea8de105021cbc12f82632156017c18b831505aa2474018805d096a1c8c8794247801a36246bd8043163a08646958246858b00346c48d7b00862c746e382191a560bc43158a19123e091e11d82470e2237844ea8de681c3371c0c4843d1b2e10ec6ea842f049a00346c4821901c20b1417383170646369c6b183470c5628643c942c581c2371c008824d001a362469583a31bb611146d382f11a56093400880e10746376c2228da7044e062421e8d97087637548558dc707c610bc238800d1b1208643158a19123e0b141238de1057242b2162c00d1b120864001803f058a358c49d85d5143625fc501444580b21c7c29e848b091a1dc422287a70ac6421435b87d911150e8e0708dc7031210f46cb843b1baa10bc126800d1b12086402383a31b4e0bc4242891f143218ae49589390e9112161238ae8890700346c482f10432417c1628de501860dcc6b743a3844e062421e8d970876375485580e11b8e00441f1842f08e209340068d89043234ac245848d0ee20e8c84d8d63124a01440648a0301ee0b844c0816d06ce28246b78de5125e234a1d1c7711baa42ac6e3800d1b1234ac1d182e1195632b4069841109521a946f3888719610e8e6e381af86ce0e8a070cdc7031210f46cb843b1baa00441f783e3085e0934113800d1b1208646f1870d0616120c48f892314322824495893913d628143a48d631b4e123407090ab035e376c2ee85c5195e32e465a8367095237943b28788835f27d46e3800d1b12378c18586350c62379c447841110e632da070c00d1b12089c008818907c610fc21d83ef087a365c6f18483123e28644958a051ac600fc10c842f1b8e0c2c49c8dd50e92369c49389d1132e1c342208d2b05aa264c1a98d6f01c2187c63d8ddb0a7a016431590ed006103860068d89043206242178dc70616120c48f8a19127210f46cb843b1baa24ac3a48da700220b54113824d07c60fbc5028d631246282447989eb13e203842dd85c51bb614f402c85630aba00c438c81ae81c300346c4803f043203840048c9f090a098a64fc00d1b121c3436a8786932700346c48219031210bc6e38de30616120c48f8a19127210f46cb843b1baa24ac3a48da700220b3c24683e307de28146b1803f124e27444cb8923141223cc4f5870d132627d46ed85dd0b8a333466180e1095200243c48c8b8daa09924fac0590361264e0068d89007e378c3868dc70c3e31ec6ed86350c62379c447841110e63312241c00d1b12062400883ef07c6120c01f8a051ac5120e4c98a0913ea371c0068d890616062421e8d970876375412682470905264e6e3800d1b120c2c386818900220fbc1f883e3043234ac4c98a051ac600fc11d8237048e104413d8de11bce1c5c85688251bb6187c63dc53b0b8a1532502c051214606c2501c051140a03dc0628a02940b05b4501cd6f0a3e07f427149d58e2e322a242c281090731ec6f0433b85022ba20c4c00d1b120cec6f18189083b0c2c6e341899b8e00346c4841d1ac600fc19d8de3031227546f38711002211c410c8a0310e6120a20ec33b1bc600346c4818913aa379c388801108e208646e38a0310e61074241c23b124628244bb84b4883b0cec6f1824d09060c546d38767031227546f38dc710e6280c0068d890e22004423882190006010c1658d7b127a24e420e8a091432248c4b98235096209ec28d846689070cec6f1818913aa379c113800d1b12120c01980470086376c6bd853d083a417437287f51b8e280c4398cb7111e1ae435b85628907062464f833b1bc600346c4818913aa379c388801108e2086411d8923141225dc2418da70902371c6ea88730a3e12c2241c923141227ac19d8de3001a36240c489d51bce1c448708dc686ab) (ReplayFast.packedGroup 6 0x3c61783a281fb09940038db3001a36240028de1051608d44918a0913d6248450d894b123e28644f889531272002c6cb822f01fa375419880111b7e086436c86d7058e369c1bc8de50f5a0e9426390d7083a35ea002c265001a362410c83db000a1bfc38c823b008e376a002c0071b6608c413283db01fa37546e3851d0016365c1178331002236fc0068d8904320f746bd8431058a001443584b112e6286449c82c7074500160088dbf001a362410c848307c2001411d87130e22376c6f384290675120e0088dbf0fd21fac6f3842910410b1610c86cf0db20b12218c0071b6608c413283db1b8e002c6cb813f066200346c4821912b227e44f6893f083a1b3c11d8033000600fc46b8d631b4e03240798379063a37943b28de2883b09940058d97046204fc11780071b660cc40068d8904320b1c6d383771ade05146b18051019203cc07a831d0b76378c386878687bb09941ed822f01fa375419880111b7e00346c4821900860604858823b1bc61b3436786d107c225644fc89f70faa1f246f48c3f1bc90f6e13280fd1baa001c6d98dc70a3a08bc64343a39b4e0ddc3c54371819203ca1a9c051019603ca118c0071b6603f46ea85230461002e0038db3001a362413e80111b7e03f46ea8431045e0cc410c8235123e2864495895304ba002c1ed433b8e4618d441442c5847600141f04231845e09946e382311296286c4ba84ae84cb004448a8dbe8463001c6d98331075108be07e8dd500220d4c6df41af8d460832009c9211436252c1d3400781fa37540088dbf06a600446df80071bce1fac0068d890e22102c1988219045e369c0d78d9706da0dac1188de51ade030c166893d1412248c4ab89d907c20014009823b0dbe0bd439682c4835f08bc6d380111b7e001c6f387eb001a362420580fd1baa0cc410c843107ba25644fc8931127e09946b783731bca1da439881ae84cb030c0328c8b059908be0088dbf000e379c3f5800d1b12102c07e8dd5066208641b2836106ce35bc6cb8de50862019439883dd21820992003c00d1b1208bc003870d0e0e0b165748de2845f1b541178de50676434a117c0111b7e03f46ea8353066200346c482190462365c36a80111b7e03f46ea84310ed2369c1b28d6f00ca09944968a1b12aa1b64117423186c20db45438da6800f03f46ea8331002236fc0068d890432001c118842f0862365c1b0836d06d60a7c6d38de51ade11ec39680c31bc20b3449e87d71412378c1de892305ea0b12118c2311bca0db46cb872f0fa23782118c6d701fa375419880111b7e00346c482190e62365c1b0836b1b4e35bc23d80c3059a24f45048957045f23441ee400781fa375419880111b7e00346c482190462378c19d8de5000e277c4c18935128608bc6d3836506c235bc6cb80650862099219dc0fd1baa0cc40088dbf001a362410c836706da0dcc6d38d971ade08bc2188065127a443413240078462378c07e8dd5066200446df800d1b12001c50d8921127625541178da706760d4e2398dc6867700346c4841d002236fc07e8dd506c2365c218800d1b12234410c83db000a08ea117c21908f60bd4882400781fa375419889f30676001c3ed8de0800f00346c482191b8e08bc003804700861b7c6ed8d7b0fd21c8c2148c8286771eb444a8de884631f5c6f085cb1b8e08be07e8dd5002236fc0068d890432100c11782f11b4e0d941b08d6f1b2e019421882810b52148411c422f802236fc0068d89080603f46ea84730662086411d891f143224ac49c82c70746369c6cb836508621d546b741af84ca002416640fd801a36240d7822f1b4e03f417482f51b66378c1b4833b1b2d08be0d7800d1b120d8c1ba8db304fa365a07ec1af001a362410c822f141224f407e8db304fa365c1c1838106a508be0d7827b066200446df800d1b120864491892f13b208bc118836906de0dc46cb8d6f1bca01943b4873104ca14cc21784831bce0b142338de30802172c11d44838432102c3f5848b04750b160068d890432120a118c22f12ae248c0d7827b001a362410c8db304fa365c2218383070237946b783471286260c4f782311bc6438c1628de70fc614d4241c467080210a48588d7a858b21cc6e34231802236fc0068d89043208c46f3840b0fd608ec00282c4846300346c482190b961b6a117c95711aa06bc0088dbf001a362410c86d1045e08c46bd8181058b253c1f04231801a36243888de70e1a378c3898ddb035e08c436986cf0662086402c8635210a16ec2ea8d6301820b244a089d111ee03741628db306d20dbc6cb8d6f00ca0054214817f03610b160d7800d1b1209f40a291091b2d06be0088dbf001a362410c81af1b2e0da41ba8383070236cc6d38de51ade0ba41a3893d1412248c24141af9b8e12146d380111b7e00346c4840305e212146d3800d1b1208d4162891f1ade28641c381af1bc9122e00386de890b00446df800d1b120d8c1be8db31bca1cc4464892b1432247c85780111b7e00346c4848391a208d60068d89043208cc11a8033008e010c01f870d0e22376c6bd8d631bc6379c2ea9084888b1dc4064831d05c510fe4eb8920876f034435243b18192263a07ec371150e00346c4821906620dbc16480c31add03e607c801901f90e8e19883610906369a1aaca83124506be3b481ae86a737946b783478ed2))) (q (ReplayFast.packedGroup 6 0x17aa313c6150c4d188e30a862291331af444c42018d7e080244dc6bd1135225e35e8896913f1af444f45ef8d7617ba2f4c6bb0bd117b635d85ec8473086411c4233843208ca4b8c98d12e1257e4c6895e8d1f274c34749c593a6271246aca0911a92416504890491d3282447449db9436281a4c8ca1b1321248650d8920934f27fc4d3494593fe2512480c9ff120124de4ff89368c9f284432749d19422283a4aeca1112b9271e51089c6934728844d149c9945627224c1c98313f9273e4c189e6936b260c4da48fd93a223f2475c9d111d5241e4fc8906939b28644f848f9943223e236fc9db0dbd272e4ee86de8d1f273c34749c993961a3a4e3c9cd0d1d193e4e3864e938b272432748d9938a193a00ac8d90029235646a801484c7086c13150f3837e081a44ec6bd113943be4178680a1db231c4ac4d6f8cfe35ba3c5c2270f150d1e10e834684bf089412f506184464182132c22504c94276112909ca1431c9485050bf844e42fa846c225211941ce112907284af088412b4255844209522adc53d0ab5158629e85608fef186c3fb418b8c3a062a128c22104a1094e1108252849f08841274277844609da13cc22304f10b7611282dc84eb088c13a4273844609ca138c22304e118fe30b863e8c73185c31c463d8c2e18f22dcc5410b71157629e855c8abf14f42af45798a7e15e2172c22505c90b7e11282de85c7089417142e1844a0b826c4c00d1b1136fe0088dbe87fb089c1fe43ff844e0ffa1fdc22707f50fde11383f687f3089c1fc505d844e4172875c67b12452a1e27e8a86917f13cc45f48c990662322222c22508890c8e111832298f3089463c45e186261782872c67b20ed438e0de81e2a1c3072c283820ca1bf15c433250d58b5e177a869c6350061433e08f90cb83e2140410450c1931e211a858c0490161205e28589ee887306e421c441d906e1072408c81710221b52857c859196d42b63c68980a1571cd43b048918f2e206444850a98ade1992853c5430b4528962fc89bf8d261b124dcc9bf144912be2b385c90b1e12bc4d1490d93721934510890d03ad426e4ec8848a10b044c08c8030a0cb20bc423505f93ee21e26f2c5af1bc71ac42ec4d9d941a210a4c3c9870a6124b6110892c87b70f6c2984d978a0e082a6c7c85d10b61bf2447c6970d46223a4ceca11133935ee3cb878d0df935be0df80ab03c5358e4638a298d6625fa47bca29072e23da61bc8590a1a30da695c84b141628ac35e8a291131255e504895699df215c35e84d310622262672c1bf077e047c0bd8205012202740f69086998b1ef445388ab0cbe20e428781230bfd330e45e8cae997320bc4254cb78a1603f265ac7bd0242229c32f85fe996726a44cc4cb181da00c2312c6150c4932be3598c8a91bb00544e888dc995b078c0e18466995719fc055817d02f6031407d805500a2168c64fc66103c526fe4e989be991719f43634c879bda363c1408d9c935328ac4d44c83809203ca2e5c2250b9531ee26e8aec8677185c19d4c3f8e9a19bc04185670c0e164a61bc8bb185f1efc4554b1d8a0a0e8a576c25b08712ba6518894793fe251a50fc84713ef27dc50f41a793b2211a0cfc1a7033e00c2543c1cb150707c41064a7b8b5e1a92501c43d085908be27388c5045d27de5108a0c92eb214c40084a310f122fe41c88bf12e927d634a8697092527ce30a87ff0c4d13fe27f822e93df1a5c36849df919a1b224ecd0811419275e04e8091006127564028846938720b41eb49bb886e26be23e896312db28844b6499b8c2a1514311499790a214824b0ca2b12c1264e4238aed12c1263e2d48a0a9317159c4c2ca2b1386193a4c0c833106e1bf24bfc67b0d8525f64c6898a92f328c44bbc9ff135d25d642c88a89037206c35b888a92e72004423496b905e41924b2c8cd0d95256635986c892ab198c1034953919624e24a7c8c10d9524ee282906692731acc36349318d66231c363492f8c361a92496c71b04a124ae275906681c3185c070491b931a246a491c6b10d8924762088f22923310dc48aca1112c9243e508890e9207217c44548f7945623da1edc3db145123de4c2853091b71ef42fc48d789f222a4351820691a7218c43086fc91a3009c07d48c98c3621843fb47ad86a23f1a3c9c8650a0a22ba31dc6170c7518de30b86368f1706141fb47558a1a02ee3df88ac817302e400b80ba8e231acc44546db87c6123a36cc853093e21e236bc3e309251b563d887b70df91b4e27886d18396081a31ac1ef02260812315c98d12d5120e24189b88b971dc417045a9945628a22b1c6b90f3a223229bc6bd1062131c44c45218d7a20c426f889889cb20c426383d689c7288450f44b3937621e45088a22882f0f5420b44b1937212be510899a891728444dd448589fa072c83343d78d7a214445a83d71132287c241ca21145910c64dc8a211219107639988a687bb274c48c43db945626121ebc8b5074b214443c43a3837e419a11bc047046d0cee35a854f0c710b162db907a84cb03241bc90a8846b02244958a1911c908c63a187410cc908be43280fd907222a2007c2230e860f5a003c6f70dd601ac13a4005801a36240038db3215e0012005c05101f5001611780071b660cc40088dbf001a362410c823104ca002c6cb80051bc20a2c11a891f143224e44a980fd07c2) (q (ReplayFast.packedGroup 6 0x180c2d68d5320a6193c45989ad184a17a43d488a6907f17ec2fc81210f7a2dcc8ca8c24882f23348eb8c0923b63044304841718321b2c8298653116617e43de8c24882f302404086090d7616b420b89ad0bd603fc083810517762dcc27a8208882f04fc0dc882f0ce6193c6a38d2d02b6053c69a8d37009244ea0e9c8cd23b6475c339858108b220140c981d317b2301441786a91ffe450c4e0895f13be1a543598c0d1166105c6078be909da22a42bec6550d95074e2c08193100a23348ed91d7079646e422f845912b219cc4118eed1a7620fc2be81b903a62f8c5ed8d7d116615145f28ee7057a477a41fc82f107e2f6c77585450eba156c773458188ca117c22c88cd23b2185433583cb23ae476c5e58bc3165a2f243548545105e06e436486b310462f443ff8623136e420450690ef109222cc3a38bd323be35444c285812085262e35d898aa3bf1574866855b002e013c15f86e10e3e09e48eec7bf0fbd476e35886c8a13719ac84d8626a3b3117c5e651d78cf61b2a4b5c1bb12d5245e0848917040125ae268896aa3ab20bc8d851d38f0621ea8e8c75f0b4933f6417882d19f9473e32b86c6a35720048d551cd8f3e0cba8ced19d239e47347bf83091c65473e17482ff05fa38d28e6c2f105e6391a8ced19d1e1e386417b8efea33b467470b83031e01472e174830105fa3e628e4c2f105ea3f128cec2ed05d6386a663cfc91ca60bdc7c54c4180ae242e39282568c87190c27084d718a5190e62084d9198d160e2c184d309be310a2c1c4db099e137462d457d8c2a15f44db89c1210226142958a0d03ae160c42446298f3e0ca22bfc12302f515f630a86430c5215fc0eb890b0a56261450b857c8aff15fc2c48985141621227ffc6a90c4d1cd639b87350cc93d3e38b919c896f0bc417e8f8c86ab0d5425b491d9e9e3ffc48e8ffa9fff101c2058f329e9f3d3c7ff9032a38f1c841928256a38b20143549142a38719ac3548805105e450a8e0c5450c4946fe4dc83a49603201458051bd9002430642890c1113133ee416882f19f546ee00c82e0a373119422f81aca20f151488351b7863a172a7ffc4031ffd46d616b86fca36718ac51a51b18cd61ffc3559142882f128c20b51af8cae081a8d6d0ef131e33ba8d5ca1f12e946a667784d303720f5448cc8311231469e4178cef09a60f5448cc919145d436e86d894aa34b15bc2d3518b8ca61b0a896d18b0b411ae640c88888ac7358c359879d225a158a0d9c6b90f3a17620d6c1b3003606b28d1c7ff108d468600c80b2a33f033401849f9819a27e28cec7151111466e0988600a3331ddc1bc82e0a32f1f043f24917922e17ba8cac851116614828c9c6930d85464642b84d71131463e06482e0a31b1f042fe518b809e439a8c4c4ed230f1efc83c457d8afa21228c2c6530bf1460e2a2900e84db09b4018518180a6095a8bfc71d0ed61bf28bec865092545ee8628548a2f30b6424a4ed19fbe188476851778e3e157a8bac82f109145ce0f781270409441e35485c9220e188a8b8c62313b2210a8b7c853139145b633e8922942b271450a516b8376265c8b4c8310c9e28ba8b3c9990b1945963768820a2c71c8c2ad4a278ebe169a4b8c971144d458606280f2a2bf197c2d3515d8ade17e204bc0970382078a856c7972159456e02a855ca2b31a842ef51578e4615828aac5671989454e08e8030a2a3158438f85dea29f08348a6c125025600c23d1c0710f4532e63a68cb8a2970fc43fb50ff906243fa8a4c72721cd451e2b78134a15f22f485751458a16081a8a1c1a70c4d450602a855ea2434484518513f818a03da89ec6ab03262024313513b80ce02ca89cc505226544de0599135804606a2899c865115144c651781b90c9d245e4bb8916a25f1934423512d8d3e177c895c5d900aa1582894c05101e5449e41a83e70fed286e33a8a1aa24b1bf4891c5b50f6617e2890c9770bd9442e41688510c9e27145178a23142a442a88fc851105a225a290c521131e43ba88ec6150b4e16942b2854311b24204311511b804e06a287ec6ed103d12c62588622838f071c87e50a7a14e188a88cc0210165420e84185f50b71445e2d985daa22b159c2f55113809e1572888c5b10d49443e1e680ad0ebe05f40bd85a500aa286606280fa839b073450c510b912e210c43a87a90e8e1dfc3f0510992f217a2883c9a7137944164b0896a8d1f1a3c5195103838a00c2880c82d21ff214444c50fd87ca062a87cc7230abd43664ec8622905316bc2fc482390521b94411443fa0b610fc1d650d78e0e416a4e5c1c50315237646e89caa13f215c44c5093819203ea837c05b0e4e095a831c859114d204640888a6998b16b42f44cb580b2157a63dc7190ab528f62b785a09457012c0278638944301b43324a1b8d5e1b0a50cc1c7006128462e385e913522682507c53b20dd282665a8cc48e93086c3a44a07906231ea1ecc2fb07b127fe1078b3293fb19b483142378e2608da3a8c2250ea127e61128a3c87630c541d842478436091a4f8c2832125279e10f90d693bb0a1c84f49d3843a44124c6c22521b1097610d825c8f47088c3d143df843e0f7a1f0c21f07c1098610d82608593087416442cb843a0b2a163c21d058d0b3610e82cc8a9314ec2a4454b8a76152a2a6c53b0a9918a630a86288477086411d45eb8d76) (ReplayFast.packedGroup 6 0x14f42a081b2a587180c8c152c18a8214fc46d52bf8f3e22227adcd7f1b6a3c5413f8f5aa57b0abc95052bb951a1514547487f822e16dc2fd48778d5e18e229bc8b50a6d1a0e43b868310fd4986066877724c1174602a871f0ba11ed63dd87b50df94ae639c82970e36094c00b8274a56f0b7416f8019254d31be0838c6ea36f03248db52b5844e089424b52b38fee1bf2958c2111669277610d89dca55f0f8c28b52ad80d602c2955c6eb05c14aa600e80faa44b014c91252a78dc6094a952c2a70fc14a8e06482dca5431c6c94fc05304a54a76221929b8e7209ca94cc71b056a4a5e0268252a50f0aa4943529581124a4e4758926a52308445b0528f8e7e09da946c73904ed4a2e0358067071509b6168826c98bb318c2a28c5c960f2b5c25f8b06a4ef49dc6344cf189b233c2944d0c7068d0f6638583d8a50f1ce40358276a14b41b48528346a50b1cfc139528380e209c2683d0e70b41333e2708d0695e7333c0828af2a5031794835527f809602d293ec06b04e9323e0358270986b1ce413a4c31986230d426d8c8e9863138426e8c3098a7133426384c118a549ee26f84d318b149e6031926ca4ef134468352758e7e09d21a6c34d01860b22939c37b027149c63968752a4df04fc07a4c938886145a648c06506ae49b2619cc9118661334649526d8e620982820c0c321b53fbe06690729f6f23a44a64fa38ea6273c49a4f8b80ce04d221ac73f20c10cd619a8fd51f160d3c7f74335866a410419c8fa2866b0cd41a18fb6886710d43268432a4d703341bb82e0a18b01042a490c501b549a601c905aa4cf01dc03885faa4cb1dc418b825ea4c71c3493190b70f0d498e01f905aa1b71da419c83a721b60b2292fc06524bd49861bf82e098ff0e9c63f80dca4bf1cbc19e90f5874e43d4130525d8f56226a92dc7f107f54966024816b2409495e3dc85750bf1495635a85af0f3215642ec510191664402929c59d0e32013c2b0525187921f82424c82f0e9a2122927ce471e1e0c347e2524d85be0b94064832ea497013c38c859d0abd492618c805301f5491e1b382e0a4270ffc2164d938e3e1c8c4444d7f9b260a2c142828f1afd364e909828d0502364a909d2131b05491678d83091ca9490e78c83091ca532a665480f4a4831c942138824a47f006c07a523da47a3e5c79582e91f8548f691e82eb05fa3c1a91ecf1505e23e1a91dc777231d48e691c8f2b1cbe0bfc7e15239a472393c17e8e22a4730c241818f14a0bb395c82e8e10a46f48dc79482f31cb948de17b82f11c4148d67ca8e3b06123c1290fd235243e38d417a8e1aa43f0bec90f52359cc23cb41798f98a46748cc17b83091e1148ce71f82f11c4948c617d901aa45f006401381aaa45b005c01181aaa4570a041428f0ea45300ac00f80faa44f489c9148fa105ee39b2914c2f9061e38da913d0071f220bec72c52258e42094a911c72504a148867948e5d05fe3f0290fc30d1e014876029824ea437074c2355219a3f211aa4e0c01d01e5257e4e0895f0831485e1b392158eee0b7a909c2871de14846156824ea41f1c84128520d80a206c23d1c73f0f45482e73288411cbd48263af91a4a13f20b484f4127825a049c018520780aa481606280f4a407032407a52018446088415f51ff80ae18fa8fec05700b618e2408c88d1022222a8fdc7590f761f928fcc1d323ef19d435788cd0d8d47d634a8697092947ce1348744931f22cc4288847131e225a8f8c01701e947be1188278a3db19840e485fb23d716dc01851e98bfe17f433086a104190cee33b833aa3cf0b843bb87710fc5479602880550c7144263d585670b5a442444f50859dd642128f1cda103aa3b1a408c859215a20428f0c715057d421684290879dd6082c10481c9210d477e4c088ac822b045408d8030a3b3027c0498030a38f014c8e351d1818a04da8dcc6e507f146be3a989cf1251465634f85d8a27707c410451038aee04742fd50ef815a4742775c1ed038a081a4e5c1ed139526be0f384a310a626ba774c4eb04113b563a9808913cb23ac4f24d7d83da1a924fec04901e917b62d685ec8b031e7c446452b859e123a232c67b144d074e46681d2882f072488141d388b2117c23291b903a62cf46108bcf17c2105c4048959184d105e6108bcf032619b48ed91d71826302c7ff89c10a5627f436485810d66208c2a2858b082d16062c086c89aa7151477349af87aa13444d7896a9aa3100c76a49038cd619bc5aa483f8d66240a2c0c6b310463ba20e9c1d30b02119422c8b3b165e18543358805105e0f2c46691d723b62cd459b86a90a8a188c4db908112c216a4506884710921d1c6a88b31107e2c9435f81bb130a159c59c86c90d661f9459f87bd11662d0241fc92b107e195c5a0895311662cfa6a8c8cd105e25ac592883f1682134c42b889f0f521f926a3c8c5107d34ee0dc81b716cd34de417882d17c9235e27a811f041520fe41f86c70caa195c46b4a15942a212a69ac32f213a0c9a696c67b0b4d20fe34b869509f2255427c88a88bd346bc36544179dce31ec77541d387961604232845f08b2074c5ef89df0d261a5434b86b31046308c40088cd23ae30248ed8c11082e15942b38c190bf220fc3de8ac3184a18244599052882f06e441788cd23ae30248ed8c110ce6105c56186cb0ca6195441f8c190d76))))) (q (q (q (ReplayFast.packedGroup 6 0x4e964608c24a7470634853408f8d5219fc8eb88c115922f94055882f011d10660e1845d0831257e05583b3260205f220cc7ff0d5219ac33f91d711822b245c980ab03c60634313895f083242045d58a0d07922114145828d1b714e868eb80ab011e20b44608c2a99e3137c678539fa6be4e6a36fc1810dbd4e762a2939b8cd61aa431150df9076437a07bc31901ed4e6638f855aa72f1ffc9925395993e17e29c9c56f25ed474e35684ab23a5206640c88130df92ba6574835c931316b40828988a723231c50d51718cd645c29bed0cd26fa157a9c7c8390a124dc29c6c77b0b714e2e30285c8a71342243525387899a44022c6c99d0b1944be4e8912e931318142f54945928a26229c2c82f25c5461e28188c1230d4e0e281918681c319d407053818cf615bc2d1537f847a11b2405c53f101516064638580a6fb1c7c194537b9182286a9bcc67523ca4d129bbc8c109fd44b62b7867b225a46929bac2b908dd4dce41c850901754dc646080baa6df1f043f0536d91821b229b5c6d51182229a9b4c839114d244e4e38912a6cf1fe46f65365832612ca9b1c2e91e654d862d68a4aa55f125c957849488ff214c356847ea6bf25dc4de535d80a64cba8b2c6e122c94d6e1188276a6071bbc37c883d2605450e3359142a6b303145a253578d7e079c42985bc968b019c0994aa9968a020c5545355810637728a4c05b2291364e6c9855aa6a720b442b84d91a554d46212934f80ae09529a6c37b21394d2e0c283fca6931fcc41e534784e209cc03a8230a68b19d407090f910ed4d0e33981b703ad4d0606982e4a67f1dc4171533d844208941935315918a13b498a86c693e719ac4f9533b80ce02c277dc8511df513ce46280fd89e603f299cc6e30de6207a99bc83911593bee77d9100a66b1fc441049938d7e264a2f6c7ab020e17b2999c5730b4d4cc63b882dea41319dc90453078e42095a8c4c8c323111a0e983884681ef032407b4419895a1064341515387323a9a4aec11722a510661158a2312ba1062341c783095a1a0a997c72504a946f641691bca65b1c7440f532b9f3e3e3417e8f0ca653216444653278f82048c2fe53258e9a1aa42a290d8a64703341c75321825e00c298fc4ed20f14c7625c853888ff4c7425282c308fd4c76429931c92e30924197447f92e211fa84fc4d9213d09b61c7826d07194c7625291d2a6370ef429c531989da44ca98bc26f0e894c5632a9132a62701ac05a45bd89c64204356866b0ffe188c2de8a4a90431c944105311891e10f41c445bd8b7a21d2679c9f71089315e26284bf19e5314e6298c5718b54c3e254880110f14c3600b80190265469633d91a4a6170ff4228530990864c1e4fb8874a60b1d643ae88d29ffb3c5c3218f889f1f3ecc81682f11e9533ae417882d19ed339e67588010ffe339a675cceb100a349274eceb11d2a0bc474e447388e63e847fe8477200d11ce9828f9908e63e3a982c47b08ea3fda981c53f0c321992980c0e501d600c2871c679033a438a86cc66b21b13ffe1f492fc92bf257c7ff4e0d9ca6188470652ff8dc61bac3b052fd837a062a97dcfbf1e220c2c7ed4cad8cfe02ac656457f877e15fa766cecd0a46147c7e6cfbf1f9218847654ecda5f614a47ea8ecd0c423f3297dcedb2002188480552f9a5f2148c28f8fbf1f8216fc7e252f9a5f214a47e78fd30b7e3f3297cd007200216fc8014c9f8ca6327a62bc4bf18ad4bde2d385a3238b1c6487350d180ce012405a50a78cfe078c057846693ab19ac4ea496d945a25b423e4a4b8c2a1aa44e3484d94be298401847fb949a292c01844b18962163236fc8030ff60f8486886de811f19ac40291c5108e063450681e321021984853408d811a00040474845908a191442652f58f824572979c82d0d5a200425483d6a5e322748b7c9790bd9436686c884c9327079c8b7496b905e264c4b552ef838202640f141a78cde1aa42a28805034d4b96260849f25c94bb62809066a5d708241058697239d4ba641684cd07ad4b9e3ff866b105a133486052e5905a1aa43ff83d6a5c71ab4970c5451ef54b7e339819323894b7610582090cae4b6e34b86c4a5b3130425d8be49b2f072c6cb49b98d5a1ffc2a286d91372188a96bc6530d894b561cf849d0a614b4e35e85a9130a1a1c8f552d18d8a194c32b85fb0d42081293dc6a92381315e25d84c118ad498e1869262a4bf0a1492f498f905a263a2b1c8c70ac53d6e3498f5aa2eb19cc8ba5249898e49ea8e4c1c50409190e17491c88b07190c449858293ff084c4ff5237916e48da29bc8510a6d491e3bb9246a42303249245145809a4842481c673120544f60e59144846f19b489e4219843208da1d8c225076121de33a887692a719f44a94c418856310291bc857098247aa40dc85f103547ae4168898a10717fc2fe857723d520de41b883311a61b544554a018c2e28027bdc7ff034f069c3114f5b819e420a50fc82d143e0e92508c5ad14213d1e0f882048967202425986269df728b427188749bc714f42a08de29bdb19d43578636990f37b46438287051a3bea77bc2ad04a537b66f68f7b04fe3d1a6ccca3f041e28ea4f8cd7f1eb627c477b82891b3148d691b9234a59f35646af82f11ab54b36114921f061648ca243c4870d494b2e23592c989de14e2963d24d06514b1642f86a48367) (ReplayFast.packedGroup 6 0x185c2d7925724a94c862d7925720ea1e643c7892ea31b16bc8c64b1b82122c6a094c12926414f7e4c889e28b27020c2c953d38b5e45729c4d257125d495692a93888aa316bc92b856f224624bc3cc855120e924be37e9089125d4f162ba85fea76f15bc8d153b59bc23d0413f8f72a0e341c410053ab935a26742c75387837a066c0f1538581aa05f29b2c0cb01f518ee31d863f0cee433241bc83711514d5e38f90e6a6a7194c2fd49ed849a27b2984c98312694b9e25f84cd17e934ae4168d2a83e7015c127408fa1da023a0d1c19b03e5017633f81a300b94b8e1d993de92d719ac402896a98af133462b52e187c64f4a969c28324f147ae5e98193184947061138225091d07e622188a8811f023c0fc8c00a347048c3e085fe90871a5445441f9908645b40fc511d8f4229be1e4832e9087023c5fc81f90cfa428c047894f14de33ac5fe866b10864b8c5fb48438cfa1ab4055866b0ffe33ac35f8bd7180606ec4cb911d145e1d1c4214a6f83f219f44a786ad2146023c0e1845d14de47048d18bf6a38302ac0f1818d17fa46c44168c028b1f159c301858ea3472ff45c28c030a8a1d34576c82d22e129be0fc90a3011e115c67341f9811e07e45994a098a0641e2423c07104ed1a0e0dd84db15d907e604781f91801179e02881aa8b572144416930883f319cc04786bf0bce1ac450491a310a220b4537910103f21ffc35586151ef61a0c42385430efe282c2ec85ab1391468e9d08c029413428c0478bfc8bcf428c0478bfd0ffe179c5048c0310a214845eb4a098ce623048eb8bd717f24e145fb45e7811e428c5fe87ff0ce606dc35f8a0926ee300c428882d14de440444b81f9108e1ea43558615141628344c289c90b7a15942d585e70bf2345a537c67314dd282604790a317fa19cc5f388531412300c41684d9113229be51789d123452826851883911821b248eb8bfd17f21a545fb93571412229c4d58bfb0f524552535c8a9114e1efc2874a1589aa33524f9ca2f10872744421485581521fee1e6817c8dbf1aac9b245698a9e176a262c815224d023e1098573158e15cc10893c5167e023c26281a518461aa433586150342063433e85bb0d7e253c615882d099a115c5f181bb0ad202ac97b856525a628544db8747275618922b4cc2314de29ac2008c0d0ad2118c5c844c58ae6084459f867d278a16ec5378a6b011e1004231845717222f8c26293b9214630ac611856927c630322b4c6a90cd618540dd882f0d7e1d349928cb926a628545058a0d0ad225842d49081086e47ac8e088550dbd15ce10882130ff615cc552867d25ce2b0c4afc6af0d8915ce3fd9387145e24544e88a2d09c642044288211011e428c970916d12be06340d0819b13e630448e98ba508ae2f7c0dd8573274b118c5c6457397be32e45038c0917760ecc2b9495fa70e28bc4e8882d08c6115c9ea867d270e28bc48a89d1145a138c42884cd105a2f7c52f8a6118222e340dd8437140e474c65c83d317762e94604909925de1a5c97e895ea5c34b9c59d49b9809e05f23fdc21313724b843fd8ac90cfa248c55f88c11436475c9da47fba5c219f44dc93b7031a253c9d291d517c915ce8b6867d01564bdc0be8cab0ae603943fd91d510994ede4dc92e122da19f485193b727c7475c0558c9f1a5a168c97b80550fb605f29dbc94f276d4f8633792e2a76f30949db8c168db319ac35587ff20ca27dc36c4cb98cde32e29d6c66b0ffe4192970c9b904222d0459793a1105e084459b86ad1182253c50d91d70cce2cec9708b349373023c22b821116824ddc59888c12742253c50d91d7166e199c9d689b916694f7e1678326a7bb15dc8484fff984630342a28c1483e707cc7ff53db8d8a1a5424b52a79182475a8a8d1510bb5337602980c906324a9c1704af999ba041457c53d981224c040bc53d78ffe1b622acc81d0ab218fa9d2d0a3274a1b2a9eac66b23454f4641793d0a7a713ec29545b9819616e29e8c18d23614f3e604860318314f365ec860317b94ed69da8ac2a79702b40be53c980e204ca9cfc545273e45522abd1e501e901762ab8a2b23ca47f402e53b3a6da1ef434986950bf2197c45351558c064552047c08f27664f2433e8923179527ce35589f2a7934ecc1088b2ca78f084c55f53b3811e4ecc10893c4a7674ecc851880109524f248b6821116764f1c5a053c9a766428c04784a91002305c60893c78d564ba29d9d3b304224f1c8b68b2ca78f023c5e593b3a766084404793c5982a45b459f53c38a9e19dc40580950b454f0635586d8a76712a4400937b10464eca9dfc6b125ae20a29dec67d0d894eee2ac8deca75f03140be53a7900a21129d0c8c123b544be5be83a115651066323912e811f428c20c808f10462f34356880109524e9c81944199846023e109821127424b9c0478bd327722cb2047c823042608449d092e70ffe12a4819808f083223049db44198ffe10bc46093af1681023e10982112742146c9738419011e11a220cc2111046084c9d084a925ce4eec20c8b40a7771ffc25493b3918240ca9d0c6a917a22cfc563867d27424eca9dcc67d129d4ede3358be5270a303a9dac66b157a4e1455b53b3981a2f4440281a7264a20bc5c8845d17c54ec64608bd2a75f2f94607845d264a2e4a9d6c21116754eae2a185a4a753084459f53a7a5d2)) (q (ReplayFast.packedGroup 6 0x1d3e38285850a924f7c3a7546ba82204e2a34c5fb0f8d519e38c914086db0db493a48ff8e5a1d4c4f090b5069627722a6c7310bca04343d7898311fd065e310870b0302065c3c1854c9f470a1c39785890e163e8c4ee4341808a0d02a32c0630e5e0a1c131546380d2076c0585461856e07742374ef7809a3bdaa2fc5c102b22c42a2ecac501ae304aa2dc6f30f4d51661b593c8a8af19ec8c9915ca7874f0c93d51ff80b647faa2ac11f1b2d514e20b8664a70b4e142e445ef8ace181c2f754518cd643063ff882d2181505e0338049282d513e28083a2a89b216c89353c3936e26a48aa5107809202cc2b4c02101e9154e46586c88677181c88a41a98f56227a0cfc66f0ffe441a076c5451fad017607686a10d2e0cec2b4805d030606a407393c3033d03b635086970aa603b42ed544b8e4a123c21190e8a69f1c949a74b7d97062e4c5be84e109ba2d7c2428b80a89307c4432850509292036398876906962032a23d4471dea0a1c9da544784520a349da4fa5916e20b444e4da79f4a16246d354458076387aa21d0311f3e0d2c7b651438a1a04c4457869f0d461804330820ca20b20b445b8c7493871aac3ff89c298ef21ac2b94c75900a450a639cc790ee20edc1714c51818e03d2580cc73160126ee15b81e292df186c1fe46858d52450a23ec1bf04091066429880109520f5441784190d0a4c3c8d58a1d0c8e441220cc82f08fa26ec20c896e989f31cc6274b0196023142639cc7518ee20246394c759002201463a52bb8de60ffa691d2bb151531360a481431ab92c063ff8c4c8b7316e43524aff95fe2c045614ce999ce349c691880919d151061118225071550fe6b581551bfd2c063ff8b0093ab20b44ea543d89fe4f9c90a88a6a87705b41024643a876472c3218f7ea8773c3c79682ef1e0150e60f78204a86f0abc49646b98f2e1ae2a1ac7b322b950ce0ee804b056e05bc99d536b837e3d1a890c7ab020e448444b489190b21acca06888d1122204c856936aa8630a8c61a542f8f063982a16c8cd23ad245e2b38916a857195436353f189ea4c6a9a2c695191525b61ea896d19dd4a4e85687cd20c526c665b891b8d4644f2343c6bf135a26c4327891b0d0d444688886fc902f19f440b86c4a46701dc13a521fa05e3ccc17a8f9e8ac71e7446386b3111a22242b1869f27e1481e3cc86fc94571abc515934496ab03a4078803096270b8427482e295c70ddc39c906095532aa4571808500fe2c4a554caa916a9445e38c8560869b1d9c1a650df8b7e161c2a450b78cfa1b2a7fcc65708923b4a790c1c30cfe437a78ec9830f5d0b2e3b382ca9daf1e842ee4ed3801e09dc03a86649d8742dc11d454f8b3a153a57ac1530bca2bd275ec7db0d9515ce45c8572882b008400c80b48823475c3b0440b9d7a1054205841108063b5a75ecebd1d863cc42068f1c9d8710142098f209d7b3af475f84071d85102e20a8ed308163b8a20ac415081e10247fc4ffb804200640584e17a43e48cc18782f91c2d3d863f687f308593c8e0f0859f01713b9601d9293011126560618347021a23f44a048df8e0e08e2406c26100120b223f5d20724b2168a2a7c7190ec107063e087e2833b070408c820480bb02ac33f86b50a9e0cec02e85a3033a202c0739116832f060431087eb032e237c406454d832e26542a64ed988760fda0cac18103293b1613f82891ec1244e4898ed91d8a10147914ed9881e100c76c49139e663b942048ffa8f17008c0138136830f0fdc3c5818703c5080610085ad12254a4e9498218a853033417254278a0a07c489990790cc6498410654259446508e4e893d4a8430134a0fc71b04a9507606682dc8403079c0dd84d104014d3e215934e9c33018401a81410111328e70c8ca2a837020ca0cc60900194c8e16f932305c5505e0b580c5016200c45a281ed25f950563bc82e2a827231450d54118bf217f42bb8132a81f008413a524f884e4cba06ec0bf01b93896032833d04c1386670c8e2505fa0bfc7304e259c323944184924e9c330c2c18683011c8d328e7128ca31c320c3c9274ca3860a328a712cf171c4a0c0c796540d90b21acc45e888aa7cf1de416f41a9830606a2968c51b116e023a341c82f0d05486690c84689467048496886930d2e17ec44cc66104091a3638a87608d131f049f343dd919a476a09dc13b113228bc519864f07ba1a1e344820082771a34343813b0401502e0df820aa813219445354078ed20d3c16354058036005c1fd86ed04ed4ffe22193fea8070be44e95401890241ca9ffc381053209c29fec2151739486e3d4939e8c8b2024259c4b30c8a0f5a3bdc77b05c1315e90d846898a7315c62948498cde21227adc6a11eb530be27b8c2ea29720d48a5527b8cd249ea868c16b21a14bbe33f92eea39307b48e453418ef64d02885c6bd221544263019108a3db07148f6516b8d7a45aa257c603095d283e01d8a0ea7f716c43be53f988461fc44134cdb820a040c66d53f78926125c1bd8516a7eb1f542ee4ca3860e386a571cae30102328a9f9c05704ad380e428887a994b380c0ab8ea295cb2b940408ca4985f230c61753f18e4617629f5c75b27d503de02980f6a7df195c2284ea18736040c75053ed89c244029f5c7570df94fa63d085dea7cf048c9f14995920e26529f2c75f0b414f8e2d785fca4ab) (q (ReplayFast.packedGroup 6 0x131c8604a938fb21b2a544ca430cce198c28288c122652a1645c88b7154529064598a948ccf290c49d8a4303e2186453493030cce19d4520892b20ce2a4c5478a950972524a520ca6914864c0c33a867b0cce07c430c8a5114ba4bb483384b9148212e453a88b9003e00bc015802521822132520c6bb14822a7c5448a8519fa2a64551861503721eac2b3864f145e3e92528ca43037e02cc528867d152d29465218b1d016702cc52846398c6e10ac31c4a97890a4c0a44ec7ab099622723c9ca970f252a7689c8a978cc624ea30cc5410c321acc9624a818d5612a49e148d78c423b821c3c1f11dd102ce0598a68836712e487940b38366233485b81b3119a297437c86e7070e02cc8eb91db13be43b450d86970d96207c32b88d714b529de4598a9c91af33cc53b8a97153e351c46b86d3040e214c5508a8119f612e48844cf394b228ee29e86030a8a410c3ff8a70816728fc679801f004a02cca5181b314ba19cc52d88cd1436528c00f802b01ea14f4017802514b2213451d85450c0602046b081430b1d0e1e0d98387079e36621c3cd99070e06cca1688cd1436007c012817d03a602da1c3c01f0366233450d942d07ba07dc0159229070e03d2377c1d30ec10e1e0d983c7003e00ac37786e7004a074c29c8761016e1f940bd8387027952864668c8aa84b3e547c282fd1e094f061599350874b50949eb41b383660e9452a48798ffe21e2679c53d003e14fc012867b27ca52a21d2c67b21321ac44a783a514b506ce52a81b314b129863ff8df6836714f437c86e70366230450d8a6914c243b4538881f11721ffc829904d2782161467941b383660e965348a75074a4d9e8768a70874b48dc51684e3116e14f400f802f0056009424f92e50d5a0e949b3884c8367007c017802b004a528451f867114b629a453a81b3116e130453890c121462132a56c11f08f9528e29e801f0a8200aca514ed781de3b5aa55c6790d6e18e2a54c0b10b45529e4169108a94b1ea49d54d9d90ee31046f6487990f2138c6ce54a38d621764a5185daa7cb14f429f867b27c9528e3d080f2a59b142c65b81cb035d385e9668e16a94345b452d549f934226dc2e3886d0c454f0e40484e4a757151433693c322aa07549d55169837245a4677549d8cda12a436f549b90ee10a46f654798cf251e2a10c2b5284152663b8926a99bf041466f4a7d8f3629f2a4bc36b20c152564c189428a9b1d942a653f982c6162c04653858e4a4fe28f8c3131ded4746158924e90eb509443a51bd9b5a26660a78d6c89f3233427a9451143613e425c86c90d662662659c0c523e247422f5cbb5176e15145dd458f8ace15142d6858f196617aa4cccb2b177e2ef433989989aab22cc8de48d98d7623624e3cd55138d26665e094931775236630185670c2a1aa42a288d9130a268c4cc9384a92722cc86051b9a3720952a48cd8505063bcaa47c04d016d52365cd90cf1729522e518897722a952261098b60a31b04c48c65487918e41daa26c813289952162a28fdea90743b45d454818d421762a3fc01904ad4ece46093b2a8f3069431e54518cfa2592696c50d173f047ca0549ef973e27bca3c942d173a34b4109843116c22c741d18bab0972358c5d38ba9214651445d24d2da85a10c46968ab1256b023c5d34d2da85a2d8455881f1090a06fc6b7863521321a5405590eb1956475c88787db08ce34b40d181a1256a202aa3ccb9f285a2e7c5d392a7173e51e46b18ba8a8f32e748758bab21462e845cd92e5174951d60df8207040a047c28849ef93de2e7a865c1312195234602888d1035527be33d9475173a10c48eb8d6311822e9c85186c516522ea45d58673174a15cc8608b610972131c4f78b98a8eb50b45cf53858b1e01ec9c254738a164cdaa37c8b10d954d0e4c289b7273908060f38200a4ab1ac4645517fa3fa242a89bc215165112c633485450c06159c25850af86ca50726bec61d1af9330634a877c99771f9c8bf87e4987b06e4503404b809644da2c6c9ad108216323aac7b10ef91d063df850d0eaa1d044554c399eaa3a7c1a48f7e895f15142574b9788864a125a6c0590ab9255635a92548e831a8c4aa41df84e64a143a088ac83b3077c0ec866496971c5c40f89598dda1d82218c43128ea22c44ac851b08da322c359946e92b32e74218947516f622c45d38b9912b222c450d8ba517521ffc8eb83dd173e2e84514c84913b24e7245fd20f24462222218c431116228a45a5845b08a610c445f8ba728ea2dec4588bab172e2ca45cf882d0e9a286c1ee8ba528e62e8440286a921352d2e5d3843111622e7445b8bab0d6642bc5b0821119162ca25a4c3dd0f4d10c661c8b9d08b610c45a48b4b116651ec5a64c3b8d2a277a218cc39173a22c46608ba7086230ec4598c3d28f21b22218cba91162475c50d845328ea2dec4598cbb173e02145cb8193046e10c49a1547d8862075a65dccbb28f7277ca3cc69509e533062788cbd93de1b2261cccbd28f2142c61c88b1216e3302a3cc8b1197a20e44548cbf8d2a1b2265eccbf116a22dc65e4cc1974e22e41088b4a997f32fc45c8cc0987330e445c8c3aa4c7170c93154779436315aa3ac8b127be2e745d388b911621b243598ba890231adc42c8810a8e7064c5d254719162322aa37cba911722e9aa36c57b27324b0a9efca1b03a5) (ReplayFast.packedGroup 6 0x32c00551df872e14c2070cded196a038258dc50516354616211932ea27b033409b51358fa2169a24cc43d0931416e383828d20b50b263b4834b0591446e242846c87db0fb43fb50d3844a452c959500d8d3e1a54436d1850d89218e6e78dd110da372a36ac86110c61b548ef4c3b802e44d2550c7a101de177a48dcaa11b29219650d81ac8d8f006488d44bf837e0674869445988b22c9a05dcc3b118202ec25f9345166512fe05d84bf18762f1a25fcc3b039e403405d885910ca1a545ff8be7094612fc33a846912362dac10786c7297a2aea25fc1cf035a12fc818c19317f9403642c80bb1876300247ac107177d213e4628c8a897f208c6748ee287f3006c05a40bb90b202ec5e8903111ea1a8c89e80bb179e31dc5b240bb81761a8c89e869507f223d205dc0bb097e228442786951916286c8068c7704222cf2806cb75164a2dcc45c949c897f12fc05d84a923c22dd445c88c12019478663b821127722cf2550caa11ed112fe35191e1227a20e425c80bb10ca12fc5b484bd26e22d8a25fc4bf18ee2fc2a21c73d0af14ea65cd84bd172940c634a9030a3c31a5447a90319182322a526c72123c10fe60df8c8b1142081a05dc86510b252d4430869517e602ec1fc8be309760f547fa88a1191651da05dc859184e216443280bb177e52d43518695206222c49d98c1d288644f428d8b77027229349d4544390b221945f984bd0d461a54a21850b16ee08446458b3ea8873aa40848b7703960832818c85910ca2fcc5df84bd1182218c432900d088622947b6903128860d5c17280cd1d6952e65bb821308f7023c56340bb90b21a8c28480bb1722117459f8211297102ee284886501762164351847b158e084ca5cc6d116ed370e1438fc295430a34779447b84f62fcca5a847b16ee12fc13783b3175208ac7928aa1297511ee0e5811f041909be7b18fbd04fa0a141418f25200a50846e140bb8a1220e442c886517e652d428d86a304ce09bc224843d08f62ddca5c80bb184e52f6458808ea977093c9078053244d52e642c886517e61a8c284826704de112421e847b16ee3eee1098ac688f72e441069497023e0ddc56383a11f7a3eec23d8f7ea96f0e8456354b589362fcaa59c49f178925be30e896ea25716bc89590d4a29f0f6c87f4ec38a02453a54fc55d153e156a386c70d1d861e1a642c377283930b664284df185952c60af843ea95f10ec1ff54a98ebe156aa51cc0111662ffaa3cc345074d51c661588b7184d517e1838d4aa88b2e645d584df16c150f61428e2492b743244ad54358e7e0e0c13c5401853649f2712c72f1c494f962e08c04a7bf013c9ab53c38e0e0a043978752a73b002406c52d3867e4b4a9c6c6910ca21b129bcc06102960222306c549092218321b6c14706d94d663988c9126134c243d74f898bca2c46648893311fa043256fc5870b822b7c3af8b109ca30bac7304e339ca23e2471982f91c8d3e2618782fb1efd39467288f8905ee3f129a1d0cd269e18da8d7c72d00720a342c591af20b54c46304849f201d4156125832c9efb3df482a82871bed266e334899aa0a31a4c2fc504ba0a239dc82285c320954c3e2c3945ea0a34c3c82885c11d1d4c3e2df85c51d014c0e0668132964318246ed4b1f963e22d459052c58a1e4da428a480f8802203c2054d259a26151469250dd8af645da2a6c769069649e486e82c8890f1224243436d80ca1532150c2a106d915361ab80bf0a9929e641a8a78a2fb06140d54e0d9c1a392a58dc1f122f92be657c810316354b063ff939c86ab16242a5423b86aa08ea7fcc6631ff14a4e45d9292932b0d444ca44199172106257ac34515e93dee3558f7a952f058c54b44b18d5212c23aac8630ea928ae33a8a2aa57b20e4a1e50df8e16437a94ec53527bd2e5e1c18b96a4d701eca22522982d64d62912c5b528693c8e15e8f2286831c3c1a0511f9166447a8e8c2a72539452e1be94009eb71a647ad5143809a474288ec31f2579442e192922481a7034c9c6477b81a61dea884d2c1016543061bb90610dd649aa821c8b322153fbe22e81ac84db51041364fa589f64c427bdc66b1ef525ce33989729ee722e44b94efb91663bea77ac8b9261d3ba6077911c944f02b451345818d661602678c6af26f125e62668cf0912f225c4bc85ee9da301248b04d9990ce452a67dc2b3249d0db6035836c99e7015c212824e8a33144427c8518886b0e1421a4c659da23fca631cc6318ca3c4c1428f4098cb0a0413e8fe098c73dcc7ac828b1de92a8e08f941c954309441278a9f8dc600641714209a83a0b740f78208953319fc05281e2952f05840aa8e4c86ff0dfc7f74a89885e11aa542cb7f04b62f0a52ecc6718c61ffc63247c58f8a450a52ac18d1add294642c88bb11552936a38808e947722c485b46678ff21ffca3c8ac28ae713a41dd85388167199c5348a5d016615cc52d8a4d14b2007c37c802f00561b9c01288cd1436207c51d884c949b50b40594a438cd6185435d8567268515ce1ee80b394aa199c0598a690ae629c2333c6670d66277c52a466781661acc4638666947f1acc42f85808ccf08446458a3e8c33195483140b38166290c24286190cce195c36588cd14a918665348a5114862a2429e851b08d2526c0f8851b08da4f9430c8a8514ea007c017802b004a240c5268a71109a)))) (q (q (ReplayFast.packedGroup 6 0x20d641d8834a9f3202c2d351258102181c00244c590ce131241ac65f106a44929acc5e506ae4d62343c687222931b68378d9c94d720cc5354c4799b6311c0838c6ca77720749dd548b8f56522c44e43e987d2272a2f7c1c30a0e53e22dac7ab0bdd0b5e3d982d70b6944562d69114a5271ea43f147b58dce1be43da5109a2124a4aa88c50d0f7e047c0d7481191762042300c53f0a821802a87cd8f0b014f769ee821714f544563019114aa1b0de43e35111a1124442a83c7ab291649722aac5550c7953fe08f86c90d2e1b2c32b8204a9f745bc362458f8cd2180c2c754ef8cfa4b6ca5654a78d2a1b120cec19d23354fa676b90eb29dd4b8e35893e8822b02cc08a519b837e18d451980b313ae00c40d092b28237046c08a930104924b8a3dac7b50a82466c05941b5836a4bb2895c6b122554f7609793dca46719941189232a0ff07c4280907e8da3141c368547f918241da386c0470e1950ae35890d48f8b0b8400c8252841714341058eeb01665312105c50d0f8a04c4331820a8f5b3a7c3d68f7e835f22b44558663035d44e689c85050cc62a0a9f6c049082a03d29d7d07306fe51fa9aec32929c20caa901c32926ba0caa3a7c72d0e9d46a634e8204a2df1a5c102513b8a1a2d0a838d173025a00c2232c0ad08c937a64358a3f290530fe4608a9c938f23043a049ada2de447a4cec695285517be08385ee92e7046403c477d8a0a44ea2dac5b50ef9245e90183288ae74ebc0bd44f5a8a215cc46684f512561b4e32b86ca89eb13d48768c2289eb0f746088573285a30246a38c2517de215c27a8bbb09ae245c56186091676020446686c90d2e308436988b3235237a49ea8bcc922f28cc61094a7183113d62b9942d181223341ee8c1109ea541c9758c19279e074c07f811f0b5a2e345619115135a267461f8c208ae743b45b98c23122e2fbca7f88cd16760f3c8eb950918423024612882d116615cc5dd93ed145e27444b98bcd08a62f7c0e994fa922f2dcc0f38c23167606dc1ee8c11119a277ca1686cb0d261a546108c090ca619544e38c25276630bc45488a718324f3c5dd84b90f52245a4e3c1e710a61ab435f84d9105a44044599071145a30649e785ad138d15a600b8568aa132314a84550baa0217e2a84c4ed0a71541e27a813125d554163048004aa070c5407c55018d3e1a8424940fd817603f2a5ec8511a5520de3f385d9297a177a36ac6d5106d53fea7f8ac2a3532cec8d48bdea9ff083c59d54fd872a14c2a7dccb9171953e6775914d041553de38c94c0a9eb13d429c54f38a161b5465b52078f1e481a4b8c0f112e11cf63bb873d0f8d53c672891b7096d180630080b2a9df24247744cb181ce32c2a76c7bf0a1a22aaa75c7ab112d154e3598552a6870e04830463ba68618eaa74d4e929d63cac1878e22a9d70c2c1868e5ea9d33a0c7a283092045539e0698486a687433431c463ba3fa4d0c997863aa56719f49594a7b8d6229eaa72ca4f14da127c52954e3a9662f1a9e2c7b927895386029941ea96b12a4a5a54b3a9662f42818d0311665537e733902f05f63e7aa12c17b009205e2921ce99079a47640bd400fa50a003c2ff4899824217f42ff86a111313ff6a66920c9e633d4413e827f29b13c6634b849685ff3c6479882fd05fe3992798d2431f913c667988f19060638a2784d4251ffa0bc47844ffd9ffa3ca24acc6e512b1242e983890b11115376885845f238d3896142833d0f4a3892a6dc017004203ea76ac0630e5e3b52a6ccdad05e23682765cecb05d23b22a6bc6530caa1d12a6acf9b068a3a6a74cc5411d313e1e7c38e4f05ee3f0a725cfbf1c960bdc7c154d385da0c0c7cb4847853a1ce442353638f6a0e22995c8fd12a1472e36686cf0f5d3ff6a1282eb1e253c267ca82e91f8112de99584b726c63f2a25bc4b705d63c6a77fc53f0a8217e405946438c863ff477f82eb060a3c2277fcf1705f23bfa7fec64323960c2c7fe54d185664a82a67c3eb18ad238e1f488e2a9970324a65536181920b8a7b0c5f917bb49843e0877b0bf512c65ed8bd917ba12c45ef481390be0fac4098f610fed266e354899aa55308943da9072a48b1f8c39987e69de33bbc77882eb1de53d467a88f5305d23d527a8c2fd05e23d4274cc53f0bf602ca728ce51248a0bf41818e2a9ca3399c79982ff1f951ed63e080b30f69390e01492a89c7f1aec9b04cc7998e38fc73282ed1f3938fe18182eb1c8535a671f8e99051e35a271fc285050635c271ac69f24ae363a719ce331c6a38fc1768e509c7f38d47cc83031c7d38d6182830705de38d2a66c027003603eaa65c04901f5532619e8f52a98f1c6c39087e687e71bec41a803107e61fda985c6ed10764c2aa62d14d210d530e16e941d28ff0344102463f8d6e18fa8bfc2df05ba1b8ca3f4637a2fe18daa60c7350ec152fe026824ea97b015488b54bb872205940a58ca4a1fb1b8487e46198c3224e2a3bc8610fda22ba9a5c23124f948fe013923e98fb015c9a586e504a930c605d84f2968743cc34b8c8a954f2a9ca3b8b42954f30c4a3b8aa69863083c5934c2d986230b463e547796be083c55753d588c247e405c53718d2a229a24cc443093141c62fc85fb0f5203fc838889ea68b22cc04752b3837e078a82fc6ab10a222d441687ff20be4f520fac2e10ef60b7c0fa86a4a3c3) (q (ReplayFast.packedGroup 6 0x3c8405a55e1a7fe401aa55d24f00b652aaa4ad49525011e9619f87a525a5577e064831921713b662408ed8abbb1a9424380d120e526668de899902923a7a918cf9524623972aedc14d1565288605b806980d22882a64cf2328c61cd261cd4c918715766026932e81e70b9c07955d7961a020c68954818d2e5202aead4912b623c3aaded5bd1c0205246af51bb84a2093c37191baaba7058c6af51598d2e456267acccd04b633d2addcda31b960bec6af43b1aaf64c7c1d8931f2b7557467b38f9506964072ae7c07122793e6e79782f51f355736ae690110b163712ae6c5850b0e3722ae0d5c12045572e6c28dcb05ea368aad9d5b3203557267c88f2505ea401aadec14302aa35b248dd5bd1235571e7588e01061a3a4aae2c30d1cb14aae138827300424aaaa04c8a728124f9aae1d07927ce22aaae0cf2b05ea3e5aaded5bd05020a1c6c24c4995f23122adfce9305ea3a6aadecf2b1b9209fc7b455bba82a22aaadac77b215e0334ada806f00e617e44958138ab73406c794830d1cb956de97f9428ab6b44f409985f90cc224aaad9cf9505ea3ca231dc6750c7551c699c90fd0f8d51a65c895b3177d2c8ea3888b9116a30a258fd469163e22e445b8b22ab67096c5f155b184fe36b2ad7c18111a956b65a08081181d56a60108019016d52dea5b8c00a25f56a4897839b072e2abaacccac711662b22ac8d5992b214e7e5fe952b273d56ae5c78b9111662e4aad4cbb3170a0e6455d55a7aa563002ad2cc771559568ead0817885bf0b9c16f51838c12460aad0c3192475567e39d87c6ab3b1ef405987b70f62260486986d4ab3700841704341a1860d02a64d4c91d360ccc74b54c9866e5322accc16502ae3972ab1c7332ac551a65878b0d11662c2a9a0c37f0eee4d04a34550d8eee1cfca8652ad809a4ab2acbcb632a7e2aca83bc2b30fbd038e414865320ed037e06f800301c54cde32d869b114d14262849336a79303349e454aba69e52aaacaca1b229152ae2139241295611baac9ce5d2036171480755919abe057c006558f8b0e4052a6ad10d24d936561428d94826b01bc09a480da18e203287bd2d3067e43da4ccc16113313acea6a8339066e3acaac6d1d72225562e1809022ab1356246c2828f1e55562614582891b915246a48828904fa3652ac3c167203549b619f926ca3a30dd48e855858af6157aabac5892ae955c62c587072ae2416a9e4c3772791560e2bd858728ce404a984c731261249e2ac0c22521125052abfc14b074d55f614f8274aaf70d9c3bb918eaaf301840a6810ca4fb162c47f518f862a463a15dc2bb0e720d8493e426193c2278c85a899104c200042a442a985522b8aabbc9f50bb555d601d870526f227964f29270aae7112c33255719252273c9385479829651e270cce1913ca1d4aab7c72106423bdaab4c0bf2ad155b61899260a2f701040af85c122f6038aab4c1472ad143160ac85c1218955ae1a187aeaad316142e087052189559e38f9140aacb23c44d955638e361d82ab0cabd0a8a2b0aaafd0b701713bd65578b2701022e1a4fbc9f71de9236633488d8aabb05546e8555b872e55245c65543aa862ceaaacc6211551555e0aa858ea1e342d4878555580924ceaaa9c50d25d54b66aa992d917ea131c5ea555397ce300c2698bd6aaa308545a0554f820e2feaa98d5312a9b553425e84cb17e955365d884c11781420e0df9082aa971de4a144b09811e2cf2579d54b15e6040c0848b08aa972b446308107188955265c78c7d1721551e60a954598fa304aaa1cb3d168231f459f5541aa7e2b040848ab2aa7f040c0828bb8aa7b13dc29c553b96de2db4a9cc54516e554de60b8545181d54d61798e66a5cf4b9c5f384d9180554ce56480d7182d54c65d98be709ae300aa97cabb020a2feaa96c809206554ae5ff87ff17f94f1e9e38bf8aa53083c59e4acf89822b3a701c6ad1c0527fe4ff8b6b155a085459249ff93fe2aec1088aa49a4f2b1c5bb820f167d21e6416885110f13416a2a81cb2985319e682808f18b1317e693808f18cd317662e8c5ea233012488c80f2aa4f13c429c4efd85063bf2a2dc6e528b506160c2920caa4b3cbc73182f31f35548e1e480ef02f1337e0818cde945742245155521945e2454503551f919a25fa978c7ab0c0a041c978551d890a11a2a8dc8cd0a7154660839114aa2f08f41e182beaa2b0a743f0400fa506003aa89c1a115313b0e0f88ec2a96b16fc5074197808a065a4e0c029138145568bb832e8b1b4e7c2c69154a967096c21954938b5e1f1a740d04522b63a029ecd113169a4aca9b1d3d902f547961349362a2df23044d84987930e419251dca3b011d420e8b78c8a945746d424a404b809628aa363c6750d5e479407a86c719e1313e26092f2874b1aac1d2496d90ae25b2580cb01189d339677f90828f6b1ed467253d7a96a52ca1aac70506a93fe635593d698fb19aca49465d8cba3fe23dac53f0f69186645e86188843108463e505b8072416a768c16b1da14cd62119334a1bf00ec86f53ff80e24ffa5fec4f517f951b63db87b10f7a02cc37e54478b7651b209dc6bd02750e9645c83a491ff0a1c47f4891917622424b6c4d312d94f5e45c93d6a5030d449404c7580f6511a0cfc603033d1b7e33686de9077064c63a4419897610622abc6af0cea0cbc19480c90aad) (ReplayFast.packedGroup 6 0x2cbc59284db16552ce621284272292319229acb25166e2cd459c95412ccd13b68fc9677097213b429a8a1b09ea59ec23095432a9259f4b3fcd27041e2de463e8b74acfb2b1c55b8ab3158a58d4564567ba3f211acb3b8535216d59e65e88bcf18fa2f4aaa4d549172544ce4c09132acef0f1ca8d46278cda189ab3ac27304e21bb401183fa95df137463e4acd95de13845664875905a214445987ff10e924660dd84df1232265aa90c1bb2a42265ab1acc3d09ba24545179100ac4f13845d74ff58ce6589a204cf2508123fd2ae7c56f2a155436a86926724e9256e2ec91b70bb50f7e34a841c81bb03744ad83deaaeb0c1c7e043f980460fe22a3c5470c490b5e53e82d72ae951d617380f892e7115ca3a480b815635bc33f81bf0c6a118c0d0819b08ae46a44054917922e0cba405c031101625ca8d4d28323524d1aabac2410df906a641884dd03514dfe9bf842ca2ab43348aa5567877e328a992c6e3049647ce3cd92c695a3509c992458d8c061632567cacf15a143de35891f2a18b07dcb1a5063850643da45dc8bb20c510362c390c4832f10340cb51ed9d3247b2508c60314210ec618a83b08c771abc31d5271851e55d2682c70124e121a62428d0485af21a416b4a3ba8a228ea8ccc379233155561bb95cea55b0a6c956544782d65552869c5d52acd2b7e3bb90d28c03056456f426d8c0209b276ac2871da94fa630f94469ea3428c9f443f38df20fca778cf511de11bbe38b86eea29b04c4059914ca2f321a48bc567385862ef2a89c3bf0d12468c99381230cb21a4c34f8179284a4d92105d51304150f6e1ed923694a322ec42c92c514a115fe8d181230afe50942bb80b6ace30e4c12d829298ab130462a4ae98f562ba492e4fdb9fb62acab37cbf1090a2dd27edc13115813b3e7678fdb0c423fb2838c1bf13962a648385325a42a530c33194088aab19dc2aa45598d6a15621d8c0c907612dee9928b7a89e7286c279566d905e06ec521566b842a2ce22c6c5450cd2159c2c64a118a8a1aa4508565f8d7e308459e8c1b18161854354866d036e1514b2f5669872e2e42b33c0830b1d59961078b40acbb597477a80831669598e63d93990fcd59861088b40acbf16b42b38603130a26842e344af8cd212ba8dfc6ad237d59760e7807f1de9596e428885717e559661098b6e9423159c50851bf8a8a19a440491bf0c45595e35689f6acab023c5bc5653842242dc59e4a1f9166287ab28c20f16c1593e960819f136e26a40a1911498a750b46074b5d84262dda5adc1e717cd2d665ac8b5b11722d725acc8b7116a2d624bccc5312f113ce05d84f318ad593650d84f4ac5b2ddc4598b78921b1aacb1642378ce61aac0c98237121a20eab25c06b016d592657f8213160147ce86a87cb10511f0e3e191f2ac8f0e541ed5645842a2cfab21cc7716e5590659e821116e958fe1d08530ac7b1984833552988aa02e2a62c21316e550fe1098ab0a2d31af48b452779962177267bcac52a522dd226ccc2917e213645ba4c4d99ee3134a1f4cf782c2053c0ad8d5698ab136426b8c449617055c0b28e6892f325e493b8cf6960b2b445874afd96162b0c4028afc95a32c14568497992f23152924ceeb298931569248c54887320bc21c5617ac2e2b12b0fd61f167958ee26684c716cd58e61088b62ac6f58dc5bc4acf899a2b3ab1bc213159129ee53d8c14ac6b146c04789feac67146c4ff40e98b6603a497156318f063beab17cde30f963bfa898d0a317f912be35484ae960b13645824fcf8d7a20c489885369ee718242a28ddb02c23f5a54bca971b6605746ae4daf9f9e39240ac8dae93ef214441689f71ee558b63568c10ac57054c0af8d569bff05646ff42318462525ab14c08f16d5589e2708d54ac4b428c59d5623899a2d8ab10c6c50cc24142b0fcb3f2c3b31dc592561b8cae1b12b0ccc7d2c05585e1098b74ac2b2b1410a8b3cac272d044e18b3aac23182460749bf937e17fa688cb0b1a22182468c560f97f62aec3028bf8937f17f432989be96af2ef461487ab18352c56543936b08d92aae555807f01062d5a555cb15010a2aaab06cc0b010a2cf2b05d483174e31dc5b05609958a581ead28ac6968f411c79d82f51f4d2b965728b46ac0b05342f28ac0943f1aac3ff866b143d21e63358878ac07428c56156018b164a5482d4add95ba41f457055ff8af61d82067c36b0272516406785f883f320e40fc55f1ab9a57c2afcc6e12bf13b961ca8ee4aae71124ab955fd8e420c943d355f98dd61e9a3e2c77106361c843e24e9b9d360bcc74955efabde357a454cd851af210246de435580760d52452c61b10c2229445455d3abf20574ae955fb809a05f2452c8a52bb957e672e81551b8d57c680c8dc70b12403aaf7cda305e63612af5d5ef2bd657c2afbc04d04a957d603685a0abe70bb472e55efabde3802af8ce9f028e3f02af3c7712bce4cc2af7ce4702a639728d0c021234157b600d83f6abd7057c0a28eacabd3121c1c755e790be07d2707ce0f1cb618847325591ab2236b4856ce4702b23f02831d0ad20c557967958e5f05e63e5aaeacf251f220bcc72c5491abaa52447aa55e3861a399a410c7ed10413ace18c92a28f5b3acc3d65589ab123c3c6d6828d1f85503e24293c8a3331cfca079198ab371b84371959b04e93c86026806b255a))) (q (ReplayFast.packedGroup 6 0x529460d400f89d2114c2308401052209cc87691f709ea0f1427688cd07ba50b429c84b9040234dc1e38be3182a30340dc88d9183a15fc519800e878f1ffc63e8be5182e303c1e392c08403233429c84b913be1a9ca1683dd23ee13d46a393b309ee34ec1008be3182a303460e882f11b1080630a87ff10a612c43a68bd9180a2db46038bb50d7e042410044b18cd612c48ba8a0b141a258484084390c46096c2f544eda3ee13d45978b3f0ffe0f74a168b3714522cd2274c29104e60f14a2891f7035a13d42748b3d179e064c87688cd07ba50b44118c271826598c60588091aa513a6235947b23ee06b427a84e921da23341ee942d104614e4b3184b92cf220140c98ee31dce128c7ff44e9965a2d048768b3f0946287a148c273078a0a44274846108a6154c5988bd503722fc441791f709ea2fcc3ff88cd13be0f74a1685390d262fac3658be90972290c3298c6511b62fb2274d1f709ea0a445e28bf128a211ac598947b03262fd427684d3a1da2fca22cd5ed23710f1e4ec884884e747e413982911706134c22c8b81039e13a44658aa7078e549a274d47b08a62dfc5c88853094656ac36f967689a709cc5228a4709a6232c27483c70b021e7c35c92451b1d13a613982910aae2e0a269c27305222e0c27488cd0ac62e4c26995492c99158e1398d47154d155e54484e988c2254c5bf8b8f172226bc5af8d472b56191c5c944599702116c22c427384e6232c377827b05220f1c3cf85810aae158c35c92bf10b613a421380190c524aa43f146ef878e09cc13d829111961e7c2c088892406217442d85570ac6490441284e9239a49347a7801910060de43ef45579ac61e7c33a94870c76155a341c1b9105e1ffc5214535805200741108225267a03d43d0832884e70f1c13945199782096c5f242738d0622c429a846104e61464a7a8cf68a332b142308b3d00fe0a449928bbd07320f7450d942d182613d49ea8c0b0ab615146d842738a6a118413986831162566428c94f52c5a59944598d268a331a0c13995990a6a114c23088b105224c941ee8a1b0a7250b427a84b90a324f542ad9543073201fc6d88fff116654da29ac683116209ec29a9451259514d61398683116209ec1489451113e549c23542738d0622c4a9e827281fb03f423542739a8e1a0c148875108c233dc14886830ea211846a388b11a4e4ecc992890312d2114c4e2882f0272118413d83dd143650b448684f527aa1ffc29a896b21fa1bbc1398d6892d735d414781d5213525a6aa0959707322ab2481d3b31a8e1184693845304f60f7450d942d09ea4f542ad87ff1206109c87e86ef04e627c2481c1391fba30c475245358a6a2a923a8cd47116209ec07e846b0cfa49546458a1b0d2213d44119347276650b44b58751179e2fc4613880912d11d4648187510ffe25a24b5cb7d138925a67af8fc912d2128c542490397e62f545b48beb17da2fa43ff966c8ea32f44a3488051ebd1a0e148896b08c22334341875129ea14e425c8a1b09ea550c67b8d272cfe31f45644751919a114c230827b147e14e428c942d07ba286c1cc93d509ea2ce43a894928d072334a9e93b31a8e23344b5846105224c9448186831a4d240e09c8bbd158a2dd466d91528d074ecc6a388cd08a61184a1683dd1436240c2ad84f50ffe314c4e2882f20ca3dec505953b0bd625843414c5382723a9c7ef8c31aa8254ea4b5c27b052230c446692c9119a53d423594a114361a5429c84f5104630bc25c967918ca314c4b54c6597e22fcc63e8bf492d7309c5f1896b16ed314e251952c8c8f134c8d386471aa930c64668c5308b630c4a93889f9b3e3fd41078b7716c62da45b28b7516f219cc44f4c5384f651442354c3d92ce2ebc26b8be4976321c46f9489f89ae35523a8c751250a4a0c44f8f8c96fb2df41cc8bb1177e2eb45b189af17792df65638aad158a2ae44d78ab4947f59f455249c5956e0e645d7496997622efc2518bac92cf259c26784dd17e9259e5d884d31781227e7f883511d4d139e273889e92c72f846098c291062597a08dc1230166046a44fc8cb0a710a4651f8290906f3644a498ec51df9200e02989fd13e113a6927891685230a4427482cf23ea277a148c3c7052213aca8d44ed905a22cc8d84291a3f211c427683c52a120a448fb84f516fa5522148c4ed078a0a44273951a852313b463281cf078a54248fc846b0802003a11dc67b25ed003e8fb84f50cda0f14173851b1a7606a45bb8be328d230ac61384df106210e44b18967210224dc4668837285a277c60a8fff181a1a9cb31862527361d3404288d90322200c1488c1d0476003c7b241a99a7647dc27a8c5303522d9c5b1963516e906a642886bd23ee13d433686152c4e2f845de84df106230f44b48915138a28bc2b281a9113e277c60d87a920a1589e42887ff116631f4290962698a730a45e08b7917ca1ffc3418961141621246294c6589da0f14a8491f718ca116c5928b2b16821384aa14c65a3ee514463244eda3f213b422d8aa72cce13b411784531fea01fc1078b7916ee2d945ba88b3046e59de85184f49feb2ad45628ac9155a2b1c7fa8ab2accf13b4229845b045e367e5968b3d167e2c945958b4109c23554337942d16693646a498d9104fa367aa49cdbb1d8a3c6a41bd0e50f421ac441b87e3248a1dd4a494c65aa86) (q (ReplayFast.packedGroup 6 0xbe478346d98db256e252dd019061e39e236cc6d906160c3c7104a5982e21772524ca491e56562c7e14a4994920bf41858fe894933d141828f14948f0bac6c04a41803e49da51fc37504e928ae1ba959a945357e434646ef801e1bbc07c4a158cc2195c2d149d9865a29bc07c956705c1270e25684a71801256e07c832d248e328a426cb770f062dba3cfcc55142a31a237dc31f21791be678583091c811bd637a82f12a691bd679982f71c551b9e3738f331c560c3c7a646e78dce578c81746e786160c2474746d99e860c2473d45b18f3e03e224dc8390446089c28581cb08a100b60168a4887b722dc24d83da805b428c110802d003a089c0d885b10815190e1128221267a467407c43298652190c07c45b18df61ba4412457f801e03e437b822504421ba45a486428a8320c42bf453f8d2a465229ec01f044a467a059d20f049e014c195402f90be4f9a015c3091e0d00965f08bf119de30a200fd0a30a7a02cc9d9853f0b62296c4e180b31dfe1ea429f93b326ce007c017802b004a29a452c8a5b14ea27cc426453da1da29c436c853c8a7f58bc8ed453d8df21b9c876881f016614f42a0853f13b23bfc3e086f50d6258bc6f1895b20663ee43d087cd01f20bac7f946f581663bfc3e086f90dce43b440f86f500562a3400780f9119a0b843d390331f720be482b49d98a7e02cc9d98a2907ba29dc54d453f8df21b9c876881f0166007c2a086f50a7e16ec4ec93b31452003c07c87a71ec21e0c7d98f8f205a0bac12983cb1fd928a65208a9093b302cc9d98eff0f52270c4ec88cd15222a3c54a8a8b13e7447c4f7c483258127664e185bb0df21b9c876881f0a7a1bd482690530b7e415c3d3800f1a45270e0598eff1d3216ec29e86e7270244b492c87c90f9e412a44bc4cb22011b66876801f005e00ac0128a7114d21ffc42645b194d222dc53a44db8b0a375a267c4eb23e90cae719832b01f112fe18c848e897b0c7484944319a0633fc2a28d00865b0cb470b80f8877716c487d85d8845f08bc6218ccb099a3322117c22f0992333a117cc5b099631620dac7ff235903e61178b2908622e749488431173a06d407c83bb1732130c25d948c877710c45ce81b501f21214a2a93a8845f06d407c822f07762e7425e845b288912f625c83a3173e116c31143bb845e2eac0da84c7099a13045cc8b61090a2e6a117c4bd045e582c5ce422f897a2d840da84bf173608bc5cc83bb09b62e521ddc4bf173603e41dd9508897f12f45b081b509a212fa25ec1b5097203e41d18d2d17362e5426784bd173251ec5ce41b5836a10c607c90ed17520f3c21891f7119a0f745d289ef174e14e45d087ff253a2dea0dacb9d290606d45d38a290db231f45d546d9a90610c49dc88c12042127c5cd8a9d218a2d820dacba7173a1b645cd81b516c2276407c41b5a90603e48678a3313de428c5ca8ba3174a180c5d093a1036a2e9a36cd483173a03e424f86d916c228cc4f78ba30c062e849d08ba7112e2eaa36cc0f908624ad20dac1b5175503e636c8b9d119a2e9c4f780f9175620b45149483138610c49f040f9a76603e24e1d1db17411b6607c86d927662eaa36cd4830db22e6c260849f174e225ea4189c314511b6607c943f16c2520c5d38a29036a432c5ca41b5899631f207ccab10db22e74a4486d901f22e545d18ab1112e27bc5ce948311822eac5d38a29036a2e848b69136912f2e8c4f786d9173a520c07c8b950e82286c5d58ba523b62e845d381b5905a1ffc9728a43036a2e6a36cc0f9172a1b64427c8cd27e11b6607c8b9517462ac436c84f7118a4c6a36cc9ef0ace2d84a41843117562e9c514866f041e1854594916b097f116c5cc40f981f22ca425f8bab156259445588d4727f903e625f8bab0862520c07c8d47163a205c5d38b9d17362e6436c8a2881f312fc5d58ba31562041c1988b610272084c5588431173a213ca0988c513de1ac44f980f91742555c70444bf9746520c42889ef15621eac0838431112e20b45d34203897e080c8424a29a1462e924f9c4f517392766218808e938b190c1948b9c92d3487c4b48f4d05f23c324b4c2f106163ed2223c96916fd11062238441091d26be11291b492d71f6450d4969970a126c5c148cf98ea4ed44678d8892cf0a1c70a49038e9a359246dcbb3180613845b548cb85f23a4244fc89f1bf20c3c74a489f86160c24703485d85d6382c3108e3890070c0c17b8ec70c423e0a3a8c7ff10122f3a377cca32546190a36fc0cd0ef642343524647a0de17743f3875d23010dc665183710c8518e685e86388c6f41bc31b4629804e045c9b14623987a259c5ea4115824604521e3d5972a7e041c5b843c5878a0f1a2bfc4dd25e1158e1078b2c8aaf24242ec832522a113b63ff8efa89d354044ad848e8137026c99944b1a112085c018849307ea28aa1e2c3c51596137456643c796062b5c26d8afa878b137c56642c5858a27f2148c82d0ffe27cc88042738dc609048f942019b76053c6bb400fa3f2003c5c78273001e43b4a168b8723ee13d41e28b910ffe3d445c488cd13be14e434986950d9612e432986552a92236c45381a9a4362e2a007c4e908a6118413983c5001e43b459e8be1037247dc27a8c27119a277c1ee942d0d961a546098c0b0caa0804614883111b2306c2bf8a330351080646693b3114e) (ReplayFast.packedGroup 6 0x3e2007c00f01f13d3e9bf80f89e9b455407c4f3385ce57e278ac2e7227d3c3617395129e0f0b9c88c4ad185ce2b42074c0e901f13bfe17391989dfb0b9c8dd4ef785ce566a774c2e72b853b9e17394ca93830b9c4e04ed785ce579a768c2e728113b2617392969d8f0b9c94f4ec585ce4aaa761c2e72b6907ce17381f29d4b0b9c9f94e9985ce44a2597c2e7165d21a6173886891a30b9c4684e95aa4603e2748d51701f12bee57d80f895bf2b7c07c4e8fa0fe03e273acf5101f1046e08d80f88b970b9c2e54e43a5c603e2720d35d01f138d6173936494330b9c50c4e3385ce52fa485c2e7121538561738ffc9c270b9ca664e0d85ce390a705c2e729b5381e17394d097bb0b9c5ee4e0385ce3d826f1c2e723c10d4e17383529b3b0b9c6ce4da185ce42e20fac2e703e9367e17394c29b230b9c768420985ce0822639c2e718e5363e17392a2953f0b9c54f4d7b85ce42ba642c2e7190935a682a80f89ab70b9c8604aa385ce2a8a6a9c2e7267d33ce1738cf294fb29f407c4d3ba58e03e2496c2e71259348e17394989a073b5c07c48bf85ce22fa67fc2e71ded336e173906e999f0b9ca1b4ccb85ce488a664c2e7230132ee17392bc96270b9c5894cb185ce509a655c2e72829320e17393e698f30b9ca0e477b85ce1dea636cee901f131a697080f88b03160407c4c65a6fa03e262dc2e7260d314e173933084db09b407c4a29945203e2621c2e7257131061739298987b0b9c9504c3185ce4ada603c2e724753016173921697570b9c90a4a4b85ce491a4fcc2e724c1269692880f893430b9c8b0498d85ce45124c5c2e7241d237617391e6900f0b9c62047fda39a03e23d3c2e7221d1e861738caa8f370b9c4fc425f85ce097a005c2e70015099617382648f2b0b9c85e479185ce31e23c0c2e713191726173908c8adb1e5407c4325864a03e2190c32101f108fe11f80f88493092407c425785ce095a18cc31901f10c7e18f80f8863b0c7407c40f181e203e218dc31b01f10c4e18980f8862f0c5c07c4315862a03e2169c2d301f10b4616880f8847b08f407c425185ce0942129c2e704a5093e173824e87a30b9c1e842dd85ce0b722b5c79101f10f261e480f887870f0c07c43b5876a03e22a3c7a101f10ece1d980f889cb0b9c3d340fb85ce03ea171c2e705c50b8617382e0865f0cbc07c4241848203e2245c79b01f1092e12580f8864f0c9c07c43af875e03e2167c2cf01f1039607280f881d703ac07c42d585aa03e20f5cb4303d312e463e41918b5a19b430a86ad093e214435e853709ca3f3c51688070ffa15ac2b6908109c6292c70181e903d61e0446e81910a8d03be07780f883a3180c2a286a90c2a12bc2e489a1134a262c24581d124f50e26991838897530b9c7bf92a3266245fc65144b38d562024266885109652e9ea1c8030974b05c46414ba398fa2f845ff839d09562c8c8a74ba191821b5231ec425084e18f25cec45f1737074c5ccc2e718d92e567468e8310823a3a5c5cb8b06060bac6ad4b8b9aba0bdc6d04ae595562b925bfc2f91f012df627a885d96fa217418183051cea3a343108e129007331c4018fcd1c1e0bb476486211f252176767830f1c19200e401885d1c19203685a880c96fb3f3470783071dc2404c310902c96f7406c79483011f8108e694a82389187230c007931f23121ec417042038eee13ba00fc01f040518a600f8628935f007c4d744b1803e12c2094c01f02510b5e00f82d696ab007c5aa4127803e049a5b0c01f2265202e00f880a9693007c8384b39803e492245dc01f11752cbe00f95809653007ca294b03803e444241ac01f10692bee00f936295bf007ca8745ef803e17ba56bc01f27b92b3600f8cb09597007c71a4ab1803e481a54dc01f29e52a5600f8ade9523007c76146d5803e1b5253cc01f14f129f600f8a7c951f007c6bd4a8d803e4762408c01f1021257600f895c80bb007c02e4819803e206220bc01f082d224600f88909517007ca0b4a89803e4faa542c01f2641154600f8550925f007c4974a77803e4e224aac01f12a929c600f93049453007c98041cd803e073210bc01f042d275e00f90849303007c8434963803e363a469c01f13ad212600f89808dfb007c4694689803e42222bfc01f20d113e600f908a89df007c37e4031803e00c2273d101236610e21c9c3cf23ee13d430a9451001e03e40e9839316822e4c3368c2909ce114c69b8be5037213bca168c0f010a1d344248a0b141a284c4c59081126e307c4cd9671182e1a245e044ef872630a48fb84f50ffe43b461544e7872630a48fb81d3172651445a084f5001e03e40d68bd323d608ac40284e71d7e488c77144e787262f4c8fb945118ae003c07c84ad094230ac2738bf4872747dc0e984f5072643b4466931d2a910e4ea1691f703a613d4a28800f01f243b446683dd0afe14e425c954314ea28a41c984f909de20b463e8c15177e2ddca8981b714e113be27c83dd21da47dca28800f01f2309c6098bbd16ea1e0ca8984ef12c528a600f84f514ea598c0078a290e8e1d343f38c27182657e4a2d854519763f7c7df886f1fb929d66058c7d181928a627a808514523ffc2a295449453003c07c8fd91b6228a494c92fa89db1aac2764a7191b23072537cdeb1b920c3c17c8d65231e36a2534ca691e8a0bc47d74a698616)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1546f240e381c6231c9df947509ca328a071c0e30fc603de87684e481bf0b4c1b283770f82089407b80df04ae15d43ac92570e8a1a4c43640df859e04c413780f700b60d941bd81230f82037c007846313fd037e48893bf044a1bb43728adf001e4ecc4bc827b019a403485188230fee0fdc00d80f521ce037cb248ce89223195432f8a2481bf39bc7ea8f372072037c81e44d9a02e4084733930f1ba109be07b813102461174488425794fa13bc3ae87e081ef0b3c02d836502620ddc1bd81230f82089412b8a8501ee122c41a800f04de29f426c83e708dd136669c962108a109be2ba92570e8a1a4c3ea86c881ef122c41a85470b621dfc007813102464ecc33e81c308a2115c4b790e92152038407b826f09b24b9c5b58b7716ce2dca137c26f27ae0b9a542c0cd065e238c488c00f13fd095e007805b06ca048c06687c104ae11b419788e38cfa248c362925920b21a4c9ca4257859e016c1b2813106ee0dec09187c10efe16c4245844504ae1f54a2b876124ae154634986c884af003c9d9897901ee318c85182d904ae0b9e7b28bfc85b32b1c5628ac909da2b0a12bc3a102ba392207bcaaf16be084c5c2405b86ca03343e085db00b603dc3f187e1119a0b642fc86930d320b9c12b961b0aa221b632a86c48aa3199433e846c84af0b9c12b83650f82033402d80f70fc623343f085db06ee0dec0978225106a1544124853d039a0f942284551a83e2baca10801b27021d8498581c308dd0b9e3e0836500b6033407b891085b3194c33086590ade0acca60425786ca1f04066805b01ee1f842ed837706f60b9c375922504ad03de6a9831a80b71f041b285db06f6048c09780cd059e0b6407b855100b61394463893910be1acc9c8888b0ca64284a85405b8f820d942ed87e100b61a4c92b92f504af0acc3b0405b859e1f041b287e118821f8c46688c7019a04bc09180f70aa20dec436869f2a024cd402d853d11c6095a02dc05700b647fc42e938115863044ac880d712aa182469484ab1a1d255673d83051c9921b63e0886c8bb71c846be425784ae316c6be4551844a20a4358942b0b5e19642ba87210bb62cbc02d8ad681ef089402980f7042e1ac44aa855112122a1282ac5ff0bfa194c8c9460b8b7e161c3055053818a01c4018423580c608d4969504d842e125a7bcc7332976003269cc65527dd1ccea5d962a84071ccc1014b678cfa1ffc33588b904f63ff4556904d16ce20bc83283a514162da42d4853716f223049d9947f230e2dc409c83c716de2d8c69c860504b64d1c7bc504d955a22e48268b7911824ecc9bb938f02720f1c5b4849f1d694136355866b105a287c63e89f7074a12ac2658b6516d231a45b1483b96ee414c5b1904d105a22e4355905f18fa20ec1d284ab2c762d946348b68a0a72ddc2658c7d209b428c5b9504b8c0641127fec67d22da28ec9dc90a312621b145b78b7916e62ddc34a8697143e4b9463e84a916d212e4b1d86d716c91ade35b8de29c2b27e40bc46b78d6e3852734d23506c639a27fac44d2ce918362c280410e0a17043064ff39fbe16147f34ff18c5a208a493c5a51fc2393c7ec930f1b69037e0af85c10432249c86480de9d2b1614382917a9abb054c0a38d5c9bff053474a4ca5994a05946ff4fed891629f434487f69fd31e7c1174cb7887a59d205dc0bb196d3f4e03891ee9f6b3ed41c64fb99b32119a7dac44307153ece87d871f09c93ea63d48a108c4b19b4354858f0a8a44540ea935f0c493e3e596821515693a56a5d8ca502823932664c71b199e33241954b7f9d2a2dfc7e982eb1f412dfe1828b7e9d2b401c7c882ef1f792e766589448959b1ddc1704a4185623b221f4cb9d001d0eee1f481c70a21039e1dd80e71d2907165eb8c0316662ffc8d68be681cf039c1e68795038a2904a1d910b2901290607383bb079a1e547c185dc838b039c1e68795077608840e481c514822b347c1d56f02e9039e1dd8f8301ce05e27c1c22107763e0420b817915420814885879529012a860bc80e715413e06029804d02ed35f638d87e0954347249214773856a05ea1ddc6b10775191e3bb87c6877739d4323877300361dd40f6861d0242047c110879504a617741dd86e10e3605b43f087e71542275a3bac72104a6151a3b9c113023208840188acd00b617743b987d90d911dce1108119159a044cafd80308c8f0f347c18911022604641108f810ee63e0c3ba86a11cea0f34090811f0232088466d86470bba290466481c50dc2081c550c8a30f8d1dd65508cdb0bb11dce08981190eea1dcc6be4f8d9cee2f9c2528c009f07151c1e68f83238e57ec62d4f83822604641108f8184863d827b2cbff180213b4601442b88564e144e54d7d9afa08840188acd00b6176a7b0c0311e7f109420d89ca9cef12ac24e8bf291bb1c142c48ed485e73ea473b82f31e7d07060e088dc8713141c59c42e785ce0e225d2c2e7174923be17388ee9ebf0b9c9b0495b85ce256a017c2e7005d28ae1738a2a9ea30b9ca2d40b385ce02ca25fc2e7243903e625f80f88dbf0b9c36f463985ce18e2314c62901f126be4d780f88c8f0b9c323463785ce18da1b8c2e706e112c625880f884e709cc07c45578aae03e2295c52b01f114d629a80f89a6b34d407c42d785ae03e25aacb5501f125c64b880f895432a8407c4917922e) (ReplayFast.packedGroup 6 0x1c3628d93b30f921f2c8d282bf13e2286cb31912f17262e445c48b8718c62e320e0c10301a2033402d86b10b5e390c2e590d4823b040c02d853701a20334112811d0e1a428c0e083c9107622c446387fd10aa20d4adb47fd8a6e1ff2248cecf1fba36e42488fe4907714dc85b87fda76643b441d41c18e1a016c3bd8e030ca63af402d80d1019a172c63c811d2146040c29b8225147a0702386d0a30e1a047408193b300b614dc06880cd0ffa1dec4fc82e10b96380c3ee86e30fc2231c0b783cd1076327c7fe9351184e302c36c84ab2b991ff608e81030a6e0344066822507921ff418d89a50fce0dfc51ec8b1118e20d69d9817d1076234c0d18ffd11c62f3c6138c29182635f460547fd8792040c9d9805b0a6e034406682250ffa34d4197883502fa1b1436586930f96495c2fc8a7d0cbe20ec46981a307ea208c7f649b98e8a302241ac10307921ff49d985370cfa20ea386c11d01a2016c38680cd05c21b8c851855a8e1b047408183c913723d3208ec0d10206033433d9225214642648eb869322ba1f3c3e58a3d22922762081c0d10a6e016c91481030cf646949c08055023a428c9c9411da7a61f3c872410381a2040c08e85370a36164649181858cfa27fa08ec0ef13f24efa081c05b01a214dc91491b72766033428d8225242232a408e90ed214605b48ad81030fc20dfc2fb89f901d628a410b861d107619f40de81a30d8a078c33288230d2a0614394883527ed040e068805b0a6e033465490ed24524ecc08180eb00a21dec7018c9f1075040ea33874701a2016c29b80cd1952428c876811d242248a48db93b30992146c2f1853d0e1a1a4c41d867d216e06f40f193870f9e06342fc856511c61d14334879724f64be42a289bd0a2e47444cf8fef0b223ff45c78103072e2ef2471cc232c86308245ad679179920ee591851b15ad1c36068805b0a6e033465490ed27662c8c28d86c50cfa2b5a314c211091320ec5bc447b8eca16fc3864103820609fc7ae8f5909223d5a081cf131e2e124478840d180b611ec3bd85fd0bf6194c5a4847b11c6016c3148bbf0ef641ec606853716ee17f42fd8c072766132456680d1175619640bc8ac71d42040c2448a7a8c53016c29b88e308f61dec2fe8629276613243d48851095622d444d8a2d146a138c4be91d329fa58e45db916d165518a69d9855088f7238c29b93b308f615465bc8c2918ee30aa23dc47b1a522d8c47193b300b614dc5918baf0aa215bc1128c2716ea304c6058103158a35ac57d90a30c5226fc610907303462f3c6bec4a9237d35ae29b964088f734a45b188e3276614dc5918baf0aa215bc28d8d6b16ee3054606810308f535ae9d9805b0a6e13248518d5d98fa590a6a9cd5d1ad5040e1cd81029a531544329892296c7238c02d8537177a2efc63b8b6289931324b118bc0994b59a45df4c63916a5212081c1030c123a8a62dcb490bf92ebe2a88653137e2d263e986ca8aa317ec34985510d892c2611f832e8aa31544458867d11c614dc28d93b32c662b5e5808ad716f2023c6144b0196122c9256bc211107720ec5ba45518aa217ea264c4c909962de2512d5491719238e02d93b3118e24e482a86530f724d045ee8de88a6f43b4519805b27662c8c5128ad70cfa06fc8b694fb0d8a428c8b986930d2e43cc25c853716024ebc84e915d11c64f645a48c7d15922fd460b8c0f2a6e4c425a4cac317de3044604849f0c12564a580c4b9025a06fc112848509022c045dd8c2517be304444b92f3145e2f344e881a30a7a06842318a99171a32e46044b019a6e31f45f291d51ef606345a495368a6f19f4362869721e612e40df94fb01fe428c519805b27660b045de8c29158a30841cd8b01090a2f8429b8a8114622f3c4a3835b04b6118c5c74b01a14630846098a33158a19f43628693037e016c5f893af093e457460593d923052b5e5199615144a4ecc519805b15ae2acc56484cb2c312b5e5128ad700b64eccaa68b0127665542580cc7d042a589256bca252766016c24290a315ae55442658adf842a550a56bcbbb17822ebc2638c7c94eb2f045958bb7175a19ccb2b4a2594662b1cb2293b31646309c6158a33158e016c5df8a25025a0e6c41682250cfa42dc8b686c50d261a5c92b90f314ea12142408279150a45742b78b490fa61fac0ee8a96950b428c6118c15181a4f647ff8609034e3dbc5e8846328d129d66158bbf0996146c5f9851107b6115c5e84a25842a2cfc4e4c67d037e53ea0ffc66f105a214435e86ad0c2a4b044db85a9139226140ff910092df0f8ca80491181065412436cabd155e2b145648ac70cde1d34a5e4797aa8e305a3a2ca75181d1cce33380051aba1ccc6b5405b8f82016c4df426f84de3f8a333cdff1949182e23783e308d9095e305866704ae360a333c301060a3612305cdb71b1a0bf46e544918c16124486f426f86163c4a12bc30b1b59016e3e093bf00b504be17e8f3a81c70bf46c340df85fa3ce202dc0e301be048c1b2805b04ae1dc4098837b025e09bc12b90ed09ca1c548cb88cd13fd09bea3a80cd04ae354c3b881a30a7a068487690a308c2139438e871f05fe569c1378ac50cce2b1a137cecd2989038e091836500b6037c12b87710f8204c407187970f321c7438f871528ea0bfc6f6919716022bfc466821319d1095e651837128ea)) (q (ReplayFast.packedGroup 6 0x53949eb85470aae081c77586a122b2179c5aa85d901e204b4095806700e2425c48491172a9a10b4748827307a61e444338dbe8aaf43b485193a122da12e4b228273893e21a2079c9230cae43ac85190ed0b2245b435892dd23923d1c10286a101e639dc9eb85471c8603c42ec85e70aae25ba079c5911246195c10281ef0d424b747a391c921d6476c851916d027e1ac413987d901e645642ec89bb2176179c02a896f8ac2455c21686e5295d09ce4cc95eb12de01242a385570bb20ca492985610fc20df413989ae90d32fbc5fa8c7d17e103ce35087d9078645642ec805501e51de64f78a0d10d21de40024a0d893e2fa45f69125166127be60e8c0d0c0e00140408b3e91eb23d460e49af827e02e43c891bc92e353646c1486d8a8e25c443689ae92df04fcaf58f07133121beaa78bb290db03c45844869966602045fb4867983a181c6064791827e59723c5c6ed0dc20ee48f2477997f6181c5fb477592de1e4234dd19d0fb20cb2071c0e31b6113a609f84e91891164609f91db119a16422d9cbf717f6300c2d98bb28bbf587c63b84888b67214441694ea89d32be4637422d9a06242463640f9a1d6428c8768b23045a2e4c5a08c0f010a13a4614874d185629cc28d89bb184a1ffc355884521b228342a184e31ff22fd42d98dc9095611b46818c7701f22de22d9cc25185630a45c98c0f0e9a2d0459187ff108a28342718ff917ea021428d87db0faa2d2c6f98db91b9e11b4182839718d22f02274cb931852303c3a68c2b143637c46128b4b14c108b65a090ed18562c8c87591db017208b473a40f98a8e07c435881cb07c613f45438c692a02124c24784e90bbe1a6c3bc886701a2015418a80f90f1627c469c8a8929ed0dc687685b301ce1dd4b0a40e7a3b60dc40734775842a428c8758ac310da183e28f905e81cf23043588a332146426407384ab0c1e2e3c82f8b8c8c1f12ac1ce860f20be3024042874d1b5a1d3e3ed8dc88c1f58346d687d3077e2d5c6e645b3a1da18a21b8c22d01ce43ac05c40e781ce31b2116c8c1095608b45c78b9320be428c5c6422d8956146c4dd86b1073a16cc11687d906e205c47fd8ba486e311b42ef8e1710de1dec30584fb2a0108b6255839d0b763f04787822d06e2328c8ce8e470f961f547e38fc324563d5469195eb1d3e02fc2f280db2aca183a1b8c4ab1f82146c23688c1137643b42dd94471d3e0dc43e587d50baa3f1c9f18fc329363efc2f2874f183e417c60c437180920dc419488690c5116ce28d86b1009a3b243ca914319e61dd49dd85dd0bb216cc6d08ba501ce3f345b9808f184126ee1ee846e935f003c237492795d612fc4c585dc90df177c3c88e168f171e2c829486388da11bc36dc4fb0db5215642a8d3d1a820c1469f485590aa0bf41858d4490ab352c1808d42906b218c41a8bb11bed20d643788731be9203e68e86091a29111e87684468ffb30443048d0e8e1b346c3048d12888f13b485180d12766111c85b81ad104633a46018bc72062528c776449191663002223c5f500b6233422386530cae19f489191732a3a0b92223c0d1119a2aec8518ce9104617d402d85e312461b14349869709221f643e989bf0bf2033433082072a06111c6cf82e107a213f4371846913763a9436c815d1d1a399432dc30b1c51111e49185e300b603442fa90a3104623346748abb0922540c36286970d261f4c2fc8661040e26fc096915d0fb61a4432d8313078648cc386927f2ba6119c242844717ee233c3048bf88e1b208c4078bc68923199c06491b713fa03d482c805517fa12440b381611bcd196e06888cd1576428c67488230bea016c331865b0cbe448c36286930d2e1ac42fd85f922e6081ca1487cf0fa6452c27e8fd30cce27f4aef9059057e27c42058c888ccf199c72981671cfd199e0ae815b1fc917d602d90a309da43b406893b317fa300c6008bff11b631f229bc69326a513b602d800f0ef6380c329896487f30b643c18abe84071f3c36441c18f9e1b2a0c2cd131a3634945868c9d2bae2c82099d07d07f2339208ec667001a3de46a9410397f22fdc55d941b17090346081909901a2070408e80cd0a6e016c2fa851b02061b243e7946b0d3213b4099807322460b8498687db122e1c6ca14806f040626bc0c2873484070acc4ac41038bea13b4068805b0a6e03340e0811d026601cc891942905c24c345a281032766132428d82250d2650443e887cf122e1c6caca820327021c3441a851719f636622fac0d100b614dc06681c1023a2d149d984c90bea1c3435791a521da4eccb0b821316f22ddc5b78b7316da27bc880470da1da58222fac0d1019a14dc02d81c1023a2d148d284ed026601cc891942905c243b498681032766132411287fd122e1f847a687b90bea1c3412082d70d12186caee96172c0e20d66d7839b16162ed4a0c8bb68e1b132428d863b225e249c41a870d137220ee3a6941b18251ff606880cd0a6e016c0e0811d168a4694099807322460b849e490ed27660f0c18990a30ffa20d65c88b5f18ee2e3a3fec4c9119e1c344dc86092cb11c36591886c89db016c06880cd0a6e070408e813300e6448c17093c921da2d149d984c90efe0c5c18d848b0e1a51ac34986c90faa469415f89f109da2e4c5c88b89171e038435687f91df513b615f89f117262e445c684ed171d) (q (ReplayFast.packedGroup 6 0x200497992e909720e8c5b941b381e6069e33e895e832303a4078812125ca130497990a3179903a6079867d12be03a2095c4cd0982132c5ba8bf1289e2ef2074c121179e12a407480f10d5a03cc33e88c71162208c6108751150246fc6a68be11816070c80f860518360344854882b07ae13042208bf081d303c409086ad01e622c428d812b179e2b1425490a318422a048df8be118161174656818d096603a4260966e825719f40958c7721462d943628bcd0d2e06cc63e412b8d5a12a440092f3143e4ba425c84cb21462eec5618b9f16e5048607980f1118e22c428d8c2717a220b40908ac72146023c6118b770d52069c8828a55181904864638bd102422efc265851b184e20b4079867d1162039c109839b16ee0f6c0df8bf30d8a53ec24290a30d221a9c6118fd3220a4e8c54241218a36231c61380f31162428c61189d5141616a491b8bf3289e52e2079c0f1118e22c407981210256309c5e8882d25be428c611412b824203cc4588851032204ac07886ad024203cc463889301ce19cc53a89f70996075a095c0f10d5a048407988c7112604ac0e2867313ee2f0c26381d7a14622d20e2c851024203cc45881908257214409080f3116204ac0c8cbcf293a428c610412b8242231c449862901e21ab4090867313ee03cca2a8f8e824303cc4638b3f167a2cb42548a1f2c4903ce85180f281f3231c263812b17c503ce463889301e606440e281d7167e11545c882110912072c11680f91126231c6138211091219ac07888b110ae34ac3a687450cf60482116cb910a3652dca2a8ca4824348dc51a897d1462251c5168531042a53ec56380ff0242047c60e8bbf0f5638fc23c835c83af064407988c71126075c22a8a2483af03cc46388932a8621440e2819101e622c44498c7d2c2a0844b378b75093e075ca2a889b11ee2ef20ebd45514662d5a0e2c19101e6231c45888931842308c59d910110a219cc51a8d2b12fa1154512874d181219ec108848903962cec10a848529f62b0c139811f23be2eea0c8c0f301e2231c458851b032230846118b3b17be20b488088510ce606e42738a2d145e34ac12c84e313a2243c48a874723a61a0421b87f907a63d3c0c681d700f60a1c7488b8c832303cc0c888c7167e2f8c0dc8c270cd6224c67e861501e222c435e821504222b1c2448a33183a07148678bbf113a522c5178745122a193c33d84390aca289ca3441c5918e224c59f8211091208545638a33183a2f8c28d8c270cd618544588bf322d215942b387450cf6289c236419181e603c4458885118fa2cf45318a6717c243fc51684e304222dd48e981c517e20644b0a8a33183507160798c7d17c222c459e821116ea43fc51a862b0cda18547e78565167a20c40dc80f1118e224cb0a8a330792433c60d8bbd11b2281c3a28465171d03ce46384c701e62f8c5f0860f17bd03ce26084cd025603cc5b9848517dd04ae4638b7701f312145f940f389821334307966e81e3231c44980e72146304460a8c13121a20b433589f71796417c3cb83a50956132c2638beb176e31a45ed40e990a212a432240e781d2039c07883dd157503a635889df21da039c60080f901d203cc35889df268903e607391310d62277c07390ed180203cc35889df01d2039c07c8b6b1246195c2d740f981d203cc35889df21da426430f822d1f1a287a079c6b113be039c5ff40e9a742039c35889df1805039e07993a121da146c0958b2301ce30a4074808f091103a609580f3039e4e8407380f9079a30a433980e921da30ac2558a731646428c5198aa1184a044c08f87ff17820e547e48823267251c422a82e11f8e2f947bf834f130d039e87693a102562c8c07480f3039e1ac40738a65184e21441b883cd038a07dc84c90a314662a846058c21183603fc08f86690ace18545de8fcf09960e545f08ae92ce659ba0e2c0f321da4e8431440e7a1da4e84079862901e619cc87693a102562c8c07486b12132428c51980e7181a308c60e85670c2a07145df90cf28aa2fcc8b48be2838b146c5198c1d105a19cc35e84cb072a22745178a350c9e25f40dc853117c612147c640e78256428c07990ed27422c8c07481cf0956039c82f83cd14be2a8408f8bbb0996591c44b412b81d203c49d090ed158a2b1c56484ab20be580a074d3a10a3603c48768e75163e03a407981cf158a2b1c51b8ac90bbe0dc41e1886d082e586451b84b90982132c2638ab915662adc54883ef0a5503ce0798e7522da0712079d16d07ba03cc9d090ed038a2cfc5a084ab0aae428c491812b0cae12e426090671661155e5ac8b00838b03c455240f3a2da2cca078c3dd22da03c459980f11246195c85190ed274216441ee80f317fa155c0e28f8d17fe300c2d7c1e920cd071607889230ca6194487591db214616441ee86b10a8e07142d7918d21224efc87b912320ea44ac09687d312121ba45aa89c51a76121c77541c58aae428c87693a10b220f748b680f11246195c8ed88b101e62ff48758bf7010204fc5ff95a7046e2f1c2d992ed0ef254a40e245b390de16ca2abd0ed07ba03c460040f381e243b49d083dd21462ff46008bff143e300a078c9230cae428c87693a10b2245b407980f12c8a08545a08b31098204aeb098b3c81e7419c25c8ade81e303cc491865721d6428c87693a10b220f748b686b11cee) (ReplayFast.packedGroup 6 0x2e4073800f28ea233429c863924e63132340c13f119a003c1de81392b7a1a043eb855309d235c2340c13f027222242748d73061e355a2c1cc2d078a160c34080830e9a29ba340cd0919f213446354671a3ee039c31588cd001e154c99c8823083e193c328867101f20ef429982df0ce727d4364467181ce003ca3a80c91ebe0e4c8c382e08ca3003c1968329079e51d2327cf5126591916007851b08be2ff48a481d30aa633cc42e84b38ee21c84272445f801e19d43578b9908be12ca31cc0e7064e0cac390862b0c6e1abca8f80e08c6f0c9c007851b17fa45240e98cf3100518ae0078427173623ba279c7150fc911961758e4e88b71bd472243b78ef6320c1db82dc805700ac71e40b38bb2003c22d84f323f2093c12884bf00321b8c2328533016513ce2ec80e7001e13cc09f94750bb250b422d84f30a6604fc19380f923f218a40668415189918a63b8846488b71764466845b0a71183e44f95c688b7176446690b70bb2116c1e5846a80df003c9758209125601bc89e45eb85f23bba2b1c56305f20bc479a45639e060c2c7d044f1801e314c377402f805e2232059c0b3064d116e2ec845b09e2233465e445b8bb2116c5b2856309e5177e3de88ba8bb3012c5e344f380962f1c55a945107262334279451d819a172a273c4e70d1112761ca849d05862ea2265c13f28e9020607394748097012c5b290ed17a231dc5e7404b8102012c85190b718ad020601293b08097012c5e988c10175012e2ec835f06e2039c012819d17922f2c5a1813f165a0cbc02586c7010237646b38dd10996035c28e8bad076a36ea2ecc50b17a616ce0128a1b0b5116be4e580308b5342dc19741d18ce207420dac8b303690f1e09f83c68993132446d429191660a422c8c8b310f1155e2a994aa8a57493419444e78de21e2a263c03b11b913061e693ca87b713041ed44b38c7218da257c6ab10e9126e24d8a9a89135144047447f8446414a23cd50907251196589800e864f4674193444189f64704344849322f20fc42774227844e1fc427744398d5e2dca219cec3001d0fbe112959c87bb20cc45243d7857a5322135c26b1e410e5e9cc914922b603e2090c16102410cbe1b8835f033a009407383d701a20cbc59d8b37166a15143048e81208a03549cc839687af0dc40ce80e707ae0f7410a8b3b166e2cd4b278b3c87bb06741ee821516750f761eb837106be0094073832f166e2cd459f8d9304590f5eb35819c872f45241964371804a475a1afc8b7004a224c591832f195e2cf2197c21503390bce4de89a7136e26a42a286a92716050488a422d8a8a412a0cec0251126039c0ce822d216e286c876825b0d9228cca7f86970d96195c8eb8635040e12e41ad832f0bd63ffc428889316460bcc4dc95070a8a30621aec7210e361f721add3992292456c2ad86e313b10cbe4498b23004a42dc28d90170a523f7c1e483cd22363e32179c7971821096e2448b24845b067401280e7157e2ab45628a37105a22dc1168aa504b62b1c3598d63157a09cc5618d9325be151455a86b9065e522c56080d1159616044459475084e0bca197c0251ac62af40738abf0a8a2acc0738abf208a180c5608fdb0f824152139c0251435096e01288b7105a039c55f8259a3ae286c55e93e1158508b66578c8b16862b1c35784b918fa2b0a0cec19d042206cc552867d18ee24c456341b3a5a20676012965283232a3c095c963111904862c78145095d046e3e8872881f3328c19740f3988e2c64569810915ed03c6038817a804b428c01240e98e6a0f02012c0e901e619f446388b10a3600946138a6d0236068c078808f0d8a2ddc34b819c81e303cc074811b034611c44638025184e20b453680f11162039c563812116ee03e40df944f090a3d1c5df92f1183a049c09681a108c609c454c8a848243231c0128fba8237146c463802501d203cc449811b158e2d7407981bf118e009428d889301d2046c6138bf3246e28d44be8a2d0982596c611867d01e222c4a7d86c50d2e43cc5638bf30a36118c22b92d5172214441da94b72c7e04c41bd8c1d0c0a38fc23c8f848237231c613867d1162023c5bb86c50d2e25ca012c0e901e619f407888b111262144090812b184206445ba81b3171e046c5f881e72c2e1b14349822d264e306c71f8a2d08ae0092116cb750a362fc40f3849f177a14541cb847f07923ef208dc0f301d2115c08d41c58d2a3c6208dc0f301d2068c5c7819116ea04ac53288c71162224c28d8be12a422e8c5de83b52c2e046c57d41b381e6118c074419181e604ac074889303222fc424f81b308c62e3c4588025146a25f4b1f8531158a0e5ca778bbc832303cc0df812b01d222c4449944f090a3d1c0f88bbd17c203fc87f8a2f146224544a38463171e096c1cb843306b60d7c1e982c10f522d5c8068496824303a4079867d024206fc0c8910118fa28bc5188915128e0714a2784851e8e07c45dd8bdf01fe4e9412d94b3072e0d6c1e982c127b5071607980e9024206448808a3512fa22c44638c7d17de127c2988463171a556c1d08bbb29de2b0a0d9c0f308ae03a20c8c8930a3612e41d1845725b1048607480f31aba1334b1d8b7316ce11545af40e981e603c4463889302421ab407481910366071433589f7178a075c5b284cd2cf1075e0f483a2838b1ab45e68bef0952)))) (q (q (ReplayFast.packedGroup 6 0xee43e9846708da20f420d80810cfa3b4c9de89f50afa0d941b6489b8a260efc1da889b0fb2020434d86d909e20d944614513877a0ee42368479077a0ee423383bd0a260d8c4558363076a1a6c85b48cb915a0ef41dc88c70d72119a456c89b1182226c456836106ca0d8c1b38479113e224c1df83b5077a0ee4463940b06da232c12893bd083627d2465d40b0db213c4461c60f02a207f4556436d92f23e347b18ea9200e402472c836d200522de32a865f0b4642aa45ac6930d2a10743aa48ad9136227c23c832d076a0ee412980571d92224c1de88c1256622b42bec5130af922b6449889f08f20cb41da83b904a222ae20d81c5277921d633f94f88bd721d422f85eb0ce11d5637e8755114b2124453489f8fb2226e85b8892912f1f6485b4893877a0ee42364879851a0a046cd487586160bc411480fd051a36aa23cc0e708f121b67638ec91abd17ae14385ea8ddf383c55446b1a61e17046e78d790c423042328c00d201e3b74aac901e8c473e6c276457d92f2489a27bc693198113c635884f1061e0c2c70e44f1ab8a3c9223cc3bf28ea0ed222fcef91e8a0a1c6c643b19ece403c7d190188237046c29984f08237003c1d8845f03a633cc07391490c56219c5be800f0762219c08d43b181ce219c00783b101f20ca4064862308f21bbc6558c2e8763219c1d8832d0afa13da1d8c0e710ce0ec43284869819203ea433c0e70795213e079860e89ef4c640078c05115a13dc76848438a5620ce3bb876b0651129655c849f094a003c55d44a389462f9a415c0670061200e356949e8f171e741e5468f80fe2b120f3c1e710ae1a3c84f4779807a23c406d463993160c82314c6291a6234cc1828d2e8c5318a4a2f8d428c530c0c1878d4485db392c17683031f2514e672582eb1c71119671e84651cbd0ff6aea8e3705e238721f4cfc106123c4a1e5c8cd07d21dc4007855309ca1c5439083fd00fe14e41e787cd07960ef4932877b18a63bdc2fe838728ba03cc6fc8e050ef237ea29cd42d143601fc38a8721001e14e491c81d30c5228ac0668179082a35fc5c743e98f16003c1f487211d920ff431c83cf02f918e6007878b07d2262c23083fd00fe233436486cb0c721a5c32b8533040e33da400cf952be63f023c5c3fd001e1a6c85b832707960f3c007807f285a51745c78aab01724b3a37cd5250df20bdc1788e268ef30a045c743fd801e43b47a883fd23ee4cb21fec00f28a20ff48fb88d087fb43b40078f5128ea0f3ca6e8e1308f20ff4229921287fb02cc1fe840a8e8b25c417e87788deb10b420580b28dd31d1437a86e903aa1de65238d828e8b1d143bc81d51d951de6a6c875185d2368a3a2cebf03aa361237ac2fd05e2478a374cebb05d63ae2363c7d30bf91af6713830b1cc51ac679a8e6d0612401a274c4e915f22b52354c58b0b0e39ca340cdeb1b920be46d440798ca6195c03c45638ac65722322ce9d2b7e0c2c3224673ab6619cc17c830b1e0919ce7d682f11e8519c66c082f91b1919164658e9c8c6f39ec17b8fac8c4751d400743c59d360f1230bc72100ae094a2c1c5831c7a0c3c7d7458385f20bdc74144f18d961b2432a884285b722b44ce88aa8057579401582f705b513b67d8902b05e23d2226ace8b20560c247a444cf9e963a34184902c876f185c35783b687f3337c638810718950f166fe8df905e2380216dc2f11c4500be359802e85b31dec24383b681fb29a4ae0407fa3ee2334073800f03a619c403f839313be42dc87683cf0d9651eca84869501fa19544538c2f17561ec431b8e1311a20b6421683ff1ea20ca216cd5fd0237381c3f3407f80fe47dc27a867103a62334073800f28ea046c29c84b90aa60b64a8484f7158e1ffc17f8c31198d0b6600783f9158d046e267807f23ee23341de855309aa046c3bf87cd263e2acc5568ac909c20b6208dc0e723ee074c1de84d50ce2154c299800f099e01fc466811b091e47d4328841b29424c546648e33154e2bfc65b95991ef9046e8fb81d3077a1354299800f119a046c77e841b0ce5046e26784d50ce2154c29980e7001e51d403f91f703a650b446686e7023651ecacc411b801e51d437383bd09da47041e282db2b324c7c08d8b60878b003c17088c325fe0f14a7488411cde40fc187900a89db003c3ca855b27321574371865100320b8226ac55323ee074ca1680e7001e13543ca9399153e194226ac533077a039c267807f23ee13d4338942d15662afc55c8ac7155a1354ab087ff2071133e33888cd01ce003c4278d47072651d4278853300de133c31188cd1a8e0e4c276407f919a01fc09f867101ce003ca3a84f10a6601bc2678d47109e160c311c65703962a4c31192268b07233403f813f09db19c4073800f28ea13c429982070d2e1b22267c4cf239e24aa037c84f119a13b403744f1909e233407385390c7213ac32284f080ff5144073800f027e51d433891f703a650b405c807f09da4ecc4ef89650c6e1a4c34a86970ca60ef429991230bf617e424a930d0f9a1f443289227049e114c2c1407fa85a04fc8fb81d301721aa41de86bd0d6201fc1e3813f077a04e4073800f28ea47dc27a8671119a35d46bb88410ffe1a0203fc07f16691af609f8aa68d63039c007813f28ea47dc27a8671119a020c3a686810ffe20d43eb8dee8d5350b409f91f703a6) (q (ReplayFast.packedGroup 6 0x1b5458f83d9045e1e7c62a80d107f10f66841954d1f1a06ac1ec448189024aec16f406f915e03e4299832d00fe01bc42744eb865a01fc42784eb00dd213e07c8103065a17d409c884e91870fc4a6745eb8bd603f245fc10323b922de20b8f468e771cec9a4482b80920314415489b98a2496423e483f82e20ed2412c06b28611e2ea4a83468d630ac4afb44f5857a02da251c4a3180112b601c9600894319548af446b85560ed21c3cc2b065e3002115c0c903a7039c07d412b8166003c0e984ad0256254c03f8c268257003c0e984a1095a233408d839323f21ac42358485025620fc693412b919a286c09541d3919a286c1c3800f09ea074a095c8230f1604aa0e9c8cd1436074c00788af02360e4c073807f171e08aca2e8e1a8257233450d8387005a208c41286ed025519c66cc84ee89eb074c12844bf8d6619c2095c6b302550e1e46683870e4a1c84444800f1732046c1c980e700fe02cc0078cdb03a607cc25f84f528ba383c2568c26870f00b437086e511361b8c08d8393001e22bc07c832d04be183c03f844702060b7c1c380f2915f046c1c988ab8102003a31bd2310c6e0c3c17c8e3a913f0f243f3489b95620f2a26fcc0317ae137c5b544db9ebe301407c41118222136c6ea400d8222003426dd0350b1240ea088c1111ba6162c81b41118b0e136a087c10f00120442298c53102f522567e290231d623dac0b38e2491273e1417b8e4c88cb1194a698f869093452487589088f7738543f047759b4a0bec6b046f98aee085a298c9f90fc10c4618889450a611bbe15b83b48d7305540ae8d888237231408d46b180fe2fc234ecb5b16d51946144843e8c2f02a44fe45d982ce2a5a206c849115d0756385840c832f07540cb453981d62c2227bc19d1591136685b8a1b065e03441cb8c25181e305c1168c1e88b70e7c1ce8451833a2e4a1f4c37f281e1e8a1e8ccf5192d0efe4e185d886fb0df460343bd885e51921dcc299269d0ed608183d0876317941ab8cd886e70884112832884df2dec137830505fa3d0a1b6c3e91c990d9e45e932885db0bb429c4363a51602c20c8c7e72ac61f8a081c3b9076a0dcc08187d70fb2227c110898b0f9a0644a268a8f0d3a24e20c8c3630322040c1b98721113e0ed427287710df10d8e0c8810306e6227c1dc910b076a262c3ca83bd0f3a1be47c683630eea0f8cabb419187720ed41b981030fae55bc390889f0c2e442c4c587d9077e064407384570ff21e542d284d91b3a19441b386b1202237144208ae486cf1e54377886c83230ee41da83730f2a040c3eb956f0b4a442c4c583bf084e373c732901f202a039c987410383220db40c88457076a0dcc1dc8e33199e332c12880b302060d841b38795077e0ef4073805b03de270c1ae83fd076106460c8889287b32ff42938e0e83df231c4444191877a0efc08183651b2e27fa081c3d902061efc0f787d10f761f4c1dc83b506e61e5411083bf1156169444d86f90d6622fca2686b903210f6608187d3216d040e1df83b50102114444a810307720ed41b983bd06620db49b994df0f2a367422d872511120f6459195a688b7115c1284451912a040c1dc83b506e61e5411083bf077a27fc44d88ab12fe19ec34b84f70fba0d742d1846d08b624b454488b70cc2141c1b583e708a122ae3ca8c410a25226e05c889b010256ea44dc791154a2af40428ef4912b040c1b983b50772226c0f786f91112109c45f46f9876a0ef44e18f8d0db602ca311cc012b4e2fe46018bff121a58c2081c3bf076a020408187db07720ed41b98795077e48c431185130b4a574cae68abc8c470ed408188c103de0dcc1dc87951b3a231c1df833111de0f6422b8e332ba62bfa081c7db06e60efc1da83bd0772040c1da83bd1182231c31181ee825304a467244a780a63c52081c7950166249c71984a70b4a040a311c6db1f1913b6276862305f20c2c78546bd959e2c1c582467188f222321d8c33120360ec4002447990be32aa1b9c47906e50bc6ae5867106160bc46d5469d8caa194c98b45a98fb21b6226acd0b0c0a343222dd55321c207ba1b9c3b506e61f6434d86d9077e0ef4073805b07fb583c46080e7004a13521b9d0b7077e0ef44ff83b5077e116c1fe805b06e60d9c1b182db0b5207bc0e590e115061a5c34e86a318e61b622d4ca1b01ce16a21fec45b06e6039c1df83b5065a0ff43e68a1b246a41542d4c5a909ab307c5648605182d116e1b980e7077e0ed41de83b9170a2aec5fc80d708b60d9c1b1836100b6583c26a8c031136397226ac3b50df21b9c27888950d7a135237cc3b50fae22ac73e88951cd1116e073832d0f9a48d482a960e86e7039c1df83b5077a0dcc22d85279576035c5fc445b877e0ed4073837314360ff42d4953287fb0ef41dc88c286e70d941da923506e61be41b7845b07fa225429380e7077e0ef41dc88ad11874e3c1b6846c915b2c3c68e880f0c0a515c690489b876a0ef444d48ab9d1238ac1408e309137142450488cb1f1920f661384ab17fd0db69dc81ef86da224c0f78697277915f63e081310bfd144e02680b9016219ecafa41ef837e08141b790f2824b07bc092820487b340b480a8e6507b23e721b6c513115a0efc1da83bd11361c841b6835d01020d9c36491f50af90db6456889b0e424e3428988cb0dca1b841df83b5077a) (ReplayFast.packedGroup 6 0x372c7e280151d6205ac730832b0f763a5480d4015850a1c14397943d126a273c3a985852035004e7b5808d1b96039c09f80151e5a01147e2832901f209f40b58eb11dce0cf40098218808b406c0468dcb01ce040c0b8816f0fa23984758902b0b8226fc1d840159ed602346e5821b01ce3104a1083331cc205ac18c8eb11f32030c03284010a76106c21280931fee3b840c08045002a241c0cc4333a842406c2a185c10126526c6084239867e31fc1d3800929aa2532049d143084a235c816408d808e04fc046828304fe0a1c7e28f2d20460f2488e88ef0f2a398480d902d202617043878a0e811b011c049808d0af608e480982632046162c80d426381ce4334a338c7b14361f6c07c42398b0e406a049c03b007200dc8098f2d1dc21c9c9a8408d80c6011c09f808911da273c0469023098e4f0c76a90131e5a1c0c57584272059023609f8063011223ac4a888ed136a011c073901b0126184c04695950e36404c2e08e611d8e44749088fc51f320ccc1d340938f9e1f6c81582351f89023609f80630112239485a8239011a3f1411a902b0f9e286a046cf2d027e018c04488e71242239485a8239011a024c37f92688473011c1e787db0fa240ac85b873108da10bc13140939e5a04fc031808911ce248407380f9011a03ac10c90e72025023609f8063011223ac4a880471f8a0ca407c8235205620cc26d8c07230e0cc422d83aa808f02348118093079a05ec073823901f21d7c3ae91412026406c6e5858706523cb47e2827b027e011c29182a7200e3dac1bd80631dca2ed2049c08d20461d7c04f80a9012613d2046c3cd04723f14073813f0e8e023475883bd0982497c1528f6a898303e4234cee706510ef63a3808d1d620f3411c80f9065203247e280e71b960afc1de8265205649c4809805501f50ef63a3808d1d62018411c8f2d04f604fc256901a811b0f3411c80f906523f140b582bf0fc214c43d1808d08860e56291900684730e5411c80e7027e0acc14c90231ed6131c80984c1219908e61e68fc5027e08e418c8f990562372c13d82b30532408c7b5872f00c60ccc87a423984720e561588dca847308e415983cd027e0e548118fc51c4a16a21cac4691d610cde19b853884730acc1e68fc501ce04fc1ca85a9204609ec39784c713ba404c49a90cd19b6273c2bd84270ea61c0c816408d808e0acc1e68fc5027e09ec1d6894d11d24434023823d0482014c2e780e7204608e46e58533077a0232299c57b0b12157c809423982d60a6c2994047879a3f1413d80e7027e3cb411c90230e0e1d5421f80470072010c8098dcb1dc202b48518b4c8eab08e481183cd065203e40648fc501ce3b9c07d84691b960afc02a8eb104ca404c938902a84730f3419480f901923cb47e2827b01ce04fc3ae875f2282404c3898047087e3b9c0058dcb08d23ac403082390f9e40ac80d83450b0e14e61d58fb726f108e677080470e26173c073813f216e33c480d90310b0e08e2234c3cd1f8a09ec073813f0eaa0eb44a690b308d23cb407c821924b2404c6e5905b20461d7ca3344698eaa0f347e2813f04f60eb44a6910d11d211a42e780e724220f3429c80e709823d348098e61203605f42e082b51a1616148114469879a09ec2e780e706560ca492c823d1b96406c159902327f20ef60e7829908d20ef47b54755879a039c3aa832b0652014c50c4755879a3f1413d80e7027e27e481587551ed61e946e58ee701f20ad43dd475593f20f3495246b78072406c81187e10b161c1c76a82651ed518ce7b5833f21e24b4a2ebc283051e3dac57190228b9f046c007839300fe039ca3a945d1cc1146e3df8baa86db13cc27243538f9a1f64453425981ce067455f8ac911822b14417835304b22b1a1a9c19d159210bc51b851b112211a20ecc4a91012407a065c0cb244101a6403802d064e1dc438e80690ea9032e1b682fd06063882034c887110610a46458864805b00b49c6806900a2032c3b6878f1c6a03ec31990b7245d032e214871d0eaa1c7406584ef0fde4e343ce86b681971e7c440879d110e4e346f1406991064e34065879f00d1032e441871d0de61db43c78de30c66207a034c069005b10a4016406991061c7427285d70b9e4e3402884ef0fde1fb406583530d4a060c01884291fe230ec03481d900e605ea3cfc42922c91d5607384e489d327e40bd40f395e603cc274465b8e361d52251d4e327ae128a2d4c2991ed514ce44a901a84c31cbc130875289e30f340b8911d0f2a1692267c081045d03ce45c80f2845f01bc19680f9020607bc11787d30b52120646080e70ef60ff485180d10bfa188c63c84b907b10ff607383fc87b31dec2fa963d1c0508be1ec822f0dce07bc03780f9076a040c19682250db2133ca7487dd090227e45668cb103e208343078019163e2c8c8f6886e899f039c3e8875f20f22c7c591870d1a2222cc45643d9845e1b9c0f780e701f201bc1da82b929d20f64240c1ef01ce03e4081832d0bea213c09c88410c1e133c1fcd54110990f6637385051646149c1ec883d184e50bc68c43d9a9d21b9c90588410cb62e521dbccd319a222cc66a422f81f2040c196806f17560b7463c8c83076e0064013822f258a420c0d586f508761202117c0f902060cb416f86e305ba006407383b721ce31e430780270dce07bc112806f09e2))) (q (ReplayFast.packedGroup 6 0xe44068063123e073c119840126e9021e15c901b00260c547308159155d01160bf8fc5002a1ea40098045010e0d9415c84330769021e009832d057222ac1da4063869649e449988eb0ed2018c04580870c0e4c22022c17f1f8a3cb401c901b002a1ea400990230e0e1cb4146858b0ea6278c490899111be100409583b503323e6493e80448333408c0098d4b019a0d9412f8d7b0ef61b8c37984cf0fba51ac0f886df110a209c30f862f06aa404a0bfc17f002a0e44194801303323dac9e48c85090a1e6a0ccc17f002a0e4407c8f2d0512406c0b28039002608d42c3901300aa26820bfc39106523cb4144901b02ca06648118633001e406c0b2839102fd0666144957082ff004c0cc8aba821b004c55940159e5a3ac400a810d1f8a0ca41a2817f1b9600e4144901b0bca0864a3c894d129242cc4e691cb24d108667e2901b1d62052c06487a91a9608647b5823526b2162c2c387632046404c17182e12b06174c2e695e884333f1480d8eb10bca052c3d4801304324f8ca3a4219a54a2b820cccfc50a464744803417f802a04341948fc51d621ea4009901b02a617940bf93e3158105fe064801313f9043680d817f1d62005418a8f99068e250c4c183510ed204346e585e52502408c08187af104a1cc47b5417f821a372c00985cf0ddd043600a8eb100260434a3a8eb10f52004c80d93e32c09043618a8f9906a2004c08195db203500fe00988aa802b3cb407c832d044a3ac473087a92036051c2f2817f1b960054811860d007e404a06dc13315c100fe02780131a960adca31813315c20a040818f6b2696166c989401582fe372c7588e612036051c2f2803f017e0aec7b5806506ae043447d88f1002a404c2e080da802b0054929417f9d62406c2f28e61028e02fc3d4817f204608640cc857b01ce005463d42199d62398480d81470026404c2ee930f0b8241f458b4199a036352c0cc827b04fe3dac1b08739253630d43ed865d0896005c50d908f222d066675885e50f52004c0498f6b05462b720bfc7070e5a0a342c58e1881e301941ab8b10812701941ab8f88811b03c48094077883632da023cc3d0631011614f8f6a802b1f6c50d401381ce004c00a8dcb008a404c03b901b0b0e02347e2810328621694023816d27ca3982023c013008e01dc0468fc5020649d481582750dd6011400a94310b4a408c6e590132036161c09f8eb1278a17943068cd71cc20d448c78f98811b00546e580452026406c2c38077007614ec0098223008e04fc1c8808d1d6205dc0308199186a024c198902f0fc60e0c1bc90071f320ca4292821d018630f41d48a29129a05fc46a41999b9601841c890132036161c01d90230b4a1f84147927526f20cc41c183790f7e23948038f99194e23e40618337099a042a049c0610f9e40ac2f2809326f223b44da8610811b0e4403b80150026088c02384350fc21f8c39c808d186a4a3457188b12686031408f8329119a401c38d8c3d29c2014c2918a2909620f942398c6680ef004c038801500ee05ea06ec28f0512408c61e8f2c80ef00546e580452026406c2c3801300e23ac403b8047027e0e441e781030792037445887db0fa6408c2d2902b0bfe17943068ca119ae34341468359062103761e480151b960114809901b0b0e004c0388eb101ce04fc50d90b7245a382c7708e610b8202fc30987791365011600a8dcb0026011c073813f008a0374811819902060f2437d816d1e5a3ac480d8039051a1c1c030858b011223b44e787530e56382c13a419981ba408c0228055002a372c0098223008e3f1414781990fce1f84466843524ea1cfc9478b9706f21efc32e843d200e15fc24784731865066600a80dd008a004c073813f00be01dc03a8dcb20463f14147901b01e23cb419486b7095903c686691490942280206ec013008e352c13185990b2a0374ab9928c81bb039c02280550e32439c50d87db002a03c4009409385123cb47038319132a3e62022c0150026011c073804520461c64046810328621f6c00b8a1b21cd02361958ae302ed01163a38013008e011475884350fc20f243ca8d5b0659011600a8dcb2036162c73080350026011c09f80ff00c205dc1e487951e5a0cb414687071dfe02244f2902a802b004c02380e7027e01ac00a810302e20f240b782a1286209d47308eb12056408c80d86e10bca33fc19687810c1a404c020d0a321cd005600a801300d6088c02380e7027e406c3f08739249630d49439013085e011473080f906561704020804d0bb63104a108a3f15c60b4c277826d08020f9475887e902fe03747fb4045802601ac02380150fc230d419892870e72406c8158fc501ce04fc0b58eb10bca01147da8a3f200e148c0fe83a92656043a022cc4108d100567e2801300d6088c023843524ea4a3c758838306f2401c195832900a60e2429181fd002a310412787e70db6233462c841b08e500560fe8523001e2daa009c04701ce04fc7b5808d1b96004c809924b204600547e287e1008a05ac758925f1c4a1e54291832906fa401a022c0e70026404c00a80f92146452200ac0e71ed602346e580132026492c8118047020605c41e4816f0f2a3ac480d8f2d065a0a043bd80150fa640ac2fe85e506ae320200aca1b2b19004e7b5808d1b96004c811801502e205bc7308eb12ad2406a00ad023011a) (q (ReplayFast.packedGroup 6 0x1acc1b3400789ee2aea000c03d0b9e0004730815d203500060098001000e3ac40a486ef1b95001e000901b02c636446e54001800240ac0038dcb2036054475883c30fa6475c868400782c6406a000c0090002001c0098035052e011a01ac0090002406c01c80070f52004c3f087e318820a7461e8dcb0f2a39849fa86012025002601c8f6b00123f1401e80351b961e941ca803f1ed600247e2803d067e0004003801300860cac02989a080870dec559403f806a372c7b58009007a406c00080391d624d640498769000602fc7cc82191cc100d67b580350562001a01ed5871f8900d60048fc5067e406c0008039000e004c3ca9013006a057c0a981651cc23ac46e5886d094e434461e86ff0b7615ec1309022806b001c00087952026406c0048fc500721ea43f085db1882094c6e580330b0e08d2004c0010026011c15580068003406c0048e6102ba00fc00380131a9600d46e5804d00023dac021829b255a4c4c7e294970cfe0dac13593468003001c01a8dcb0072004c00082ad155d00060048e6100723f1419f83a7129a252c88688f124da00049ce40358012398480d8039000e01ec01a80451ed600f47e28235047215ec2c385bb219a404a01ec007062600f47cc4045807e00247308039000e1ea400980431f8a0c4c14b832306d6525c7cc8ad925061d0c1a780cf200e072c022850b0f562b9a022d01b204600e400387a900262b8430688290119010e01f80090072001c3d4801307220cac1bb804306865782021d51515b100fe0048e61203600e400387a900263ac405f85e5028e03c47b5803f1b9601844ca8f9906263f141a2957f265655e201fc221009a0a6c06d4009a03600e4003831f06323f147cc80091d62054c8204009800e0c7c18c87a90012372c3f08007056a0112004c007063e3f1418c8f9906721da480d80530072059408690db074e000c004894d129223a4863880d01120b1c7b5858b070211fc8118473053a53841f28846807b00e4003831f0a9a0304730403984f600f401f85cf002600e47588007008639840a183b5062601f47cc403f807a001c031803f06263e6201fc007007a09ec01c8eb1007e372c7308141002601f61a881031565018e13d8013008f173c1da403f802600fa01ec0391d6209ec00380131f8a00f40238dcb00c2052c14780dd1472408c18c8e410e364f047cc841b1dc2087406183471fee00dc0434047800e00f40298fc500723ac413d82210f52004c03192ad1ed60a14811804706c6406c0998af480c7001c01e80132bbe078413d8013000e00f402994631f8a00e43d48d4b1f32018c81182851ed601ac9a58fb526b5018e0ee8ee103c209ec0098007007a014ca31924f205a00e47588d4b0e3630f41eb83470a9e530449e90130af60d0201ec00700c6372c02680391d623f14730814504f6004c03e808b0d624d44200841b1dc23fdc0c0821f007a051451c80bf19da23cc48288d5032a017c0e780b08117001c01c8eb11f8a39840a280631b9601f40079143205a0134195827b00261b8438d824b2046497c7b5806b255a28fc98981dd200e15542918afc80fb450c7308fc504f6004c7648cf30f2a0e74719885d158615642e7852680c700e47588fc51cc20514195834504f6001c0098061051e0a0c01a90231ed61c6c39c91d12782018c1298251073a005c94684531575018e770827b00723ac473080bf000e08843d48013001e2acc16782d309de018c20d843d08b1018e803801314723fdc10f818113b623ec08581f70d7a51dc464403984f6001c01c8dcb00c601f47e285d7065501f600380391b96018c13d8229002601f41918f6b0b9e0ed41898f990696040c73080130d722aca03ec0391b96001c0318e61006a09ec0099023050e3dac1b585e1292e4ffc03b8f990dc2401c7fb848f08e608743b480c126a20d3c57882cd14fe3b8403e8087ab5e24f2031c27b0026018c7e2803f863e00fc1da406380a6031413d80131a960a3c14190231ed61c6ca708071251a11fc39c93c1089611240e38761211e520407a4039800e09ec01c80431f8a0314110882b00c6408c023804480c7004c13d804d267606f403380b50cfe352c1428f6b27fe4d6c77595730ade3e2a022c0070026013499d8221105606f403380b50cfe1ea46a5871b29c2165c2ce8735033619943f594810a7e4bf49fd87f309dd010e2e7883f063d00e613d80070026352c02180391cc2001c021827b0026173c1da83131f32030480d8f6b0592250486494331dc200f40ae80d880873984009827b009a4cec03380b50cfe352c7e2832b0a7a06f40218f6b050a408c2ce90130bba0cca021c377269500e61b5949704d64a0a00ac0551e29001e00a8f2d0f52004c80d80391b96019c00380630b9e50cc15b80450dde3b8481180430e0e1cb486b8929139e1d4c2bd8585016a013c80940638f52005401c8dcb000e3f1419487e12036004c15e8f2305523dac19f946f02ce40bc56c88cd06f60e5456d40079e5a001c7e28329051609f481182a91ed5001e13d8f2d0026352ca19804520460a047b5822306d6525c94180070e86110c21e95731516078419680b92aaa573ca14404580263c8ca3787db205d00e679680450072406c8118707235d00e6022817f1f8a406c00a8f2d06463dac13f8039010e3e6201cc27f001e) (ReplayFast.packedGroup 6 0x6566e285c51abd05fe024804d01f105960218f5505163bca0afcf09247a162c3a295f0818f031c7098326818f3d4406390a32659031e7a883ff064e1bd450283271ea20ffc37a8051271a002c0af80c71f6618c49ab415f864e01447998e0b04ee118ca4d81aa82bb089c27c4153a4b20a941c5414b801e27fa0a2cdd10b0e40820a0c501059e139c747412b8c361bb476989f081a703e4195817d18821eea067c0d3019e000208dc8c1004a58da079c0f3001e04ac34d846b02350436460810c8257003c46384808237001c46388c101ce0cac34d85db09ca48948668d9d2672331c07b810d81e20094b0840f7801e1c3468887ff0ff903ce00783fc81e3039c4608025182d037632286730bca13b206cc00f077d01fe007846c80df51f4313400f801e046c1c9400f919a0364007806f27e2039c03f83cb28ea213a037c00f0102219c03780d909d6003a037c0dd01b2003c629806e81bb219c06c88ab0659036e0df8d9e81b3219c03f862b23f2233409591d70aa611849ea8c2715ca20d2069c0d32aea3972069c30f12a9033e7f183031cf5030610a8abc817f535c36240bb8bd6246a058d5ef029a0f12049c5750f850236aa68fe88117022c2048eda8117022c76084051e3d022e2078d50811327b425a4069a1464ef42f3406381ce0f2c3bf8e51096e53c406484452706018c034807701f6002c7738055106e21dc02d87e50b4a1ea426c8c95192e326c5088c98810f068c469407781ce12dc3b8871501ed01a60318e51096e11143b882250192039c1e580770e2a1ce403e84ef00d20fc42334077896e018c77f87e480c7394425b84450ee2089406494f101ce018c03b826504d213cc03ec4e509de002c4094077888a1dc411291fb1dce293423184e509de206c468881280c7394425b806304ca01da031d4f123f602cc03184b70ee23944073807d044e394425b84450166018c073807d0ee21394246871080fb3b9c5264077854e1f92034c0b31316018e48e80691225011e4308a6a800f039c3478007276623040238d6300122af43bf8abf146e2b0440888bb1f522b0a023cac500fe001c0238ac71172018c2529377156e096458e95a480c722e49d9806315724e0c9bb8ab704b22c7455681392a823ad2031c0130efe22e46a780e7157e1ab49d98ac10b5a214c43d8a1d1446264c4e88aad00c64dec5614063917219ac3ff906520662adc38e849a808f01fc55d4045808a011c1478d94808f011c1418f6d0f9e3da2023cdd10f9e3722022cfcb1eaa36b43e78dc2808748ac7e1827d1e5500f66e68dc71abe1d949314035806a3c3c1418d84806b09f4ad84013823623049d98035001200e4009803d008e010c07c832d008a0f0a021c047007a010c0098039001200d49d988c10236039ca3a8cb30786245c4218049227203cc6b64047807a1edc3d88043002600e400480352766230408d80e70442011c1e18241047a08fca3686d50dfa186c031832b196648fc62885b90d5e208c464807701e6141428583f680ef0ac46b64063a766230407380d307ba1abc41183ef1192009c76c4047807a004c01c8009006a4ecc460811b01ce0004a3a82ab065627e428d8cb101e638041838e9e807b00e401e82ab118200e483b803d802600e401a88c1007a0f0c3f1403d81ce51d401e80f8808700e446080430fba0ae43f140439182286c03d80130072002401a93b30236039c3d8804700c60cb4a3a804280c7452403183c30fa251d431b95f10b4a2af46068c0b11721352031c7e706560a746598c3913322aca023c8c1143601ec0098039001200d49d9811b01ce000402392112292018c1e1823d0fce56444118aff0ebe2af4ac7901e80c727e4566851b017a32c40798eab1c02075475640478f62004c00480352766230408d80e7008651d4022c9f90a36183c65880f2808701ec0098039001200d49d988c10236039c1e189170fce03e429580550ebe32cc89c899901e62af475585871d5900fe71682fb1ea500f6460933700124ecc08d832d045e3ba416c86af26722b4412f80f30c1d00e6460803d02364ecc01a80090072010c460813901e600fc6b6936d0d261a540228e9705060a1c13f8e9f1d5e3a4c1da87d1083a0884189865a808b4db434a8039276604e408d8035001203cc01f8d6d01ce010c46080451d5e4a6c61a937726d200842b490730fa20caa022c695051e0a3474f8e93076a07e4189807703be07142874043970a2e3c45c8b90807f00e49d992a7082a3e2c073811b118200049f68e011436444c755953b0b8a4f1a01ec7bf02061f8a01cc8c1023600e484192cd08d900e64e393b31182046c0738cb3007a0ed49dc846d093602ec01c8d68807b4ecc07389c71966046c19580f9227a019c01c846d25661094233403991824ddc1bf9472806b4ecc460811b006a00e401e88bf02064dcca76913b06e629c4236403d81ce32cc733803d007e010c89e80672ab9010e19594df078500fe0738cb31cce05546e88067026e475c20a403d9cce039c0008abf0b86408201cc0351182046c75a9083259a11b401c8abb04b22ada01cc0e700723f2c1e194751cce1b9c0a082ad1ba100e60a99020806b4ecc460801302723ad4aa083c71559004e08188c10f7e1f8a000c0010026173c55d80010026067456488c1205e2b1445c8ac70013))))) (q (q (q (ReplayFast.packedGroup 6 0x7e45fe8f73051d04ae00781f9234a0304073819b025627c43a6934324664c9c2208007010624440f580f11a010a9e111920113e2066a151c7cb137d0a8614083ed07e6315a140c8230852089c0c5406381ce018c02482810fb21f2c14282a124b248fc29a8ce485430204142c16b137d0a0603182810092039c24580810d96076607d865310fd018e3bf80e7050a018c2d8848b03b2286c89682a1216e468405c83c30c86465c3f283270f7241cc53e8689001e0c9c0688a1b2766111c2fa83eb03e20a8c24942a181ce076450d93df050a42dc158851283b3428c150804d0fb2190c3e58063091616c414280072766039c89682a9047a02cc41182a7004a043461581d918490a9e0fc82a7000d0aa605a806702650a9e007804d137e019c05a823d19ce208c33342a1801e1f643e58063091616c414293b301ce0c9c068805b214626fc8968067213a4c0c242821b19d60a82151c4b905cd0a8600780c111621dfc5fe828f27c23002147c00f1a3a12bc68d406381ce43b4851864f051e1b2c36486530d26448c2fc84e50e42018a147c7d90f9626fc1478721064e0a7e02d851c851f43b407387d909ca1dc45208326850b0a1400788b1146604fc9d981f9051e0674b2a428f801e07e4458808f001e28cc5b54285850a1c8438e848b00c641540b787e480c71f34031923905fe21040fc4285946642dc50d93b3051e0884ab7804d0fca1dac3dc84ef053e0a141978550850b003c51993b3050a07e214fc2210b62242c42d86b31032222a14dc0e7063613942d886b31dad0a3e0078a33276643b436586c903f2194c34985f90f9a0c9c0688285850a300c0078490850b003cb1481f884fb003c13e808f18890a06140816b0d9614dc3644281a16e286c073912d220d09f600783b7065e338c45c8ce084d7286c07387e70fba09ac394912d04fa0cb40b8827fa8ea0f0c9f6427d84da133c1e1955e84db040c1e490b7079a56a4566426b9436039cac64269a9d2246c134830b10f109a648d94e908be0c3c4b38d5884cb088c9a381cd2465098e17886730b1603f2130c515011a2dfa12ccdc108063722128c0ab018108e600783b50625057e0af82338b4a03020fcc21b046607e4460821b2ca608ca11ad2a7035108ce10d8b750466012c2d98c288467086c1b892a71851087e0f884fd0dad086e0078bfe83f330a4109819c8373003c0d480c117fe2dac07393b317f22fec9bd8bfd03722aeca97820f0b1e2ccc1798cc3258230020dcc00f1182023c4a7858d0caa1b243d49370835f056c7e541a9801e4ecc07388c1009643b40608c0117f22fec0d48bd71436003c5ff882f2a562ff44cd8a43136e06e44d48b33222a03fc84141a9801e012c9d98bfb01ce2fe45ff90ed18022304060947326f61ea49cf404ba1da06a402588b903f243b40d4804b117222c49dc8b3f27663074073882f0372286c06085670d763054301866f18463ffc30a8a43130a21048b3404b809645bc0d7821b093e230407393b317b64f34810421b809643b40fcd16f17c5012e00790ed035e11c410d84a31f1a012c9bd8c230182230407393b30e82305460e81f9000e0f241cb822c83f3307447a858f042a020c0fc421b809643b406088c101ce4ecc60a8c1d0c0640820fcc1f9167d012e06081af0352086c0cd8419009620bc1d2849f043e23040038a1b042a118c59d421f9466230407390a318224f3c810421b905e0e9424f84bb1972285c4be91df138e428c5dd4219a5fe256439c871b09dd07de558947483d7375c6e484751b5106be61f81af09a5077e041819a835f30fc06081af03ab003c5f341af97e222e407390a322de2fac5f78bd5105e4f820d4c1a92766306a0d4c1d5035203040ef8bf1093e214c2b38ac50c0e039c460801318261dfc2d681eb13563314a8c91150f522ef407f850d035d07ae35689a309c6171c43e85430a8a1fe46f68c2083bf2c74b0a41d583aa30fc5f841d5a77206a424f88c101822cf45198c1b23b6286c6098c2103aa4fa400041d58efe1e0c9d583c9252506a60608c27117a0024657877f167a085456291db1466186450d8c1318361ea45088c20818307dc0ef8c0b0352030460641a983ee2db40ef81eb17d2295c0d48859186e2ed4448858103aa00220fbc1a903be23040fb41a98352303a0dec4ab037907ae0f581a903be303c4608b9d16da07de85b92b083d7077c6f481eb181906a60fb86b303be00940d441f988c6066a0fbcc0d03be07ae6058c7701810786881821683bf003c5fb41dd879a066a0ead1090939030645c81dd16da302433587ff01822cd40ea8b1d17d23fe451189d120ca205c5ec41d5981e07540f540c19812073c060832f181d0306060916f17b103063ff866b117220bc0dc9065074a282c5f4896116360f4c21b84c3176a433c06041dd943623040eac025181d06f63c18000834734b4405419b8336231c0de8b9303462e3a0dec00f170a066c35981a99916286c19741a381ce2e240cd8d63170e2914a068009102222ec2ef87f903522e320cdc00f170a2e445c788b901ce2e240d18b8108da066c4178b8d27c22e1c1b893b91725068e5c88b8f034602cc00780e717122e1463b8b5f090a45bc5c18c4f1725068e0078b91170a115c5938c7716be45bc10a84508337003c0d3846c83333f046d685871f7d) (ReplayFast.packedGroup 6 0x4e3405f800d14660f340d88019009a57c40fc819b0e9a160c525877b0bf906c6007822104a6093c37181f5255e1a840f0418b82ba4e3407380531c6a0c7a0aec69f0bf61b1c8c5410d821a26fc3e986c8825725fc3e9907c821b02fc00693b30fc21f043dc810d06564b5c9a0410d801e02fc00687e10f824ecc0738eb3021a51d45198260821b003c05f800d0fc21f043f388b12766039c09590990182433431d81f903361d3408693ed14661454046808f200a40dc7e8852918b90436007800d0fc21f049d9815d14661454086415d801e066c0038083225e36d2095d099001e08f405f800d0fc21f0475987b90fce231c9d980e70182433425195f1280230e45d98025178102fe0739099017e04ac2db815d000e062c15a82af023a014c07a418b8e361d84ab187370bfd057605f90990e364f143b083cd0ee504ae2fe85fb0f9e462a05fc203001e02fc095815d019a1b149de865322460b84a1485f5088e121411e846c82bb057400681110655057609580e702af014c902412b801e00349d98a3302221f8c45888c7277a07e4047825b16d504a602980fa8247003c0fc8c03105a02cc073863b070e2ff481891b082231f6c36440bf801a039c08187c100b60cac05f907d0ade19ec9db87ea817f016c3e08103044202fc1c5829d043102fe073800d0206016c19587c10442014c0948027024603d2031c9710e8a1d446c2400d801a1f243ea8096801b003403187cd012f1b2c364865320a1018e00680630fca044405f8693012e022c93384432869025e00780bf0d661a5c34a869100c6003404b812b02221f943dc876b234a03040738a1b273257c49d98721053657f427784e502ae145428884a31466449c124842b000e049c08e4157943613e485b88c28257088c110808a8223003c0738063234a003450d93990182044404b93b3017e04ac04685f523e904ae34b85e8817f003436440978206465a049c7b929ad00ce0078497092a0fc428b400d81ce018c8d287d9012604ac46387cb00661a4c34f86a10b6e055c39084e50636025c05f8299001e15d42ff91a50182039c86695f1118e4ecc006815d0932128a0aec6430492071c0c5400d801e4a0c1c0857d092a25e40064097801e055c0738063234a1f64049812b118e1c84272831b01824334af880330b6e1a8434f86430f9629f40f5823d047e128c27c815d1b320fd40708c57036200c433e809683d7469406080e7219a57c446393b30c76071c0f58249051107ae0078255249e33940938129224e4abc287808d0019071e007935100360954927841b038e4bf47a7418b806201c4672415780c61f64019869301260c9c02d85b701ce469409582e101a207e446387cb01821dfc9d986c50cea4e645fe81570a8a0a3a045c9f1057e066a019c00f0fb2024c32188c70f96018c8d280c12766039c92b85f90bfa19840f5848b14fa00cc35187ef0fea1a2407093992be2128c045832700b634d2045c00f049210940c58129024e023428a800c8067495c3ec80930c861f2c2fe81eb14fa17e42bb865f0ca6231c03191a501824ecc073803306364334af8808b0c760a2420d84270fed0a2600784a310463ee2045c00f047a08fc251808b042e0fc41fa84950252049c28b42818e9a4d5212cc3eb2099022e3fb904d038a47f44114033801e1f2c2fe81eb091617e42bb86590cc2194c92b81f90fb2024c3218063234a03049d980e7064e034402d909d019a0a8c0cd82bf1fa610f422184550962124c059803303e209640ab8cb50992022a0abc32701a246940608157051109662a182812be20a7c12c8d8a854709ec83089f0853f1d342c2819b1b7e362415f84031fa6115405942899c3e37746b08db11bb6361c3a6874b2961055e19380d1234a0304935828105121d343a5858b1fae39c479c8157087d0a2600791a501820c9c068926b0502016c9d985e31ce63cec7ec904902ae0a248318007075a10fc7b88a3312921b343678c93139a55ac08842818b0e16247f08e791e82055c389865083d7039c03191a50fb2024c09588c709ca1c8438f829f02bd04ae06087710ad60c9c23290cd2be22e2c2c482ec8127231c3e587d900c6469407390d3012604ac0af80532bfa1dbc50c85fc8257016c8db40938f9604ac2fc86930d8a003c9d980630fb2231c19282a703d629f43e5812b0bf21a7c15180c5063a469486980c10efe039c33a867d29ae4cb4038809300a241648be8a3302464134649810d811a0442049c00f0cea19f4a6b82810caa07e446388b1234a4ecc501846d012604340038a33011e324c12d8a5d066a3112086c67d0cea231c06093b301ce0432140c0b3035a102c21e8c5683d71f2c09585f90d421a7c34993b300c61f6419282a705460c7424591a50182434caf886ed0d8a195432b86750cfa0adc0f586ed08aa0aa427c8280856f003c0cd89f12686418410391a313fd0a0600782808553003c37688c307ce0a0623682bf00e209e4098838112f204420f5c00f118e208c25188c30fed04ae03187d9064a0a9c151831d091615ac8d290d30f961dfc329857514fa4b6c2f985750aee196432f86610ca6231c15380c5234a04ac15f81eb01d6257409182792146403414083f283d7198432980c5118e03049d980e7000e416443b81e3021b07ac012810d184a54dcad68dda83d7)) (q (ReplayFast.packedGroup 6 0x1e5a093c2a3055e043208ec117012e0aac11c4117812e001c0498079038202fc019869324ae1abc35986950d220884006811d06561f9c3f194c7019a111c2fa837f13f2092409686d3024e12c40ab842b0caa2a5204bc079017e1fec04981c1001a06441e4809300f2070406080bf01ce00cc3579149001a025c0ba87d12ada0432049c0790382030405f80330d661a9c9d980e7116207e43378093146605f404783cd07922de45bb8439033621343ff874d0b55024e01981f900f2070406080bf0d26495c00680e7000e045c195805b088e04ac11e824b03361d843a68092825717640674117800e00cc34b86930fa617e43308117040e12e409582ab033504ae0e080c1006607e433780790d5e1acc9d980e728361d340c58c1718220a4414a41178fb6040c00381c1018200cc0fc866f00f202fc07386af22921acc00693b30bea04341e1819b28361d340c58c171822078414a8b6f09c20a4203cc0bf00661a5c349800d00f217f42fd86610aee08a43e98205025501e602680bf00661a4c92b86af0d66088400693b300ce08fc15a82ad022e1f8403c832b0f66090411e80cd06fe13bc2238823096228cc6cc8122847f00cc11481f9116201340e080c10d5e1acc35393b301ce066c05b80b50e9a062c2448a3305ae0b645bc8aed087108a602681c1001a08a485b80b684530ad415687e68383039c01986af22921a4c2b7867b22ba07042d040bf81ce00cc35791490d2602fc83d9259270102fe07380330d261acc9d980c1017e49642fe85fb0f52194c1148a330d9607e4458808f16de2de45bb89f3087108a607380bf05624fb205fd3b3017e04fc519822902da07e411f88b1011e2de40ce815c847f00343f382b3032108a605f80330d2617f42fd8653169205ea0abc71b02ad02fe01980e700a61abc34980f5247e03142fd86530cc202fc0f184252419055e11e94c0817f00cc34985fb0cc21a5c102814a8067039c019835702ae02fa08bc10326dd02fe08b80bf001a08fc3f083c306ae001c11493bd033607e484c80c10f2202e435c8902847f00cc0068363025a0d8407380331eb61ee43d98357022e0dfc11f844686c700342fa83618d921f4c1954357822e02fc00693b301ce227c4d288b1118e1ea40ec81f8847f08841258249042e24ba0ecca332146426404780c116de2de45bb89f316e504a6241911e822f00cc07381d9022e04a40ec8033017e003403c83cd02de1e548d286c50182194c086912304bd076601980bf001a039c253807905460ab48d2800d017e00cc07384a700f20a8c156938d02060304866810d18f21dec24383d8821b57c431b85830b0a162c3ba8dde80f31f844fc832a806700cc0ec808103b2001c01980bf001a01e43f087c1021a0884195811d0c522f743bd8487009a19842bb857f0be90766019807901ce05e47c081d90d8900ce086803326d62a1c03f810d006607c451980bf001a01e43f087b90f6608840738241047a08fc49784470b6e03d4195400f801e1bba1aac00f107d0d3e0078622808f003c023408d801e0232173c00f05cd0d2e007869c8687003c1c34341801e0f4219fc00f09bd0cf6007960e8673003c4374337801e1c3219ac00f101d0cce0078862830b003c0c24325801e182a191c00f07750c6600795a6862b003c7c64311801e10c2185c00f09910c1e0078a5085ff003c62f42f3801e2bca176c00f25cd0b8e007953085b3003c62e42d7801e2972166c00f29c90b2600784a2858f003ca3042bf801e33a2047c00f011d0aee00790a6856f003c67542a9801e119a153c00f14a50a8e00783b4853f003c68b429d801e2fea14dc00f1a3d0a660078b50852f003c6304295801e346a144c00f169d09860078b5284b3003c5eb424f801e2fe2122c00f1665090e0078c008433003c6014203801e14520fac00f0a2107ae0078cd283c3003c66641b1801e2eca0aec00f16d5048e007851681c3003c66a4033817e003403c87e10f6604341108123048208fc01985fb0df229da019c00f2132043405f800d00f21f843dc822102460b5c1208689047e08f43d987c10fce231c9d980e70d4216dc2f8803301a25684070882319d2366428b849307ea490c333800681c3003c11080e11042089c84a9501039a145a091c00f017e003403c87e10f721ecc3e0810d04424ecc07381230ade19ec83d85a122921c9c57584ef098a0fac28b9500824702fc00680790fc21f9c086815d277a22c446393b30182039c31d87c103f2066c0c5817b0f721ecc1108123291e092c881868909de1a84ad180328317231c458802501e230ac9cb8c2482bb030403c80bf01ce001c0ae818b1076066a0c5c007018200343f087c101ce024c0cd415d801a039c026841501ea04ae2fa832a8127003c0418db528360e641d08ccc80f3003c0868229001a4ecc0738391020604ac0ae81c700f20f2418983c30c76024c0c586c9255e1a84363418b801e2c52049c00f0182001c0cd808303f21d340598295126e284c049936b08dd024e00781f90d9222c442293a711c633a203cc00f017e039c09590cd018206c41da82ad2be20a5c006810d020605740e3818b04420364122824300f21f4c2fe80f30ef618da03cc6c320aa194c04980790f662f7412c84ee838f231c44641b183164ecc086810302ba039c09590cd0182) (q (ReplayFast.packedGroup 6 0x1f8403380cd284214f479f813c80eb07e401980932146039c069816f079a1f6c0cd80a30dc60b7c03a936b001d028e67f94e90e9a030433d80a11a0d01d685180e705c20b7c00c922f2b5219ec2d0884921ce1c8c03a4093a3ae42dc04987e30fba0f341e495a925fe0b82049d0b723ae43b407387710126172c1b683cd2b51024e3b890b7001a0c5c0bc87e500ce0334a14813d090a004202dc19d2cc2096a019c0330eee089400680e700b61f2c46087d3001e05fcacf8179023214f44eb80cd06fe1874a7386c11651016e85190ed00661ddc09f800d23ae1b2c136865702f2019c06689f906fe04f449d848520ce1f1ca3884b9229649143bf831b0dea063417381f9033a2c8c6158d3723623092019c777044a00348db80c9231e01240b59073116e003c3f390b7248a1f1c9bb8011857a01fa007c1f9116223040478b79004a0572006c0e7276600340198011001e001c03c80d100b60f2407c816b050a1ea487681f9012617ec34986c911620762049c1f9214628cc329856f0d96030445882ff011e2dbc5bc8b7305ae04a44cd405b801e001c0068033002201e402d80e71dce1dec07c8e0302de194c62d4079865205c41964075864a1bd2007c00f018215bc09f801100660034073807901f20cb403a90b7277a1f4c82840798cf615bc3f582c480eb003c060813f002200cc00680e7214601d47fd89fd01f201e43e887db28ad01e6006803301ce04fc00890a300ea3fec4fe80f9044a003c060867b0ade1684896804f0e464cec13587d3026501d600780c10cf615bc09f801100660034073875f014e16848968723099e01e2007c13f0af601d4068800f03f101d60088033001a039c194827f0659003e2bd813f00ea073c00880b900660034073800f220e0f0c07c40758cde15ec09f801100f600cc00693b301ce01d4007809327da066c07c832d0e9a0e440818447216e4ef445887d30d2617e42b28457056e212c5098937133e0a4c2c986090681024e05180798786245a007c01100660034040800f01f101d62bd813f220e02e414480f90c1203da008c12d0182045c3dc90a300f2016c06893b301ce00443298bdd268207e45fe8de901261d1c03a40bf97fa07e403ac21900ea090a049c11700f200443298bdd00b64ecc3dc93411bd207e405f86570f5200cc00680e701161f9c45886c103b217d41f48f4680eb24343ff882d1166024a008c12d0182045c851807900b60344019800d2766039c00886610aee17dc03a957b0fa61f4436189390d2e048c1e483c3000e17d40cd9275041a233c25c8337066a055e0fc866f0e9a0a445fe41238182256ca7486d90032162c2c2855d1b8a361c1848d6080eb045c00885770cb2197c330812d01821ecc3d490a300f2016c0688033001a4ecc07c852b180e37a403a87cf03f2022c33791ef2466115410c82bf08ba263c1a1407580f2016c08b800d006603e460387b30a5637a400885f70cc204b406090a301a24ecc3f387470bea2a0c25c81f917fa19bc10c829104850046365800d006602fc07c811700f22f740ab80eb1466004402d93b30f724d046f482d50f66428c11287cf011601d409188230e5219c2091c45507c6543434c9501089e099203ac1230f4609e42fd80750d32540439d866482af003401980bf01f2045c3dc807900b6039c22385690d961f3c045827908aa49d205fc011022e01e45ee805b27661ee49a08de9025a428c068800d01ce1f4c1e483c3012e061405f88348023045c03c8bdd00b64ecc3dc93411bd20b5409690a301a200cc00680e7072e458c5a6835b0fa60f0c37a8007216e1e440088835066d04b608b90a300660034073856f0cf64e0497b9135024f015407c4117824e045c095d0990181045e03c81270256428c06885f517fa07e402d800d2766039c10c882d0486243408b87ff116612e404991e90e8e1d343f0819b07860f6463c412b80b6003446381c720aa217caa5412780f217d485180d1001a4ecc07386930d2e1acc2fc915d0cc2030410d82070972045c121411da5664e1c0d08030822f19bc5fe821905220d3c3a3874d0fc20f0c0cd40f78db20f0a049d1710a8a093a03cd0a30066003419680e700f2456c02a856f047501e6019800d06524e040608079118e1f6c3e98093104643f4131840127020304019800d0652040c19680e707920f0c003809703f215a40cd82750e9a0a044678c871b1611ec6f540938066003419480790fb6231c9c080c12766039c04983c90786001c04b81f90336062c3a68def01ee378204bc00703be0302049d381018200cc006809305e101e604b90ed00f1025e04b9381018200cc006832d0652039c43581170ce60bc4a3a858b079a2d2c07e4117812e4e040608033001a0ca41e483c3000e066c04180bf833621ac06081f916961d34af88deb10e237c204bd381018200cc006832903de01e441a809307920f0c0ef8006812700cc006832d0652133c339816d0b16161c4df87d1168d01e69c08033001a0cb406a8243276630ac06080e7033a0d7c60a8fff0c123a02019c00d01ce00cc35986af229202fc0e080c100f2024c04b8007022e047409383c30336506c041812b106a3052095c0e700661abc0e080c1012e001c03c8117001a452405f811d024e0f0c0cd941b1822040c35986970d2a4ecc9c2849705c6) (ReplayFast.packedGroup 6 0x1c7e385e51efe1eb483589fb11fa017c08740a38faa1f2c88583912b12029c145901902ce028c00340a787221f54885958900861f2c7948f2f1e563bcc0b3806b000e05ac7498345014e0e7418e878b1e01029e3e5910b1e5e3ca474985e5000e1f5479580ab1e02029c18e40ab9d26001c458906b13f623f4087808f03fa3c942218277278a0a6a053d10b1d2646dc2228375219e3c940fe8f0d052d028e88581710336010c0b5813f0516409480c8eaf1ed2179403580a3014e48f4054c0e71dcd029e1a283a9063a25249448f9681470d141ce8523063a40147cb8443068e1da413b89430e563c72036c5a52be20302032c29d1162230410c80652132122434b815d295a075c036406591820864458824f0b5a1aec3558615048a01940ea81e7036a057412c945500db0b8c63e4065905a22c496f80b321321a54047815d043e433c12c8aef036101868e48ba680bf023c0fc403ba146212201bc00301aa1e5480882f7061e3e9c823956f24ca05d2001c00305461e5401b81712216169406095f100be01842c3904705f200ec7d3406180061e54151803702e2169406095f12216413c17c803b1f55017e00182a3006e05c488586810077040c66e403780061e541518e5f1ce600dc71e803b1aca47c4ab78a59131a1c947418a5b1d0e16fc4398e871ce6017c2128e1080bf06343108c150c7e304201dc0031cbe00ec0f98ccb1c2202ac743403b883600ec74180030f2a39cc72b8425084e38440cb8e86807700dc71e81030f8900de72f80030f2a0b042c1956f0179000e18f8321062638f4741876701522bac73980031c0a00dc1d9803b1aca013412a8e790dc216fca008e2f0146091a01dc313063e38f40018e05018602a45758e730a7608741908e831cbe018401d805f1cae11dc165893d127e235412681811c224d3c7438873080e12d202fc31f000638140308037027e0c4c71e80c301520c8474187671cbe0f4c032806d00be38bc99782550692091c74386e51282104c47e905d021610ec0fe8e6a80cb02a4059405f80ae384400d8e5f08263a1c92d87f1217e10ec2ab944a806f0c4c18f8e3d0006381406183211d0602a45758e730e1614ec3b3821d1cbe001c01b8e2f00be0d240328247127a443486180a71aca03dc01d801b00ae2354708818f082610142a58e871cae020c92d842f04b9029e18f80371c5e017c0548e5f2bb23a1c20982c71c21000e18f8e79063e02a457580d106423a0c739870b062638f43b385bf0f0e27a44f590c72186437c6b2804d00ce029c05a82cb0af6000c2a440d182de02f673c85a51aca1aa406040a9863e02a471783c9006d02a620083c900bf02cc1248313063e38f41908e830ece088408b8d6500be029c06982470596381405e80671ec22d12053c31f0626034471e405f863e02cc1898e3d06423a0c72f8123015100de151831f1cbe08e471e83211d0600dc7358475025a24fc126805f1cae01b409484b5049221ac4398bc528963a1a036ce571cbe10040368e870826384421e93510dca4172036c401230a10f4a02405f9d0638f472f8e6b08ea0f4c053848f178a101c2028e870772384201bc2a3063e08e471e83211d061d9c72f8221000e0da402f8e5708ee01b401b8e87127a4d3ca0182cb1c2202f408084051c0a02cc0389459049216ba02fc36905463fd42008249025100de4ab821d0ece397c0368e87269e3844202818113ce0f8421786dd191e4a0c1388d651c0a017c01b80c311a9029e72f8477080204b449f824d014d04b6a03834d1d0a10d4702412985460c7c72f82391c7a0c8474191851d0e21cc38481291cd611d425a897b11c241b2094c2a306d20624226873f25063a148528e048247034c23b841b1cad045e151831f000e058c73c40f785460c7c72f82391c7a0c847418255265e1b9437f8e8710e602cc8368413080e27a482e8e57216a431c21e842f087638bc3a48e6a81a724fc1268e5f0802029e05384b481a3397c23884771cae10848c28e111d0e106c055c413016502a63b38e5f0662274c12384751c0a0dbc73540a38ece397c026894311c2028caec82551d0e1bfc64640a39cbe028c053c873084e3a1a051c401127e09344a188e10ece397c3c484b50e1211dc74384231cad027615c82a2812701fc11e9218811319ec060408792fe030203ac23d016501b6203870910e602243c240338066194c36581f9006601b40068075015602a406085792886066c37087370e9a021c3f08171079233fca744087806601b40068075015615e4054809d118e089407384bd0fb21f1479981791a6a033409e8485010d01d601986530d8a1a5c34a90a31182231c0368661027e01ec006800f0c6a53ec07f816f00ea03042bc94430e6e1f843bf80a680eb05bc036865f0cc208942cb80a10ae214f432387e10ee2172c53e848b054100ce11280e7006601d48db8ee702d605c43f180a3012a024c51440a380ea00cc8db81710fc21f8c0b580490192089400788b723920b9454692fe812747240074075806604fc03d80e721da428c04980750efe1f643ea93df02f203fc05180a70181021e04382a8814f23040538bfd033a3092053c8c1116207e400680e7014e009441680d10b1e0a3a068c29f27c23072053cc170b1e307a051c67b0b4101d6019800d00ea0f240bc80f902fe)))) (q (q (ReplayFast.packedGroup 6 0x357c000830d1b0a004c0ca8dc51b3a00f4157871b04a6177402b8c111af218844778dce807b01b4009c043007a000403e82a3012e029c04b804300fa0a8c01e8091008a025c021807d054609ec003803d01561dec0738013001a017c05188b1005e020433d85a70e7a1f72040c00d0ef634c40008081219a005c00c822f227a172416e91631c021abc35281f107f102ae1b295bc808b01f402240a3800e399c3ed87d3002a397c72e858b014603048ae9554814f357c18682ab1b09028e0a681591c01025e073947500fb010c073803d00fa0f343ca832d01ce05d485180cd1ab6066c1ad82690fb6475a03ec3cd00aa007c8eb90a30ab901160aa8006807b010c08187d901ce1f5c01e896b27324d5c00b867b078255f2021c0970086011402a85d5014651d2022c045012e039c03e8053014715cc07d407d812e010c03687d501ce42dc38a8e0d014e0304055877109ca24e403e8759014501f638a80e70ee2139422280c9236e1f543468b2f00fa1c4490c822704ce13ec69c40ab8332018c784809b0b0e0ba479340a7808601b43ea91d68087010c022c045000d010e07380970086029c3f187e10ebe007a053c0a709d20ca2053c043012e029c3d38794814f01b48778c3c8087000404b80c10086014c866819905de08ac04d8da28087030404b825704de010c2c594671491010e12b80010086066204dcf930b0e3e5204bc17d000e025c0b090ad000d025e6d68d5f073e035c073824e80e705848564015802a01b401d808a807b0054036891b01ce565200ac1dd033601b41e180e7002a030486680810032015403980010db2256ca74858b00790206866917721f2133a00ac06d0786039c0038081002a574a048c2ab0659020603683c301ce001c081808128ea452404880970db2183c0a681471abd025e9ab80190b950246058923481030f0c9048677013602042bd8103143625ac3e9800101e60242040c081078502466e38f67203a4064682870113c223fc85a8f95192244f4756407381ce25ac9cc403d807a361202fc7d70fb607740038a1b01ce066c1e182af0ebe133c060916301021b640ac85871cb500e607c934d064d008e0b98c4d000d007e01c801f01ce030a00fc0390046017c1b9819b01a6007c0b58091001e01a60df8060803f00e40cd805f0046025c00f806921c601cc077914900d901a601c819b00be025c00f806900e71e5403640698072066c069805f012e007c0348cdd06e6008c07780e510ea3194036401f80d2017c01c819b012e33740698373004622c461e8e410ae605ec07780a7003e00c44ae807303f2023c5b880ab0cfe4bdc0d292ee81572dbc0608c6525862dcc33c863c814f19f49c34097865203dcac440698072017c1b980230f6a003a01cc0230072012403480e71135020e3a681f880d300e400380e724b201a404180a71f81020e0b381511d3d01a608d800d01ce040c179833d1d5900e60cd8007004600e400c805500a201a40df800d00d607e409a80c1012e1d343a7899880d32a64060808303f21d346e487db016900e60cd8023000e039c006947518a203d4062899908fa040c3ed831f023601a41798d6c8047017c0738023000e066c0a580b928ea15a401c80ab003200a4062899900c2040c3ed831f039609c448d40ab83f2231c00380f520b2015443b806b0182062c3a680be80d7169405587db017901a60b18f29051a4062022c0ab0179010e13783010b0e3c9a011c0e70046066c06180d301a2039402f83731162010c00787e1082e275c4518045288e018410291c903f2025434b90a300760304034818b0e9a3b7c8a18bfd202218848134045808a4ffc0bd404381ce008c0cd80c301a6034402f83730e8e5384021817b00d6046479f8a2880d722c446388c1214607e40478b7316de2de45bb86ad0b21010e073819b0186034c06880e500be0dcc0218417001d010e07380232422030c3e794470f5a066c069805f06e6042c05b928b001e0304a2394e10336260410281a90972109c44781f92146062c0f5815701c1008e011819b01ce030c06980d101ca017c1b995890086003ca23806b0203105c030402381ce030c02f83290336034c06880e506e603dc01181cd0021008e0cd80e70186017c1b980d301a20ca407b8101288e1f3c08580b70046231c85180330bce2d2c1c786f5087601fa085c747116202542cf806103f2023c46388c121461b145b98b7716f21a9c2c8410181ca01acb2592870e7209d451485970eb6167c0e682d30c3a29e433240f7a9222b8c0bd40d380be05fc029958929220ca4571942481a3017c07380c301a2382c1b980fb14320324194938d187a003c03086570cc2198c2b985a1144103463ca805510d20ca2061c19b00be05c41e4816d02061f4c3ed8e0d1c16384c03686fb00aa246c07d8ce504e2110c06489d70ac6191406e81fd16e102e685880b921d615a2021c04302ca3da205ecfc102c636b205ac1990157059c0b08dc681471ce4a48819a80bf442c3ea87d900be028c0b595890335028e02f80c50fb21f5488580070146059c0b18d431f8636b4024944700ce434433f819b02ca088c0ed935b269617bc8a3957281471f640518fc0814f053c756405f91621f2c3ea87d900be028e051819a80bf3f0474f8fc302a2001c0bd805f01520c7202fce9f02a2) (q (ReplayFast.packedGroup 6 0x84c5bb944f08c60b24059845d17c62fcc06081a918560d7c677896d14620794345897708fa03fc098833b183900f6121803d16ee4ee40d98c2a807b04fc12180370cfa248c60a824314da012c8b781a323ae428c6b78be3016607e44588c23031a470a01bc19d185500d606c801280130b4c004403382c20524753402f8cfe0302016c5670d0d00ae158807e804322fc42187de801f42dc007832706520084073947500560ccc0a0814a80571e64a3a848a8043270429a400f81220c9c19494ff1436174400681f9001e039c364808f08722dbc1168b70802f3f9c2949020801f0024193832903f2005c38a800f26e654449c18047004200ac2778cbf083900ae53688b90371008619487c900120c9c3af8a890336088ca2082cd02d65242007c32701aa2c8c00690b701ce286c5fe809103f22c8c007401783f203543f287bf0f822c8c85b80e714362ff48eb80c1001f0864459882d183a09840e88294801754e45b7400986521bac37b86f314fa002437986f70dd60c9c194800f018a002c0178ab10f1a03ec18a805527061f540af400f801220cc1c6850307161bcc37b86eb06522ac43c680168013003c00488330de61bdc3758327065215ac5588e0b0042066c13b838b1de2002c01a806301163cc437482830faa3c6c29690b704890086194856b0dd64e3437b86f315621db4419832700421f54015815302bd00ae2e880550d5e38d2010c833065215ac3c6800f096e42dc3f28b23057a1ba4122400f8dee003c19383290eda060c30e86f30dd624947098a7c802f00240638328801f0ca43c6800f002e1bdc19486f30dd629f4419832700a21bdc007811507160024194876d0de61bac9c68e0b1bc6031c13b904d0d5e0fec23188d0802f0c9c028832901de17540168ded22da06aa007c32706521bcc37b86eb03ee15aa004c833064e0ca40048fb5001749646c8856c801320cc7d286f30dd61bdc1948a7d065200bc3c6831480070ca407c80030152095a001c32901f20324001805503a5000e00784cf001e01ec009800300120c5419480f90192039c005826f085a161c06090ef0f420c92007c32901f2032400b800f001621da007c0170042205440e807b0026000c004831510aa0dcc35a88770c5a003c060805d142a03a45814021865203e40648e9910ed005e03d8013000600842d2807b0026002418a832901f2032438b87570ebe07e499c82e1001a461c0739475027e433c00b815d147601fc5fe84410d2e090c032897e80430304007c58704dd002619480f9019211e435981c680074bec18292fb05fa3cf2000c0010006003a000d0b70042000c08183c9027e000400490ed1436039c00b830b069d005e0ce84ab1855002600090b70006286c0738103079204fc009803323ae43b4364805b03f209f400491f508760712004c013222602341018f9120020b0c1884001879a066c001810307924ddc41c8cbb00120c5400981710d9200dc34a936906a61f4404080008013040c18387cd0011000e1e483cd002e1f6401e800306aa004c44b90ed0d920c5419281c4800700f400b87d90fae000c1e6819b079200ac01bd1d7006d00f600b8103079214748db803302e9005e00183cd0336040c1e48017007a1f6c02b8045079a0f24081801702da363c01f8a8700fd015e6ad8ec5150e072c6cf4045806609a201ec01700060f340cd83c9008a05b40b7825f1ab600f413440458792040c00b8ad1008a00fc5438020809b19b403740459b3e08240e581f4807f4dac06d401780060f340cd83c9065a01e40b6801305e219cc00b89690a5a00fc06080850b1603f43e8889901ba42dc14c403fa3ae005e00183c9065a05b4322807905e20f340cd81030fa61f6c44c84ed01ba03f405d8bb9051a0d441ac8f030886039c705827080070f340cd83c9002e035488e84f1000600de04180c0802f0f241e687950206005c31c8e331dfa24b4022401787920f343ca82210336040c00b816f002600fc213841b03f20134551825f090a01fc40580c125fe1d3401b8003061e413c2c38dea809b0f240b78013008a1f6c0888889038a0c5201fc3c9002e04641e682210f9a1f6401f801b2336005c0b783c9002600842428043a1da0c52010c3cd00fd005e7c1822107920f3421381751d92013462086e3002e01840348043291d005e1e483cd0f2a088408180170042072417088b7040a223c18a80130002025404080970c6e161406040458b4a043406040438cc2195c3ca8c410b4100fe1ae825280333f5c2c48fe08027010c00c8013007e4474036403f802601b4021809d005e006402181030fb60f348c7803d8dc61bac208402f80ae00bc00082f50086004c178803d1f3e1f6c036403d9162026c048402f80263c9c01e80431b0a1f6c79485870121006600c8057065a00040218103008a004c2ee806d0fb6003402f8a1b005e42dc03e40198026010c00c87d700d90066009806d007e010c15787db0546004c2ee871b04a6006400080451b3a00340ee90b7097e01f603e8091a3ae030203ec085166e2cec3c192c3183900fe02180450026000404b803f055e0a8c09f80010e1652d431b403f800201f401f8045008602041438090812f396c17d8f92812302440cd40819f2e0bec72f407d8086004c036810318850116022805780861f5c01e40458086) (ReplayFast.packedGroup 6 0x39c10c81f90cd60964417824f25be46ac6aa82450972021c19f405f801a039c00080b501fe001c03d824f00260a748518bfd0b1e01e4057807e808b039c86e4013802600bc0228219017e06c487690a3006e2ff406681f9105a4644a118a2e808b45bc009c15d008a004c07280e704320574022801303f2093c876800d214600dc14e8bfd0632032c073812b0d2e1a54044866b0c2a43b401b90a3121a000402f90430aca019408580af038602ec0038051011d019641692df016601940f4808280bf07ec0db805f0215032e2d6856703fd011687680450199004e0ae81f900260116073824f001a428c9c788c1053a2ff40d890b70d96042412286250111004e07380fd02ba1afc127821910ae427c51690ed214600dc2de8bfc800b00140228012813743b4031803680ef01dc0014047a6e6011a025c0e721da012c065809b019d042eb0e8244811b022404640bd8efa02f2071c47101c5038607080bc804711c4011402188e2008201cc4710071003e00780bc808f11c402340fd88e20d2a07dc471108503de22080bc81eb3a3c05e404388e2010a079d44f017903be9c180bc81cb4ddc05e40999f4a02f204bc2170179021e1d180bc810b13fc05e4083892602f2033c47107ed01961f180bc80af06bc733403d807a3a9c0a18e54807b056c0a78e088033019c0538eeb0061004e02b851d00260064175803c809f246412c40418112021200ecff31fd50026081803b00ca002400e804f01e627c200ec0090fc2151c07580408013039c00480eb0076007403987d5024e561200eca1b013201ca004c03b00ca09ec00480eb0a9e039c876801d1436439c07980cd106d0076032827b01d657fc041803b0faa03e402a80f70d890026032827b01d60024378801d0c860dccaff80f70faa021a004c0eb00760024072809701de03d446088a481ef174c35790e681eb1a5445086c281df03ac04b803b0012529c20640e580aa013c0778ba080cb03ac0cd80652146039ca54406581ca03ac01d87e10116013c2a393df2b0a01944af40ef807603e4193831d06f603ba079c055009e0c9c1bb80ee81cb00ec0cd80f301ca0c7495240f380760c9c1bb82a501df1ccc02b40e5a1460392075c71f0e321f82074c7930179039619485d1064d038e176815c818703e41948055018503360fc803711662c8c10c40b9819a019c05c40e1842e13e2019c0330401037e0e280bc81bb2304006803f01e200943028c1e807f093c302829c807b08cc01f803c81b7093c30280d9801a0a7204bc0890cea025a069c6b3118e021a04ac0c1012a028c00340d1963a02f2014c029003a49bc3214061859e02f2017c4850179008e0df8125005e01849c381e3034249bc8a6802280c306fc092806900d649bc59c806100623cfc01c40c7ab0a028c06340c9953a02f2063c00700f2027cac240c3819249ba060c04f012902fe0568d96817b02fc05e8bf5033a075205ed37b0186030405e8bef03f2293c073800d118245bc4488beb17da1b2c5ea80370d060222061c0bd16d208440ea40c1817a073c5f781f9178a06b4402819321da0b244118ee2817f02f410a81d4817b2cc485b88c117ea00940ea40bb805e02bc0f1408f811e471404240b9827e04da05bc13f0271001e0be8006816b05e400340b182f6001a040c081000d01e603c800680db01b400340af84a2001a04fc09f000d02b608f8006815705ac00340a98232001a053c113000d02960728006814703ac00340018002001a050c6bf03cd01de3ea8076813b07b4191409b89660c6a01ad0ed006902662bd855a812f15ec2b040958af61572047c5a7018102362d080c0810b168c06040838b320302040c0a1018101f63af80c080f302b406040738eae0302037c75b018101b604a80c080d702640604069814a0302032c6770181018e255801280bf19f449881f918fa00da02ec85100b743b401b40598c0a17b202bc177000d012e400889306060bac71d4045800a46dc0af403f9b4e16142c58da4807b3eac7d385871b5100662d280c1007a00fc00c8db2807f16142c58db0807b169401f80c0800b16940608013000a00f402285871b6a0bf46c54045825e3f62002c5a50182004c00280450b16037c00c404581c6004a002c5850b12001201fcfe11b6a161c7ec403d9e820bf47f04037848600f459f8215006e090c01e8b3f0422012c5bb403d848600f4003821316ee00fc0258c2a807f090c02280b300b22fcc01e8007007e2efc1cd8056808b011402cc059001a307202cc243007a001c1098b77090a2f8c58e8c2b10620d7c01f8bbf113a15045188c1512ee43ac2da80c0808b115c121803d000e084c5bb804500974a9c0254045807e090c01e800704262ddc61581f5004a2d0a01fc243007a001c1098b77289e2fcc01f819b008a03040d48c2b06be016422b8be319de28bc4e88cb903f10166121803d000e084c5bb8045035230aca278bf3007e066c1d080b300af0f6c0fc4045848600f4003821316ee513c0df8a6d008a2f8c2f7850708ae2a64052805916860b240354045848600fc01e800704262ddc0df8a6d008a015c1058c2a80af0dc41214045885e0aa201fc243007a001c1098b77289e2fcc0df81250cfa11742318be301660b241ea803f015e0aec0c380131b7a0ebc03990eb20b100fe121803d000e))) (q (ReplayFast.packedGroup 6 0xa9c12780030b5a004c0ae80d3020a00dc0fc89ad0d5a1ea4004801500c2005c4c4856500820234034806b00de01cc04b80e101ee0f4c027401781ce0004081800f00060014003824f0b5a004c0ae8105002207e406980370d5a00540308219135a1ea44bb8a31132e026412c4015843220b40ae80e30142192c32086490275004e008800b002628b427180e70206001c15380030002034c9de80f3006e07e401186a712ea02ca009c00b000a001c10c8003277a03cc34b8cef0da20962008c0e70002040c0078007049e003414e8013002244c409080ec8027039c003800d053a093c001800114363f9c0908bfc8023039c0818001001200ec3e580c2801f039c265804a8017039c003824f0002003414e85ad000a086402e82450006428c1078bfd03f2057441691210362002c04480d30d8a00dc34a86970da209640da84af0f0603d2005c62502860742003c5b303f2039c0058005000208545a0867d126200dc1098b79037e305c0068c1f0c0a001c1cd833121461b14a7d8fc1184a127c25487ff01663f94214841f256602e406f400b81ce00140008215168219f4498803704262de40df8007001a307c0838c170c0a0e6c1988003152606f41e1819b0016127c254802f016614645f291a91a6e069c61287ff275a3dec85b8f751eee284c2e287db084e240463a8168801727240df867d001a0cc400090b71a921f4c00f82312ba602e4ae84007800e00040028bc1004a085485b8b2a800f00140008215000e231c3598a1b19160cbc5a040078002085401b8007001e005428f800b01e6005a005c001042600145bc8025001607e2007c0e7020600dc009800700c200041098215000a0e84291819b03f2005c079845d16f22dbc007801100e9001e08180370002084c10a8005093e00540ad814f02c20e84291819b03f2005c00c800716f2009463e8a1b16e500666af8e011cb20ac401c4017800a550c1398b40800f039c0008007037e1174231812500ce02cc937861700a60144454401581ce040c00180011f9603747e0401381ce000c00084cb073e12ac7238fcb01ae03c2007c86b020600940074011ac764bca003c0e7004e006c9374005846a039c00280030002003446090ed078e02dc0fc8037000e002e0008215216e042a003c0db1d6d0016460874101ce03bc0238001020600a43df8007000a29f436483df0fc9001e07380030002010c2658056800b039c3df82db000a14240008103005222fc194871b116a322c049400581ce040c001800105a20dec01e8033063a05fc937400391620244073800d00220a7412785ad000200fc45880050672000a002c0e7000e07e43378011049e003414e88b1000203bc9c78259105e0014122913b02ba04140dd84d100590016003801111620004107800502ba03fcaa94007a1da0332002c0e7001a004414e824f0b5a000401f88b1000744540018a1b17f9000e4d485450cd2200c02d4001802a23040738001002e001c00180150026428c85b800503f20304862800b202d005e0098011a1da07e445c80368003004c29680e700060054009800121da00dc24f84ab010a14a485190b7000a0254008801c800f004c0038017093e016a00bc02b0062005400c89b1000e000c009800103f2004403f8021013e01e48768045006e22e481490170b0a005a015c031002a00644d8802b000500c600c90b6800f000c00a8001017a032401780e901a202ac3e5802b01f1000e00a8003000b230404840038062004c04d80150002001400180071f7e14bc4609016800f039c38c800701465612001c0e7000a00c4009852d006a1c640019584806b004c2968529002a00040244005806200540098001006a14a42968005009323047ef400581ce004c04d8015000200ec058800301165614002843501d500d600080351f8636b42c58fc0806b004c000852f003240a46e8858b002d001607380010076031c00280b1000e122c1c287a30f7a03ec0628071005e04f2018c0130002006401885290a5a36ec2c380168063150c0098001006214bc0cc4031828a00664608014800b039c07580c68007000400380a300a6015401a800300ee001200ac0e7009203fc009800121da0034851819d03f2305c01b8b23183e309453987ff0d5a31dc5bc80a7015a02a400a800700f6163c0578081168200640188237016602740c6804d0c9a1a1200ac0e70092004c0ce81f921da00dc63b8b79015a029c53990a3184a003460f8c1701aa49640cf80630256022405186910d2e1b2c20b820700be007c13d807d002a110c7e9405f81ce0124009819d03f243b401b8c7716f2029c539925900c6028c20b90a3184a003460f8c1701aa067c0958697040e02a401880ad1646127c254802f01662f949e8809c8093039c009800100ca29cc60b90ed001a428c05a81f9006e307c61280d518ee067c5bc808900be012436584ab003d01960ce80128093000405a80b100920294036810080bf000403c80b08027039c02f80d50026096412790ed001a428c0fc8037053a2ff418c819f0256022434a86cb1162230410c805d00ca09140da852118fa12bc0ae84dd0f0603d40d8406581ce004c876803721462ff4486800d053a017c06a81f9049e067c04486cb1162230403280b304320a9c00080af01620314041833f18f9020e054811c80cb) (q (ReplayFast.packedGroup 1 0x24006829d01ce001c0d8824f000a0864000805912ee28c4001805d24ba12e426b80870615002600380d901ce00440008103001e002c00280070432) (ReplayFast.packedGroup 0 0xc073800701b60002001c0070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38887 : (runProg 6 (evenMask 217) (s38887,get4 s38887 0) p38887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 57] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 57] [40] 0 0 (by decide))
  have Z6161 := (m.poolC false [6, 57] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 57] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6647 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6665 := (m.poolC false [39, 57] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h78 h92 h94 h104 h112 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s38887 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2959,(R Z7769 u94 94),(R u1 Z3 1)⟩,⟨Z750,Z3842,Z750,Z750⟩,⟨Z1307,(R (R Z5155 u14 14) u78 78),Z1307,Z1307⟩,⟨(R Z2048 u111 111),(R Z6892 u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩⟩,⟨⟨Z159,Z3189,Z159,Z159⟩,⟨Z993,Z4400,Z993,Z993⟩,⟨Z1503,Z5333,Z1503,Z1503⟩,⟨(R u45 Z2297 45),(R Z7026 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z303,Z3395,Z303,Z303⟩,⟨Z1108,Z4836,Z1108,Z1108⟩,⟨Z1612,Z5709,Z1612,Z1612⟩,⟨(R u49 Z2523 49),(R Z7414 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3609,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1191,(R (R Z5076 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1843,Z6780,Z1843,Z1843⟩,⟨Z2742,Z7570,Z2742,Z2742⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z2994 u124 124),(R (R Z7786 u94 94) u104 104),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3875,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1341,(R (R (R Z5180 u14 14) u78 78) u124 124),Z1341,Z1341⟩,⟨Z2175,(R Z6940 u104 104),Z2175,Z2175⟩⟩,⟨⟨Z180,Z3241,Z180,Z180⟩,⟨Z1021,Z4692,Z1021,Z1021⟩,⟨Z1524,Z5383,Z1524,Z1524⟩,⟨(R u109 Z2326 109),Z7110,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z335,Z3489,Z335,Z335⟩,⟨Z1134,(R Z4902 u124 124),Z1134,Z1134⟩,⟨Z1629,Z5773,Z1629,Z1629⟩,⟨(R u113 Z2555 113),Z7442,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z499,Z3671,Z499,Z499⟩,⟨Z1218,(R (R Z5094 u14 14) u78 78),Z1218,Z1218⟩,⟨(R Z1884 u104 104),Z6806,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u120 Z2776 120),Z7608,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3063,Z7815,(R u1 Z42 1)⟩,⟨Z922,Z4116,Z922,Z922⟩,⟨(R u92 Z1390 92),Z5223,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2210 43),Z6968,(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨(R u1 Z200 1),(R u120 (R u112 Z3298 112) 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1042,(R (R Z4761 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1576,Z5508,Z1576,Z1576⟩,⟨(R u112 Z2473 112),Z7194,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z354,Z3524,Z354,Z354⟩,⟨Z1156,(R (R Z4920 u14 14) u78 78),Z1156,Z1156⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6334,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2616 113),(R Z7474 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3715,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1238,(R (R Z5114 u14 14) u78 78),Z1238,Z1238⟩,⟨Z1956,Z6834,Z1956,Z1956⟩,⟨(R u120 Z2823 120),(R (R Z7654 u94 94) u104 104),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u109 Z3143 109),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z959,(R (R Z4168 u14 14) u78 78),Z959,Z959⟩,⟨(R u92 Z1451 92),Z5270,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u107 Z2239 107),(R Z7005 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R Z272 u14 14),Z3328,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1091,Z4792,Z1091,Z1091⟩,⟨Z1592,(R Z5585 u124 124),Z1592,Z1592⟩,⟨(R u113 Z2506 113),(R Z7261 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3572,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1175,(R (R Z5058 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1781,Z6724,Z1781,Z1781⟩,⟨(R Z2678 u124 124),Z7511,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u92 Z611 92),Z3793,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1279,(R (R (R Z5135 u14 14) u78 78) u124 124),Z1279,Z1279⟩,⟨(R Z1995 u104 104),(R Z6869 u104 104),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u120 (R Z2889 u104 104) 120),(R Z7673 u104 104),(R u120 (R Z2889 u104 104) 120),(R u120 (R Z2889 u104 104) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2965,(R Z7773 u94 94),(R u1 Z8 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z3854,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1315,(R (R Z5159 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2062,Z6900,Z2062,Z2062⟩⟩,⟨⟨Z164,(R Z3206 u94 94),Z164,Z164⟩,⟨Z1001,Z4508,Z1001,Z1001⟩,⟨Z1507,Z5342,Z1507,Z1507⟩,⟨(R u45 Z2308 45),Z7030,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z320,Z3418,Z320,Z320⟩,⟨Z1112,Z4861,Z1112,Z1112⟩,⟨Z1616,Z5724,Z1616,Z1616⟩,⟨(R u49 Z2527 49),Z7419,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3617,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1196,(R (R Z5080 u14 14) u78 78),Z1196,Z1196⟩,⟨Z1853,(R Z6787 u104 104),Z1853,Z1853⟩,⟨Z2759,Z7574,Z2759,Z2759⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2998 u124 124),(R Z7790 u94 94),(R u65 Z29 65)⟩,⟨Z883,Z3880,Z883,Z883⟩,⟨(R u92 Z1349 92),(R (R (R Z5191 u14 14) u78 78) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2179,Z6944,Z2179,Z2179⟩⟩,⟨⟨Z184,(R Z3260 u111 111),Z184,Z184⟩,⟨Z1025,Z4745,Z1025,Z1025⟩,⟨Z1532,(R Z5415 u124 124),Z1532,Z1532⟩,⟨(R u45 Z2334 45),(R Z7137 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z342,Z3496,Z342,Z342⟩,⟨(R Z1143 u94 94),(R (R Z4906 u14 14) u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u16 Z1639 16),Z5805,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2574,(R (R Z7455 u94 94) u104 104),Z2574,Z2574⟩⟩,⟨⟨(R Z506 u78 78),Z3680,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1225 u56 56),(R (R Z5100 u14 14) u78 78),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R Z1889 u104 104),Z6813,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2787,Z7617,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3076 u28 28),Z7824,(R u65 Z62 65)⟩,⟨Z926,(R (R Z4138 u14 14) u78 78),Z926,Z926⟩,⟨(R u92 Z1394 92),Z5233,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2216 43),Z6974,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R u65 Z226 65),(R u120 Z3305 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1065,(R (R Z4767 u14 14) u78 78),Z1065,Z1065⟩,⟨Z1580,Z5532,Z1580,Z1580⟩,⟨(R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112),(R Z7218 u94 94),(R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112)⟩⟩,⟨⟨(R u16 Z358 16),Z3545,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1160,(R Z4963 u124 124),Z1160,Z1160⟩,⟨Z1754,(R (R Z6578 u94 94) u104 104),Z1754,Z1754⟩,⟨Z2637,Z7483,Z2637,Z2637⟩⟩,⟨⟨(R u107 Z556 107),Z3722,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u120 Z1243 120),(R (R Z5118 u14 14) u78 78),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1965,(R Z6851 u94 94),Z1965,Z1965⟩,⟨(R u120 Z2867 120),(R Z7658 u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u109 Z3151 109),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z969,(R (R (R Z4180 u14 14) u78 78) u124 124),Z969,Z969⟩,⟨(R (R u92 Z1462 92) u124 124),Z5276,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u43 Z2244 43),(R Z7010 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z283,Z3353,Z283,Z283⟩,⟨Z1096,Z4800,Z1096,Z1096⟩,⟨Z1600,(R Z5614 u124 124),Z1600,Z1600⟩,⟨(R u113 Z2510 113),(R Z7281 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z376,Z3578,Z376,Z376⟩,⟨Z1179,(R (R Z5062 u14 14) u78 78),Z1179,Z1179⟩,⟨(R u43 Z1792 43),Z6734,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2694 49),(R Z7534 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u45 Z637 45),Z3810,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1286,(R (R Z5139 u14 14) u78 78),Z1286,Z1286⟩,⟨Z2017,(R Z6873 u104 104),Z2017,Z2017⟩,⟨Z2893,Z7678,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2978,(R Z7777 u94 94),(R u1 Z14 1)⟩,⟨(R u16 Z783 16),Z3861,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1325,(R (R Z5166 u14 14) u78 78),Z1325,Z1325⟩,⟨(R (R Z2074 u48 48) u56 56),Z6912,(R (R Z2074 u48 48) u56 56),(R (R Z2074 u48 48) u56 56)⟩⟩,⟨⟨Z172,(R Z3210 u94 94),Z172,Z172⟩,⟨(R Z1013 u28 28),(R Z4580 u124 124),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R Z1514 u94 94),Z5363,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2314 109),Z7069,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z325,Z3439,Z325,Z325⟩,⟨Z1121,Z4868,Z1121,Z1121⟩,⟨Z1620,(R Z5758 u124 124),Z1620,Z1620⟩,⟨(R u49 Z2531 49),Z7427,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z474,Z3633,Z474,Z474⟩,⟨Z1201,(R (R Z5086 u14 14) u78 78),Z1201,Z1201⟩,⟨Z1861,Z6792,Z1861,Z1861⟩,⟨(R u120 Z2764 120),(R Z7597 u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u43 Z3018 43),(R Z7795 u94 94),(R u65 Z34 65)⟩,⟨Z899,Z3884,Z899,Z899⟩,⟨Z1371,Z5196,Z1371,Z1371⟩,⟨Z2199,Z6958,Z2199,Z2199⟩⟩,⟨⟨Z188,Z3264,Z188,Z188⟩,⟨(R u92 Z1029 92),(R (R Z4753 u14 14) u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1541,Z5429,Z1541,Z1541⟩,⟨(R u112 (R u109 Z2357 109) 112),(R Z7141 u94 94),(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩⟩,⟨⟨Z346,Z3503,Z346,Z346⟩,⟨Z1148,(R (R Z4910 u14 14) u78 78),Z1148,Z1148⟩,⟨(R Z1647 u28 28),(R Z6066 u94 94),(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨(R u49 Z2588 49),(R Z7459 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3688,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1229,(R (R Z5104 u14 14) u78 78),Z1229,Z1229⟩,⟨(R u109 Z1924 109),Z6822,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2815 120),Z7627,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u45 Z3108 45),(R Z7839 u104 104),(R u65 Z66 65)⟩,⟨Z931,(R (R Z4148 u14 14) u78 78),Z931,Z931⟩,⟨Z1412,Z5245,Z1412,Z1412⟩,⟨(R u107 Z2226 107),Z6978,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3319,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1071,Z4774,Z1071,Z1071⟩,⟨Z1584,(R Z5548 u124 124),Z1584,Z1584⟩,⟨(R u49 Z2492 49),Z7237,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3550,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1164,Z5014,Z1164,Z1164⟩,⟨Z1769,Z6647,Z1769,Z1769⟩,⟨(R Z2650 u56 56),Z7489,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z567,Z3756,Z567,Z567⟩,⟨Z1248,(R (R Z5125 u14 14) u78 78),Z1248,Z1248⟩,⟨Z1986,(R Z6855 u94 94),Z1986,Z1986⟩,⟨(R u120 Z2873 120),Z7662,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3173,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z983,(R (R Z4184 u14 14) u78 78),Z983,Z983⟩,⟨Z1466,Z5297,Z1466,Z1466⟩,⟨(R u43 Z2251 43),(R Z7016 u104 104),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z292,Z3373,Z292,Z292⟩,⟨Z1100,Z4815,Z1100,Z1100⟩,⟨Z1604,Z5653,Z1604,Z1604⟩,⟨(R u113 Z2514 113),Z7399,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z391,Z3596,Z391,Z391⟩,⟨Z1183,(R (R Z5066 u14 14) u78 78),Z1183,Z1183⟩,⟨(R u107 Z1818 107),Z6743,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2714 113),Z7547,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 Z660 109),Z3818,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1293,(R (R (R Z5145 u14 14) u78 78) u124 124),Z1293,Z1293⟩,⟨Z2034,Z6877,Z2034,Z2034⟩,⟨(R u113 Z2928 113),Z7686,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2990,(R (R Z7782 u94 94) u104 104),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3866,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1333 u28 28),(R (R Z5172 u14 14) u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6934,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z176,Z3234,Z176,Z176⟩,⟨(R u92 Z1017 92),Z4616,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1518,Z5375,Z1518,Z1518⟩,⟨(R u109 Z2322 109),Z7090,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z331,Z3465,Z331,Z331⟩,⟨Z1127,(R Z4886 u124 124),Z1127,Z1127⟩,⟨Z1624,(R Z5765 u124 124),Z1624,Z1624⟩,⟨(R u113 Z2551 113),Z7432,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z484 u14 14),Z3652,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1207,(R (R Z5090 u14 14) u78 78),Z1207,Z1207⟩,⟨Z1877,Z6801,Z1877,Z1877⟩,⟨(R u120 Z2772 120),(R Z7601 u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u107 Z3044 107),Z7801,(R u1 Z38 1)⟩,⟨Z907,(R (R Z3979 u14 14) u78 78),Z907,Z907⟩,⟨(R Z1385 u28 28),(R Z5219 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2203,Z6964,Z2203,Z2203⟩⟩,⟨⟨Z192,Z3277,Z192,Z192⟩,⟨(R u92 Z1033 92),(R (R Z4757 u14 14) u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1572,Z5465,Z1572,Z1572⟩,⟨(R u109 Z2363 109),Z7189,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z350,Z3517,Z350,Z350⟩,⟨Z1152,(R (R Z4914 u14 14) u78 78),Z1152,Z1152⟩,⟨(R (R Z1675 u80 80) u94 94),Z6166,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2605 113),(R Z7468 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3708,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u120 Z1234 120),(R (R Z5108 u14 14) u78 78),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1939,Z6827,Z1939,Z1939⟩,⟨(R u120 Z2819 120),Z7632,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 Z3134 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,(R (R Z4156 u14 14) u78 78),Z936,Z936⟩,⟨(R u92 Z1444 92),Z5258,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 Z2232 107),(R Z7001 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R Z268 u14 14),Z3323,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1083,Z4785,Z1083,Z1083⟩,⟨Z1588,Z5559,Z1588,Z1588⟩,⟨(R u49 Z2499 49),Z7247,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z366,Z3559,Z366,Z366⟩,⟨Z1168,(R Z5054 u124 124),Z1168,Z1168⟩,⟨Z1774,Z6716,Z1774,Z1774⟩,⟨(R u120 Z2661 120),(R Z7506 u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u92 Z594 92),Z3769,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1261,(R (R Z5129 u14 14) u78 78),Z1261,Z1261⟩,⟨(R Z1990 u104 104),Z6862,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u120 Z2881 120),Z7668,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩⟩,⟨⟨⟨Z139,Z3181,Z139,Z139⟩,⟨Z988,Z4307,Z988,Z988⟩,⟨Z1474,Z5319,Z1474,Z1474⟩,⟨(R u107 Z2272 107),(R Z7022 u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R Z297 u78 78),Z3382,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1104,Z4824,Z1104,Z1104⟩,⟨Z1608,Z5679,Z1608,Z1608⟩,⟨(R u113 Z2518 113),Z7407,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3602,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1187,(R (R Z5072 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1833,(R Z6755 u94 94),Z1833,Z1833⟩,⟨(R u113 Z2725 113),(R Z7556 u104 104),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z727 16),Z3823,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1302,(R (R Z5149 u14 14) u78 78),Z1302,Z1302⟩,⟨(R (R Z2043 u104 104) u111 111),Z6886,(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,⟨Z2946,(R Z7703 u94 94),Z2946,Z2946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2960,(R (R Z7770 u94 94) u104 104),(R u1 Z4 1)⟩,⟨Z764,Z3845,Z764,Z764⟩,⟨Z1312,(R (R Z5156 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2050,(R Z6895 u104 104),Z2050,Z2050⟩⟩,⟨⟨Z160,Z3195,Z160,Z160⟩,⟨Z995,Z4415,Z995,Z995⟩,⟨Z1504,Z5338,Z1504,Z1504⟩,⟨(R u45 Z2300 45),Z7027,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z308,Z3412,Z308,Z308⟩,⟨Z1109,Z4848,Z1109,Z1109⟩,⟨Z1613,Z5711,Z1613,Z1613⟩,⟨(R u49 Z2524 49),Z7415,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3613,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1192,(R (R Z5077 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1847,Z6781,Z1847,Z1847⟩,⟨Z2754,Z7571,Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z2995 u124 124),(R Z7787 u94 94),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3876,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1342,(R (R Z5181 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2176,Z6941,Z2176,Z2176⟩⟩,⟨⟨Z181,Z3246,Z181,Z181⟩,⟨Z1022,Z4732,Z1022,Z1022⟩,⟨Z1526,Z5384,Z1526,Z1526⟩,⟨(R u109 Z2327 109),(R Z7112 u104 104),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z336,Z3491,Z336,Z336⟩,⟨Z1137,Z4903,Z1137,Z1137⟩,⟨(R u16 Z1633 16),(R Z5776 u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2556 113),Z7443,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z500,Z3672,Z500,Z500⟩,⟨Z1222,(R (R Z5095 u14 14) u78 78),Z1222,Z1222⟩,⟨(R Z1885 u104 104),(R Z6809 u94 94),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2778,Z7610,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3073,(R Z7821 u104 104),(R u1 Z43 1)⟩,⟨Z923,(R (R Z4124 u14 14) u78 78),Z923,Z923⟩,⟨(R u92 Z1391 92),Z5224,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2211 43),Z6969,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨(R u1 Z206 1),(R u120 Z3299 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1044,(R (R Z4762 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1577,Z5513,Z1577,Z1577⟩,⟨(R u112 (R (R Z2482 u104 104) u111 111) 112),Z7200,(R u112 (R (R Z2482 u104 104) u111 111) 112),(R u112 (R (R Z2482 u104 104) u111 111) 112)⟩⟩,⟨⟨(R u16 Z355 16),Z3525,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1157,Z4921,Z1157,Z1157⟩,⟨Z1731,(R Z6458 u94 94),Z1731,Z1731⟩,⟨(R u113 Z2617 113),(R Z7475 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3716,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u120 Z1240 120),(R (R Z5115 u14 14) u78 78),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1959,(R Z6848 u94 94),Z1959,Z1959⟩,⟨Z2832,(R Z7655 u94 94),Z2832,Z2832⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u109 Z3145 109),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z960,(R (R (R Z4177 u14 14) u78 78) u124 124),Z960,Z960⟩,⟨(R u92 Z1453 92),Z5271,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u107 Z2240 107),(R Z7006 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z273 u14 14),Z3339,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1093,Z4793,Z1093,Z1093⟩,⟨Z1593,Z5586,Z1593,Z1593⟩,⟨(R u113 Z2507 113),(R Z7263 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3574,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1176,(R (R Z5059 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1782,(R Z6725 u104 104),Z1782,Z1782⟩,⟨Z2681,(R Z7531 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z613 u80 80),Z3794,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1281,(R (R Z5136 u14 14) u78 78),Z1281,Z1281⟩,⟨Z1996,(R Z6870 u104 104),Z1996,Z1996⟩,⟨(R u120 (R Z2890 u104 104) 120),(R Z7674 u104 104),(R u120 (R Z2890 u104 104) 120),(R u120 (R Z2890 u104 104) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2968,(R Z7774 u94 94),(R u1 Z9 1)⟩,⟨(R (R Z775 u80 80) u111 111),Z3858,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1316,(R (R (R Z5162 u14 14) u78 78) u124 124),Z1316,Z1316⟩,⟨(R (R Z2070 u48 48) u56 56),Z6904,(R (R Z2070 u48 48) u56 56),(R (R Z2070 u48 48) u56 56)⟩⟩,⟨⟨Z165,(R Z3207 u94 94),Z165,Z165⟩,⟨Z1002,Z4556,Z1002,Z1002⟩,⟨Z1509,Z5346,Z1509,Z1509⟩,⟨(R u45 Z2310 45),Z7031,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z321,Z3432,Z321,Z321⟩,⟨Z1113,(R Z4865 u124 124),Z1113,Z1113⟩,⟨Z1617,Z5753,Z1617,Z1617⟩,⟨(R u49 Z2528 49),Z7420,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z455,Z3619,Z455,Z455⟩,⟨Z1197,(R (R Z5081 u14 14) u78 78),Z1197,Z1197⟩,⟨Z1856,Z6788,Z1856,Z1856⟩,⟨(R Z2760 u56 56),Z7576,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2999,(R Z7791 u94 94),(R u65 Z30 65)⟩,⟨Z894,Z3881,Z894,Z894⟩,⟨Z1353,(R (R Z5192 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2196,Z6945,Z2196,Z2196⟩⟩,⟨⟨Z185,(R Z3261 u111 111),Z185,Z185⟩,⟨(R u92 Z1026 92),(R Z4748 u124 124),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1534,Z5418,Z1534,Z1534⟩,⟨(R u45 Z2335 45),(R Z7138 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z343,Z3498,Z343,Z343⟩,⟨(R Z1145 u94 94),(R (R Z4907 u14 14) u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1640,(R Z6006 u104 104),Z1640,Z1640⟩,⟨Z2575,(R Z7456 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R Z507 u78 78),Z3682,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1226 u56 56),(R (R Z5101 u14 14) u78 78),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1890,Z6814,Z1890,Z1890⟩,⟨Z2807,(R Z7618 u104 104),Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3077 u28 28),Z7829,(R u65 Z63 65)⟩,⟨Z927,(R (R Z4142 u14 14) u78 78),Z927,Z927⟩,⟨(R u92 Z1395 92),Z5234,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2218 43),Z6975,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨(R u65 Z227 65),(R u112 Z3306 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1067,Z4770,Z1067,Z1067⟩,⟨Z1581,Z5541,Z1581,Z1581⟩,⟨(R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112),(R Z7229 u94 94),(R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112)⟩⟩,⟨⟨Z359,Z3546,Z359,Z359⟩,⟨Z1161,Z4964,Z1161,Z1161⟩,⟨Z1755,(R Z6586 u94 94),Z1755,Z1755⟩,⟨Z2642,Z7484,Z2642,Z2642⟩⟩,⟨⟨(R u107 Z557 107),Z3733,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u120 Z1245 120),(R (R Z5119 u14 14) u78 78),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1975,(R Z6852 u94 94),Z1975,Z1975⟩,⟨(R u120 Z2868 120),(R Z7659 u94 94),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3158,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z971,(R (R Z4181 u14 14) u78 78),Z971,Z971⟩,⟨(R (R u92 Z1463 92) u124 124),Z5284,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u43 Z2245 43),Z7011,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z285,Z3357,Z285,Z285⟩,⟨Z1097,Z4805,Z1097,Z1097⟩,⟨Z1601,Z5615,Z1601,Z1601⟩,⟨(R u113 Z2511 113),Z7285,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z380,Z3579,Z380,Z380⟩,⟨Z1180,(R (R Z5063 u14 14) u78 78),Z1180,Z1180⟩,⟨(R u43 Z1801 43),Z6736,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2708 113),(R Z7535 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u45 Z638 45),Z3813,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1287,(R (R Z5140 u14 14) u78 78),Z1287,Z1287⟩,⟨Z2018,Z6874,Z2018,Z2018⟩,⟨(R u49 Z2902 49),Z7681,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2979,(R Z7778 u94 94),(R u1 Z16 1)⟩,⟨(R u16 Z785 16),Z3862,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1326,(R (R (R Z5169 u14 14) u78 78) u124 124),Z1326,Z1326⟩,⟨(R (R Z2075 u48 48) u56 56),Z6913,(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩⟩,⟨⟨Z173,Z3211,Z173,Z173⟩,⟨(R Z1014 u28 28),Z4584,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1515 u94 94),Z5372,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2315 109),(R Z7073 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z328,Z3462,Z328,Z328⟩,⟨Z1122,Z4870,Z1122,Z1122⟩,⟨Z1621,Z5759,Z1621,Z1621⟩,⟨(R u49 Z2532 49),(R Z7428 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z475,Z3635,Z475,Z475⟩,⟨Z1202,(R (R Z5087 u14 14) u78 78),Z1202,Z1202⟩,⟨Z1862,Z6794,Z1862,Z1862⟩,⟨Z2769,(R Z7598 u94 94),Z2769,Z2769⟩⟩⟩,⟨⟨⟨Z35,(R u107 Z3037 107),(R Z7796 u94 94),Z35⟩,⟨Z904,Z3885,Z904,Z904⟩,⟨(R Z1381 u28 28),Z5197,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2200,Z6959,Z2200,Z2200⟩⟩,⟨⟨Z189,Z3265,Z189,Z189⟩,⟨(R u92 Z1030 92),(R (R Z4754 u14 14) u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z1543 u14 14),Z5430,(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u112 (R u109 Z2358 109) 112),(R Z7142 u94 94),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩⟩,⟨⟨Z347,Z3505,Z347,Z347⟩,⟨Z1149,(R (R Z4911 u14 14) u78 78),Z1149,Z1149⟩,⟨(R u92 Z1656 92),Z6086,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2602 113),(R Z7460 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3690,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1230,(R (R Z5105 u14 14) u78 78),Z1230,Z1230⟩,⟨(R u109 Z1925 109),(R Z6823 u104 104),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2816 120),Z7628,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 Z3115 45),(R Z7842 u104 104),(R u65 Z67 65)⟩,⟨Z932,(R (R Z4150 u14 14) u78 78),Z932,Z932⟩,⟨(R u92 Z1440 92),Z5247,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2228 107),Z6980,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3320,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1072,(R Z4781 u124 124),Z1072,Z1072⟩,⟨Z1585,Z5549,Z1585,Z1585⟩,⟨(R u49 Z2493 49),(R Z7239 u94 94),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z363,Z3553,Z363,Z363⟩,⟨Z1165,Z5019,Z1165,Z1165⟩,⟨Z1770,(R Z6665 u104 104),Z1770,Z1770⟩,⟨(R Z2651 u56 56),(R Z7492 u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u16 Z570 16),Z3763,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1254,(R (R Z5126 u14 14) u78 78),Z1254,Z1254⟩,⟨Z1987,Z6856,Z1987,Z1987⟩,⟨(R u120 Z2875 120),Z7663,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3176,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z984,(R (R Z4186 u14 14) u78 78),Z984,Z984⟩,⟨Z1467,(R Z5300 u124 124),Z1467,Z1467⟩,⟨(R u43 Z2252 43),Z7017,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R Z294 u78 78),Z3375,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1101,Z4816,Z1101,Z1101⟩,⟨Z1605,Z5662,Z1605,Z1605⟩,⟨(R u113 Z2515 113),(R Z7402 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3598,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1184,(R (R Z5067 u14 14) u78 78),Z1184,Z1184⟩,⟨(R u107 Z1819 107),Z6744,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2718 113),(R Z7552 u104 104),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u109 Z663 109),Z3820,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1296,(R (R Z5146 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2035,Z6879,Z2035,Z2035⟩,⟨(R u113 Z2934 113),Z7687,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2991,(R (R Z7783 u94 94) u104 104),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3868,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1335 92),(R (R (R Z5175 u14 14) u78 78) u124 124),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6937 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z177,Z3235,Z177,Z177⟩,⟨Z1018,(R Z4640 u124 124),Z1018,Z1018⟩,⟨Z1520,Z5376,Z1520,Z1520⟩,⟨(R u109 Z2323 109),(R Z7098 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z332,Z3467,Z332,Z332⟩,⟨Z1128,Z4887,Z1128,Z1128⟩,⟨Z1625,Z5766,Z1625,Z1625⟩,⟨(R u113 Z2552 113),Z7433,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z488,Z3653,Z488,Z488⟩,⟨Z1209,(R (R Z5091 u14 14) u78 78),Z1209,Z1209⟩,⟨Z1878,Z6802,Z1878,Z1878⟩,⟨(R u120 Z2773 120),(R Z7602 u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u107 Z3045 107),(R Z7803 u104 104),(R u1 Z39 1)⟩,⟨Z908,(R (R Z3980 u14 14) u78 78),Z908,Z908⟩,⟨(R u92 Z1387 92),Z5220,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2204,(R Z6965 u104 104),Z2204,Z2204⟩⟩,⟨⟨Z193,(R u120 Z3292 120),Z193,Z193⟩,⟨Z1034,(R (R Z4758 u14 14) u78 78),Z1034,Z1034⟩,⟨Z1573,Z5498,Z1573,Z1573⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7190,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z351,Z3519,Z351,Z351⟩,⟨Z1153,(R (R Z4915 u14 14) u78 78),Z1153,Z1153⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6227,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2612 113),Z7469,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3710,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1235,(R (R Z5109 u14 14) u78 78),Z1235,Z1235⟩,⟨Z1943,Z6828,Z1943,Z1943⟩,⟨(R u120 Z2820 120),(R Z7634 u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 Z3137 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z941,(R (R Z4160 u14 14) u78 78),Z941,Z941⟩,⟨(R u92 Z1445 92),Z5267,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2233 107),(R Z7002 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R Z269 u14 14),Z3324,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1088,Z4789,Z1088,Z1088⟩,⟨Z1589,(R Z5569 u124 124),Z1589,Z1589⟩,⟨(R u49 Z2500 49),(R Z7257 u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3560,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1169,(R Z5055 u124 124),Z1169,Z1169⟩,⟨Z1778,Z6718,Z1778,Z1778⟩,⟨(R u120 Z2666 120),Z7507,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u92 Z599 92),Z3771,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1275,(R (R Z5130 u14 14) u78 78),Z1275,Z1275⟩,⟨(R Z1991 u104 104),(R Z6863 u104 104),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u120 Z2884 120),Z7669,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩⟩,⟨⟨⟨Z141,Z3182,Z141,Z141⟩,⟨Z989,Z4337,Z989,Z989⟩,⟨Z1477,Z5327,Z1477,Z1477⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z7023 u104 104),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨(R Z298 u78 78),Z3384,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1105,Z4825,Z1105,Z1105⟩,⟨Z1609,Z5697,Z1609,Z1609⟩,⟨(R u113 Z2519 113),Z7408,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3604,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1188,(R (R Z5073 u14 14) u78 78),Z1188,Z1188⟩,⟨Z1837,(R Z6758 u104 104),Z1837,Z1837⟩,⟨(R u113 Z2726 113),Z7558,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z730 16),Z3824,(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1304,(R (R Z5150 u14 14) u78 78),Z1304,Z1304⟩,⟨(R (R Z2044 u104 104) u111 111),Z6887,(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,⟨Z2949,(R Z7704 u94 94),Z2949,Z2949⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2962,(R Z7771 u94 94),(R u1 Z5 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z3847,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1313,(R (R Z5157 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2053,Z6896,Z2053,Z2053⟩⟩,⟨⟨Z161,Z3196,Z161,Z161⟩,⟨Z996,Z4416,Z996,Z996⟩,⟨Z1505,Z5339,Z1505,Z1505⟩,⟨(R u45 Z2301 45),Z7028,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z309,Z3415,Z309,Z309⟩,⟨Z1110,Z4849,Z1110,Z1110⟩,⟨Z1614,(R Z5714 u124 124),Z1614,Z1614⟩,⟨(R u49 Z2525 49),(R Z7417 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3614,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1193,(R (R Z5078 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1849,(R Z6784 u94 94),Z1849,Z1849⟩,⟨(R Z2756 u56 56),(R Z7572 u104 104),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2996 u124 124),(R Z7788 u94 94),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3878,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1347 92),(R (R Z5182 u14 14) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2177,Z6942,Z2177,Z2177⟩⟩,⟨⟨Z182,Z3252,Z182,Z182⟩,⟨(R u92 Z1023 92),(R (R Z4733 u14 14) u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1528,(R Z5387 u124 124),Z1528,Z1528⟩,⟨(R (R u109 Z2328 109) u111 111),Z7116,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z340,Z3493,Z340,Z340⟩,⟨Z1140,(R (R Z4904 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1634,Z5777,Z1634,Z1634⟩,⟨(R u113 Z2557 113),(R Z7453 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z501,Z3674,Z501,Z501⟩,⟨(R Z1223 u56 56),(R (R Z5096 u14 14) u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z1886 u104 104),Z6811,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2780,(R Z7612 u104 104),Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3074 u28 28),(R Z7822 u104 104),(R u1 Z44 1)⟩,⟨Z924,(R (R Z4126 u14 14) u78 78),Z924,Z924⟩,⟨(R u92 Z1392 92),Z5225,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2213 43),Z6970,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u65 Z221 65),(R u112 Z3300 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1063,(R (R (R Z4765 u14 14) u78 78) u124 124),Z1063,Z1063⟩,⟨Z1578,Z5519,Z1578,Z1578⟩,⟨(R u112 (R (R (R Z2483 u80 80) u104 104) u111 111) 112),Z7201,(R u112 (R (R (R Z2483 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u104 104) u111 111) 112)⟩⟩,⟨⟨Z356,Z3531,Z356,Z356⟩,⟨Z1158,Z4946,Z1158,Z1158⟩,⟨Z1742,Z6478,Z1742,Z1742⟩,⟨Z2626,Z7479,Z2626,Z2626⟩⟩,⟨⟨(R u107 Z551 107),Z3718,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1241,(R (R Z5116 u14 14) u78 78),Z1241,Z1241⟩,⟨Z1962,(R Z6849 u94 94),Z1962,Z1962⟩,⟨Z2833,(R Z7656 u94 94),Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u109 Z3147 109),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z962,(R (R (R Z4178 u14 14) u78 78) u124 124),Z962,Z962⟩,⟨(R u92 Z1456 92),(R Z5274 u124 124),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7007 u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z276,Z3351,Z276,Z276⟩,⟨Z1094,(R Z4796 u124 124),Z1094,Z1094⟩,⟨Z1594,Z5608,Z1594,Z1594⟩,⟨(R u113 Z2508 113),(R Z7264 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z372,Z3575,Z372,Z372⟩,⟨Z1177,(R (R Z5060 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1784,Z6726,Z1784,Z1784⟩,⟨(R u49 Z2682 49),(R Z7532 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z618,Z3799,Z618,Z618⟩,⟨Z1283,(R (R Z5137 u14 14) u78 78),Z1283,Z1283⟩,⟨Z2006,(R Z6871 u104 104),Z2006,Z2006⟩,⟨(R u120 (R Z2891 u104 104) 120),(R Z7676 u104 104),(R u120 (R Z2891 u104 104) 120),(R u120 (R Z2891 u104 104) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2971,(R Z7775 u94 94),(R u1 Z11 1)⟩,⟨(R Z776 u111 111),Z3859,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1317,(R (R Z5163 u14 14) u78 78),Z1317,Z1317⟩,⟨(R Z2072 u56 56),Z6905,(R Z2072 u56 56),(R Z2072 u56 56)⟩⟩,⟨⟨Z166,(R Z3208 u94 94),Z166,Z166⟩,⟨Z1005,Z4560,Z1005,Z1005⟩,⟨Z1510,Z5350,Z1510,Z1510⟩,⟨(R u45 Z2311 45),Z7032,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z323,Z3433,Z323,Z323⟩,⟨Z1114,Z4866,Z1114,Z1114⟩,⟨Z1618,Z5754,Z1618,Z1618⟩,⟨(R u49 Z2529 49),Z7422,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z459,Z3620,Z459,Z459⟩,⟨Z1198,(R (R Z5082 u14 14) u78 78),Z1198,Z1198⟩,⟨Z1858,Z6789,Z1858,Z1858⟩,⟨(R u120 Z2762 120),Z7577,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u43 Z3005 43),(R Z7792 u94 94),(R u65 Z31 65)⟩,⟨Z895,Z3882,Z895,Z895⟩,⟨(R Z1358 u94 94),Z5194,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2197,(R Z6950 u94 94),Z2197,Z2197⟩⟩,⟨⟨Z186,(R Z3262 u111 111),Z186,Z186⟩,⟨Z1027,(R (R Z4751 u14 14) u78 78),Z1027,Z1027⟩,⟨Z1537,Z5421,Z1537,Z1537⟩,⟨(R u45 Z2337 45),(R (R Z7139 u94 94) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z344,Z3500,Z344,Z344⟩,⟨(R Z1146 u94 94),(R (R Z4908 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u16 Z1641 16),Z6021,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2576 49),(R Z7457 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3683,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1227 u56 56),(R (R Z5102 u14 14) u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u45 Z1892 45),(R Z6820 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2809 u56 56),(R Z7619 u104 104),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3078 u28 28),Z7832,(R u65 Z64 65)⟩,⟨Z929,(R (R Z4144 u14 14) u78 78),Z929,Z929⟩,⟨Z1397,Z5241,Z1397,Z1397⟩,⟨(R u43 Z2224 43),(R Z6976 u104 104),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u65 Z232 65),(R u120 (R u112 Z3310 112) 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1068,Z4772,Z1068,Z1068⟩,⟨Z1582,Z5543,Z1582,Z1582⟩,⟨(R u49 Z2490 49),Z7230,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z360,Z3547,Z360,Z360⟩,⟨Z1162,Z4965,Z1162,Z1162⟩,⟨Z1756,(R Z6594 u94 94),Z1756,Z1756⟩,⟨Z2648,Z7485,Z2648,Z2648⟩⟩,⟨⟨(R u107 Z558 107),Z3735,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u120 Z1246 120),(R (R Z5121 u14 14) u78 78),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z1976,(R Z6853 u94 94),Z1976,Z1976⟩,⟨(R u120 Z2870 120),Z7660,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3169,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z979,(R (R Z4182 u14 14) u78 78),Z979,Z979⟩,⟨(R (R u92 Z1464 92) u124 124),(R Z5295 u124 124),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u43 Z2246 43),Z7012,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z286,Z3359,Z286,Z286⟩,⟨Z1098,Z4813,Z1098,Z1098⟩,⟨Z1602,Z5623,Z1602,Z1602⟩,⟨(R u113 Z2512 113),Z7292,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z382,Z3591,Z382,Z382⟩,⟨Z1181,(R (R Z5064 u14 14) u78 78),Z1181,Z1181⟩,⟨(R u43 Z1802 43),(R Z6739 u94 94),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2712 113),(R Z7538 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u109 Z657 109),Z3814,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1290,(R (R Z5141 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2020,Z6875,Z2020,Z2020⟩,⟨(R u113 Z2921 113),Z7683,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2982,(R Z7780 u94 94),(R u1 Z18 1)⟩,⟨(R u16 Z794 16),Z3863,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1327,(R (R Z5170 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6932,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z174,Z3220,Z174,Z174⟩,⟨(R Z1015 u28 28),Z4588,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R Z1516 u94 94),Z5373,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2316 109),Z7078,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z329,Z3463,Z329,Z329⟩,⟨Z1124,(R Z4873 u124 124),Z1124,Z1124⟩,⟨Z1622,Z5760,Z1622,Z1622⟩,⟨(R u113 Z2549 113),Z7429,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3637,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1203,(R (R Z5088 u14 14) u78 78),Z1203,Z1203⟩,⟨Z1866,(R Z6797 u94 94),Z1866,Z1866⟩,⟨Z2770,(R (R Z7599 u94 94) u104 104),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u107 Z3041 107),(R Z7797 u104 104),(R u1 Z36 1)⟩,⟨Z905,Z3886,Z905,Z905⟩,⟨(R Z1382 u28 28),Z5207,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2201,(R Z6962 u94 94),Z2201,Z2201⟩⟩,⟨⟨Z190,Z3268,Z190,Z190⟩,⟨Z1031,(R (R Z4755 u14 14) u78 78),Z1031,Z1031⟩,⟨(R Z1544 u14 14),Z5435,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 Z2360 109),(R Z7144 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z348,Z3506,Z348,Z348⟩,⟨Z1150,(R (R Z4912 u14 14) u78 78),Z1150,Z1150⟩,⟨(R u92 Z1658 92),Z6093,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2603 113),Z7464,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z512,Z3696,Z512,Z512⟩,⟨(R u120 Z1231 120),(R (R Z5106 u14 14) u78 78),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 Z1930 109),Z6824,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2817 120),Z7629,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u45 Z3119 45),Z7848,(R u65 Z68 65)⟩,⟨Z933,(R (R Z4152 u14 14) u78 78),Z933,Z933⟩,⟨(R u92 Z1441 92),Z5248,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 Z2229 107),Z6981,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z247,Z3321,Z247,Z247⟩,⟨Z1076,Z4782,Z1076,Z1076⟩,⟨Z1586,Z5550,Z1586,Z1586⟩,⟨(R u49 Z2495 49),Z7240,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3555,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1166,Z5023,Z1166,Z1166⟩,⟨Z1771,(R Z6669 u104 104),Z1771,Z1771⟩,⟨Z2652,(R Z7503 u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u16 Z576 16),Z3765,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1255,(R (R Z5127 u14 14) u78 78),Z1255,Z1255⟩,⟨Z1988,(R Z6857 u104 104),Z1988,Z1988⟩,⟨(R u120 Z2877 120),Z7665,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3179,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z985,(R (R Z4188 u14 14) u78 78),Z985,Z985⟩,⟨Z1468,Z5301,Z1468,Z1468⟩,⟨(R u112 (R u107 Z2269 107) 112),Z7018,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨(R Z295 u78 78),Z3376,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1102,Z4819,Z1102,Z1102⟩,⟨Z1606,Z5664,Z1606,Z1606⟩,⟨(R u113 Z2516 113),(R Z7405 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3599,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1185,(R (R (R Z5070 u14 14) u78 78) u124 124),Z1185,Z1185⟩,⟨(R u107 Z1827 107),Z6746,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2719 113),(R Z7553 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 Z664 109),Z3821,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1299,(R (R Z5147 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2038,Z6880,Z2038,Z2038⟩,⟨(R u113 Z2937 113),(R Z7697 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2992,(R (R Z7784 u94 94) u104 104),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3873,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1336 92),(R (R Z5176 u14 14) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6938,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z178,Z3236,Z178,Z178⟩,⟨Z1019,Z4648,Z1019,Z1019⟩,⟨Z1521,Z5380,Z1521,Z1521⟩,⟨(R u109 Z2324 109),Z7103,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z333,Z3472,Z333,Z333⟩,⟨Z1131,(R Z4891 u124 124),Z1131,Z1131⟩,⟨Z1627,Z5767,Z1627,Z1627⟩,⟨(R u113 Z2553 113),(R Z7435 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z489,Z3654,Z489,Z489⟩,⟨Z1212,(R (R Z5092 u14 14) u78 78),Z1212,Z1212⟩,⟨Z1879,Z6803,Z1879,Z1879⟩,⟨(R u120 Z2774 120),(R Z7603 u94 94),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3047 u124 124),(R Z7806 u104 104),(R u1 Z40 1)⟩,⟨Z920,Z3991,Z920,Z920⟩,⟨(R u92 Z1388 92),Z5221,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2205,Z6966,Z2205,Z2205⟩⟩,⟨⟨Z194,(R u112 Z3293 112),Z194,Z194⟩,⟨(R u92 Z1035 92),(R (R Z4759 u14 14) u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1574,(R Z5506 u124 124),Z1574,Z1574⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7191,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z352,Z3521,Z352,Z352⟩,⟨Z1154,(R (R (R Z4918 u14 14) u78 78) u124 124),Z1154,Z1154⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6302,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2613 113),Z7470,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3712,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u120 Z1236 120),(R (R (R Z5112 u14 14) u78 78) u124 124),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1949,(R Z6830 u94 94),Z1949,Z1949⟩,⟨(R u120 Z2821 120),(R Z7652 u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩⟩,⟨⟨⟨Z87,(R u109 Z3139 109),Z87,Z87⟩,⟨Z957,(R (R Z4164 u14 14) u78 78),Z957,Z957⟩,⟨(R u92 Z1447 92),Z5268,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2234 107),(R (R Z7003 u94 94) u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z270,Z3325,Z270,Z270⟩,⟨Z1089,Z4790,Z1089,Z1089⟩,⟨Z1590,Z5570,Z1590,Z1590⟩,⟨(R u49 Z2502 49),(R (R Z7259 u94 94) u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3566,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1172,Z5056,Z1172,Z1172⟩,⟨Z1779,Z6719,Z1779,Z1779⟩,⟨(R u120 Z2667 120),Z7508,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u92 Z605 92),Z3773,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1276,(R (R Z5131 u14 14) u78 78),Z1276,Z1276⟩,⟨(R Z1992 u104 104),Z6864,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u120 (R Z2887 u104 104) 120),Z7671,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩⟩,⟨⟨⟨Z147,Z3183,Z147,Z147⟩,⟨Z990,Z4338,Z990,Z990⟩,⟨Z1489,Z5328,Z1489,Z1489⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z7024 u104 104),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨(R Z299 u78 78),Z3388,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1106,Z4828,Z1106,Z1106⟩,⟨Z1610,Z5707,Z1610,Z1610⟩,⟨(R u113 Z2521 113),Z7410,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3606,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1189,(R (R Z5074 u14 14) u78 78),Z1189,Z1189⟩,⟨Z1840,Z6762,Z1840,Z1840⟩,⟨Z2731,Z7566,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z732 16),Z3825,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1305,(R (R Z5151 u14 14) u78 78),Z1305,Z1305⟩,⟨(R (R Z2046 u104 104) u111 111),Z6888,(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,⟨Z2952,Z7708,Z2952,Z2952⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2963,(R Z7772 u94 94),(R u1 Z7 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z3848,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1314,(R (R Z5158 u14 14) u78 78),Z1314,Z1314⟩,⟨Z2056,Z6897,Z2056,Z2056⟩⟩,⟨⟨Z162,Z3201,Z162,Z162⟩,⟨Z999,Z4440,Z999,Z999⟩,⟨Z1506,Z5341,Z1506,Z1506⟩,⟨(R u45 Z2307 45),Z7029,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z310,Z3417,Z310,Z310⟩,⟨Z1111,Z4858,Z1111,Z1111⟩,⟨Z1615,Z5716,Z1615,Z1615⟩,⟨(R u49 Z2526 49),Z7418,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3616,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1194,(R (R Z5079 u14 14) u78 78),Z1194,Z1194⟩,⟨Z1850,Z6786,Z1850,Z1850⟩,⟨(R Z2757 u56 56),Z7573,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2997,(R Z7789 u94 94),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3879,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1348 92),(R (R (R Z5190 u14 14) u78 78) u124 124),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2178,Z6943,Z2178,Z2178⟩⟩,⟨⟨Z183,(R Z3258 u111 111),Z183,Z183⟩,⟨(R u92 Z1024 92),Z4735,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1530,Z5389,Z1530,Z1530⟩,⟨Z2329,Z7117,Z2329,Z2329⟩⟩,⟨⟨Z341,Z3495,Z341,Z341⟩,⟨(R Z1142 u94 94),(R (R Z4905 u14 14) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u16 Z1635 16),(R Z5786 u124 124),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2558 113),(R Z7454 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z505,Z3675,Z505,Z505⟩,⟨(R Z1224 u56 56),(R (R (R Z5099 u14 14) u78 78) u124 124),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R Z1888 u104 104),(R Z6812 u104 104),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2785,Z7613,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3075 u28 28),Z7823,(R u1 Z45 1)⟩,⟨Z925,(R (R Z4128 u14 14) u78 78),Z925,Z925⟩,⟨(R u92 Z1393 92),(R Z5232 u124 124),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2214 43),(R Z6973 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u65 Z225 65),(R u120 (R u112 Z3304 112) 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1064,(R (R Z4766 u14 14) u78 78),Z1064,Z1064⟩,⟨Z1579,Z5521,Z1579,Z1579⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),Z7215,(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z357,Z3540,Z357,Z357⟩,⟨Z1159,(R Z4949 u124 124),Z1159,Z1159⟩,⟨Z1749,Z6485,Z1749,Z1749⟩,⟨Z2628,Z7480,Z2628,Z2628⟩⟩,⟨⟨(R u107 Z554 107),Z3719,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u120 Z1242 120),(R (R Z5117 u14 14) u78 78),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1964,(R (R Z6850 u94 94) u104 104),Z1964,Z1964⟩,⟨Z2839,(R Z7657 u94 94),Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u109 Z3150 109),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z967,(R (R (R Z4179 u14 14) u78 78) u124 124),Z967,Z967⟩,⟨(R (R u92 Z1461 92) u124 124),Z5275,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨Z2242,(R Z7008 u94 94),Z2242,Z2242⟩⟩,⟨⟨Z277,Z3352,Z277,Z277⟩,⟨Z1095,Z4798,Z1095,Z1095⟩,⟨Z1599,Z5611,Z1599,Z1599⟩,⟨(R u113 Z2509 113),Z7276,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3577,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1178,(R (R Z5061 u14 14) u78 78),Z1178,Z1178⟩,⟨(R u43 Z1789 43),Z6730,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2688 49),(R (R Z7533 u94 94) u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u45 Z634 45),Z3800,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1284,(R (R Z5138 u14 14) u78 78),Z1284,Z1284⟩,⟨Z2008,(R Z6872 u104 104),Z2008,Z2008⟩,⟨(R u120 (R Z2892 u104 104) 120),(R Z7677 u104 104),(R u120 (R Z2892 u104 104) 120),(R u120 (R Z2892 u104 104) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2972,(R (R Z7776 u94 94) u104 104),(R u1 Z12 1)⟩,⟨(R u16 Z782 16),Z3860,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1324,(R (R Z5164 u14 14) u78 78),Z1324,Z1324⟩,⟨(R (R Z2073 u48 48) u56 56),(R Z6908 u94 94),(R (R Z2073 u48 48) u56 56),(R (R Z2073 u48 48) u56 56)⟩⟩,⟨⟨Z167,(R Z3209 u94 94),Z167,Z167⟩,⟨Z1008,Z4568,Z1008,Z1008⟩,⟨(R Z1513 u94 94),Z5362,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2312 45),Z7033,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z324,Z3434,Z324,Z324⟩,⟨Z1115,Z4867,Z1115,Z1115⟩,⟨Z1619,Z5755,Z1619,Z1619⟩,⟨(R u49 Z2530 49),(R Z7425 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z469,Z3632,Z469,Z469⟩,⟨Z1199,(R (R (R Z5085 u14 14) u78 78) u124 124),Z1199,Z1199⟩,⟨Z1859,Z6790,Z1859,Z1859⟩,⟨(R u120 Z2763 120),Z7584,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u43 Z3009 43),(R Z7793 u94 94),(R u65 Z32 65)⟩,⟨Z898,Z3883,Z898,Z898⟩,⟨Z1360,Z5195,Z1360,Z1360⟩,⟨Z2198,Z6954,Z2198,Z2198⟩⟩,⟨⟨Z187,(R Z3263 u111 111),Z187,Z187⟩,⟨Z1028,(R (R Z4752 u14 14) u78 78),Z1028,Z1028⟩,⟨(R Z1540 u14 14),Z5423,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u112 (R u109 Z2356 109) 112),(R Z7140 u94 94),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨Z345,Z3501,Z345,Z345⟩,⟨(R Z1147 u94 94),(R (R Z4909 u14 14) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u16 Z1645 16),Z6054,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2579 49),(R Z7458 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z509,Z3684,Z509,Z509⟩,⟨Z1228,(R (R Z5103 u14 14) u78 78),Z1228,Z1228⟩,⟨(R u109 Z1918 109),Z6821,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2810 u56 56),Z7623,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3105,(R Z7833 u104 104),(R u65 Z65 65)⟩,⟨Z930,(R (R Z4146 u14 14) u78 78),Z930,Z930⟩,⟨Z1404,(R Z5244 u124 124),Z1404,Z1404⟩,⟨(R u43 Z2225 43),Z6977,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3318,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1070,Z4773,Z1070,Z1070⟩,⟨Z1583,Z5544,Z1583,Z1583⟩,⟨(R u49 Z2491 49),Z7234,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3548,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1163,Z5013,Z1163,Z1163⟩,⟨Z1768,(R Z6597 u94 94),Z1768,Z1768⟩,⟨(R Z2649 u56 56),Z7488,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z565,Z3739,Z565,Z565⟩,⟨(R u120 Z1247 120),(R (R (R Z5124 u14 14) u78 78) u124 124),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1979,(R Z6854 u94 94),Z1979,Z1979⟩,⟨(R u120 Z2871 120),(R Z7661 u104 104),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3171,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z980,(R (R Z4183 u14 14) u78 78),Z980,Z980⟩,⟨(R (R u92 Z1465 92) u124 124),Z5296,(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨(R u43 Z2250 43),Z7014,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z289,Z3372,Z289,Z289⟩,⟨Z1099,Z4814,Z1099,Z1099⟩,⟨Z1603,(R Z5650 u124 124),Z1603,Z1603⟩,⟨(R u113 Z2513 113),Z7398,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z385,Z3593,Z385,Z385⟩,⟨Z1182,(R (R Z5065 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u107 Z1815 107),(R Z6742 u104 104),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2713 113),(R Z7546 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 Z659 109),Z3817,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1292,(R (R Z5142 u14 14) u78 78),Z1292,Z1292⟩,⟨Z2021,Z6876,Z2021,Z2021⟩,⟨(R u113 Z2924 113),Z7685,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2989,(R Z7781 u94 94),(R u65 Z19 65)⟩,⟨(R u16 (R Z798 u14 14) 16),Z3864,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R Z1330 u28 28),(R (R Z5171 u14 14) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6933,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z175,Z3232,Z175,Z175⟩,⟨Z1016,Z4600,Z1016,Z1016⟩,⟨(R Z1517 u94 94),Z5374,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2317 109),(R Z7086 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z330,Z3464,Z330,Z330⟩,⟨Z1125,Z4876,Z1125,Z1125⟩,⟨Z1623,Z5761,Z1623,Z1623⟩,⟨(R u113 Z2550 113),Z7430,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z483,Z3639,Z483,Z483⟩,⟨Z1206,(R (R Z5089 u14 14) u78 78),Z1206,Z1206⟩,⟨Z1873,(R Z6800 u104 104),Z1873,Z1873⟩,⟨(R u120 Z2771 120),(R Z7600 u94 94),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u107 Z3042 107),Z7798,(R u1 Z37 1)⟩,⟨Z906,(R (R Z3978 u14 14) u78 78),Z906,Z906⟩,⟨(R Z1383 u28 28),Z5208,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2202,Z6963,Z2202,Z2202⟩⟩,⟨⟨Z191,Z3271,Z191,Z191⟩,⟨(R u92 Z1032 92),(R (R Z4756 u14 14) u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R Z1545 u14 14),Z5441,(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u109 Z2361 109),(R Z7162 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z349,Z3512,Z349,Z349⟩,⟨Z1151,(R (R Z4913 u14 14) u78 78),Z1151,Z1151⟩,⟨(R u92 Z1669 92),Z6161,(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R u113 Z2604 113),Z7466,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3707,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1232,(R (R Z5107 u14 14) u78 78),Z1232,Z1232⟩,⟨(R u109 Z1931 109),Z6825,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2818 120),Z7630,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u45 Z3121 45),Z7851,(R u65 Z69 65)⟩,⟨Z934,(R (R Z4154 u14 14) u78 78),Z934,Z934⟩,⟨(R u92 Z1442 92),Z5257,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2230 107),Z6987,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z263,Z3322,Z263,Z263⟩,⟨Z1077,Z4783,Z1077,Z1077⟩,⟨Z1587,Z5552,Z1587,Z1587⟩,⟨(R u49 Z2496 49),Z7246,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z365,Z3557,Z365,Z365⟩,⟨Z1167,(R Z5026 u124 124),Z1167,Z1167⟩,⟨Z1772,Z6713,Z1772,Z1772⟩,⟨(R u120 Z2660 120),Z7505,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z589 u28 28),Z3767,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1258,(R (R Z5128 u14 14) u78 78),Z1258,Z1258⟩,⟨Z1989,Z6858,Z1989,Z1989⟩,⟨(R u120 Z2879 120),(R Z7667 u104 104),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3180,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z986,Z4232,Z986,Z986⟩,⟨Z1471,(R Z5310 u124 124),Z1471,Z1471⟩,⟨(R u107 Z2270 107),Z7021,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z296,Z3378,Z296,Z296⟩,⟨Z1103,(R Z4823 u124 124),Z1103,Z1103⟩,⟨Z1607,Z5671,Z1607,Z1607⟩,⟨(R u113 Z2517 113),Z7406,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z402 u104 104),Z3601,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1186,(R (R Z5071 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u107 Z1828 107),Z6747,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2720 113),(R Z7555 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z724,Z3822,Z724,Z724⟩,⟨Z1301,(R (R Z5148 u14 14) u78 78),Z1301,Z1301⟩,⟨Z2041,Z6883,Z2041,Z2041⟩,⟨Z2942,(R Z7701 u94 94),Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2993 u124 124),(R (R Z7785 u94 94) u104 104),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3874,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1337 92),(R (R Z5177 u14 14) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2155,Z6939,Z2155,Z2155⟩⟩,⟨⟨Z179,Z3237,Z179,Z179⟩,⟨(R u92 Z1020 92),Z4688,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1523,Z5381,Z1523,Z1523⟩,⟨(R u109 Z2325 109),(R Z7109 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z334,Z3488,Z334,Z334⟩,⟨Z1133,(R Z4901 u124 124),Z1133,Z1133⟩,⟨(R u16 Z1628 16),(R Z5771 u124 124),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2554 113),Z7436,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z495,Z3656,Z495,Z495⟩,⟨Z1215,(R (R Z5093 u14 14) u78 78),Z1215,Z1215⟩,⟨Z1883,Z6805,Z1883,Z1883⟩,⟨(R u120 Z2775 120),(R Z7604 u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3057,Z7813,(R u1 Z41 1)⟩,⟨Z921,(R (R Z4052 u14 14) u78 78),Z921,Z921⟩,⟨(R u92 Z1389 92),Z5222,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2206,Z6967,Z2206,Z2206⟩⟩,⟨⟨(R u1 Z195 1),Z3294,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1038,(R (R Z4760 u14 14) u78 78),Z1038,Z1038⟩,⟨Z1575,(R Z5507 u124 124),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7193 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z353,Z3522,Z353,Z353⟩,⟨Z1155,(R (R Z4919 u14 14) u78 78),Z1155,Z1155⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6314 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2614 113),Z7473,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3713,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u120 Z1237 120),(R (R Z5113 u14 14) u78 78),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1955,(R Z6833 u104 104),Z1955,Z1955⟩,⟨(R u120 Z2822 120),(R Z7653 u94 94),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩⟩,⟨⟨⟨Z88,(R u109 Z3141 109),Z88,Z88⟩,⟨Z958,(R (R Z4166 u14 14) u78 78),Z958,Z958⟩,⟨(R u92 Z1450 92),Z5269,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u107 Z2238 107),(R Z7004 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R Z271 u14 14),Z3326,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1090,Z4791,Z1090,Z1090⟩,⟨Z1591,Z5571,Z1591,Z1591⟩,⟨(R u49 Z2505 49),(R Z7260 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z369,Z3570,Z369,Z369⟩,⟨Z1173,(R (R Z5057 u14 14) u78 78),Z1173,Z1173⟩,⟨Z1780,(R Z6722 u94 94),Z1780,Z1780⟩,⟨(R u120 Z2673 120),Z7510,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u92 Z607 92),Z3774,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1278,(R (R Z5132 u14 14) u78 78),Z1278,Z1278⟩,⟨(R Z1993 u104 104),Z6865,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u120 Z2888 120),Z7672,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨Z158,Z3184,Z158,Z158⟩,⟨Z992,Z4379,Z992,Z992⟩,⟨Z1490,Z5332,Z1490,Z1490⟩,⟨(R u107 Z2277 107),(R Z7025 u104 104),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z300,Z3390,Z300,Z300⟩,⟨Z1107,(R Z4835 u124 124),Z1107,Z1107⟩,⟨Z1611,Z5708,Z1611,Z1611⟩,⟨Z2522,Z7411,Z2522,Z2522⟩⟩,⟨⟨Z406,Z3608,Z406,Z406⟩,⟨Z1190,(R (R Z5075 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1841,Z6779,Z1841,Z1841⟩,⟨Z2734,(R Z7569 u94 94),Z2734,Z2734⟩⟩,⟨⟨Z736,Z3830,Z736,Z736⟩,⟨Z1306,(R (R (R Z5154 u14 14) u78 78) u124 124),Z1306,Z1306⟩,⟨(R (R Z2047 u104 104) u111 111),Z6889,(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,⟨Z2958,Z7732,Z2958,Z2958⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38887 ok38887)
