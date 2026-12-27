import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s30011 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342697) (lf 155653) (lf 155653)) (node (lf 12282290311) (lf 116561923440716) (lf 12282290311) (lf 12282290311)) (node (lf 8412634141899923931268) (lf 6567779557548658819084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9076870068535266164902)) (node (node (lf 110511187435657) (lf 12483584058) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040468651) (lf 9371810782835944980538) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644899552838074382) (lf 96766955749396) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16040911055)) (node (node (lf 97316510998665) (lf 1008916280780783688) (lf 97316510998665) (lf 97316510998665)) (node (lf 7852171315) (lf 1004399484933111844) (lf 7852171315) (lf 7852171315)) (node (lf 1728663) (lf 7010528450110397169700) (lf 1728663) (lf 1728663)) (lf 16510779608)) (node (node (lf 1269787) (lf 98966650126366) (lf 1269787) (lf 1269787)) (node (lf 1024053) (lf 747685508200841224) (lf 1024053) (lf 1024053)) (node (lf 794719) (lf 127555160834096) (lf 794719) (lf 794719)) (lf 3522841))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 139654889193596) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532526851584983048) (lf 8707628891700623392780) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 132506789159081)) (node (node (lf 11476787339) (lf 16912769148) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176731369638) (lf 122606285062156) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 13758963857) (lf 765703206855852070) (lf 13758963857) (lf 13758963857)) (lf 16175194289)) (node (node (lf 7748434236364146507923) (lf 7084234350616960499728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152566636692) (lf 1004407181917274154) (lf 134152566636692) (lf 134152566636692)) (node (lf 14564368585) (lf 11006312484) (lf 14564368585) (lf 14564368585)) (lf 17114816699)) (node (node (lf 88521357615247) (lf 131952670539816) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575607) (lf 6272640657369000624136) (lf 12953575607) (lf 12953575607)) (node (lf 1013431976714764448) (lf 129757942218856) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 13087408144) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 6715425583125804515368) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893214411) (lf 8707745985290935238668) (lf 13893214411) (lf 13893214411)) (lf 7584194637)) (node (node (lf 43432789811215) (lf 1080971123556745246) (lf 43432789811215) (lf 43432789811215)) (node (lf 12953460905) (lf 122606285078542) (lf 12953460905) (lf 12953460905)) (node (lf 1728707) (lf 882802294725836848) (lf 1728707) (lf 1728707)) (lf 112434676543674628493180980)) (node (node (lf 954846693886673028) (lf 7084306408210998558736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772813337) (lf 1062965522482430002) (lf 31339772813337) (lf 31339772813337)) (node (lf 614427) (lf 1044926379994841126) (lf 614427) (lf 614427)) (lf 14093884496544902529118)) (node (node (lf 123708011454617) (lf 109963377180726) (lf 123708011454617) (lf 123708011454617)) (node (lf 9371810785588751548574) (lf 1044909887320424456) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1597603) (lf 3539273))) (node (node (node (lf 40133852274697) (lf 878304192119652376) (lf 40133852274697) (lf 40133852274697)) (node (lf 352269) (lf 7600959377255090946100) (lf 352269) (lf 352269)) (node (lf 130305886871693) (lf 96766553096206) (lf 130305886871693) (lf 130305886871693)) (lf 69826572574799)) (node (node (lf 7600770206283894702214) (lf 918841538581725238) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133602945179827) (lf 122607358967856) (lf 133602945179827) (lf 133602945179827)) (node (lf 974937) (lf 1071964474192019524) (lf 974937) (lf 974937)) (lf 9298262528114529304756)) (node (node (lf 12282159239) (lf 116558433779736) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 15839518828) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056347) (lf 127554758180906) (lf 2056347) (lf 2056347)) (lf 3178761)) (node (node (lf 3557105701) (lf 139650460008506) (lf 3557105701) (lf 3557105701)) (node (lf 1630403) (lf 8707529812508821061644) (lf 1630403) (lf 1630403)) (lf 16443547845) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 123159127523406) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302198343) (lf 8560027917512914272268) (lf 5302198343) (lf 5302198343)) (lf 108807456308923179341512744)) (node (node (lf 7379382255801213173892) (lf 13423108168) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819243151) (lf 116009215262728) (lf 12819243151) (lf 12819243151)) (node (lf 13893214409) (lf 1062930883168108564) (lf 13893214409) (lf 13893214409)) (lf 62129856946281)) (node (node (lf 11879456909) (lf 1080976073842098252) (lf 11879456909) (lf 11879456909)) (node (lf 7852204085) (lf 1062972118612672548) (lf 7852204085) (lf 7852204085)) (node (lf 2023623) (lf 792723698129174564) (lf 2023623) (lf 2023623)) (lf 2056315)) (node (node (lf 10671579283) (lf 116558836432926) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956091) (lf 882793497022201864) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843423) (lf 129754318340146) (lf 1843423) (lf 1843423)) (lf 3473695))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061833) (lf 6715425577628246376478) (lf 31339370061833) (lf 31339370061833)) (node (lf 15638012103) (lf 7010555458514021908492) (lf 15638012103) (lf 15638012103)) (lf 16846266603)) (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (node (lf 1071961176328683662) (lf 950356287794053132) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 16175079625) (lf 1062940782262845478) (lf 16175079625) (lf 16175079625)) (lf 16175145137)) (node (node (lf 10182836929063844724740) (lf 100065222246416) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 950357389721616432) (lf 34638441930791) (lf 34638441930791)) (node (lf 1843417) (lf 8707908128071660404772) (lf 1843417) (lf 1843417)) (lf 2072701)) (node (node (lf 8191210140627843104918) (lf 102266661453876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 8707610875103090622472) (lf 17114341567) (lf 17114341567)) (lf 1925349) (lf 3522881))) (node (node (node (lf 2617319431) (lf 878301992559493136) (lf 2617319431) (lf 2617319431)) (node (lf 1044928033423917192) (lf 7084369471799921393704) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893197963) (lf 8781713105571002810380) (lf 13893197963) (lf 13893197963)) (lf 139104127639757)) (node (node (lf 87420906365067) (lf 878301994170105896) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174817457) (lf 1071979316391034894) (lf 16174817457) (lf 16174817457)) (node (lf 64327135043605) (lf 1062947379332612146) (lf 64327135043605) (lf 64327135043605)) (lf 16443662517)) (node (node (lf 1237015) (lf 7084387473004291375120) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 130856849883192) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810643) (lf 792726996664057898) (lf 1810643) (lf 1810643)) (lf 115457101795695841518534718)) (node (node (lf 1008911880453079192) (lf 123157516910646) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362543153) (lf 104462731952136) (lf 4362543153) (lf 4362543153)) (lf 7047258181) (lf 3490125))) (node (node (node (lf 79791760605869319544422404) (lf 954870333587488792) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288637453) (lf 7084387493895012302902) (lf 3288637453) (lf 3288637453)) (node (lf 14832738445) (lf 1062937482922655764) (lf 14832738445) (lf 14832738445)) (lf 140203907735787)) (node (node (lf 26939175854089) (lf 1144021519950659638) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213631667) (lf 122608298491966) (lf 133603213631667) (lf 133603213631667)) (node (lf 778263) (lf 1071986464424575084) (lf 778263) (lf 778263)) (lf 2023667)) (node (node (lf 10330428896601853558792) (lf 139648178307096) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004372998013082) (lf 720652915320127496) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321741) (lf 8707664940288851722288) (lf 6510321741) (lf 6510321741)) (lf 3244301)) (node (node (lf 810740302977712260) (lf 116561118134336) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 55530505183301) (lf 765699906978791436) (lf 55530505183301) (lf 55530505183301)) (lf 7449944167) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 1138823) (lf 1138823)) (node (lf 31339370061863) (lf 131955623329876) (lf 31339370061863) (lf 31339370061863)) (node (lf 13490512007) (lf 8707610877302113878028) (lf 13490512007) (lf 13490512007)) (lf 15638257833)) (node (node (lf 7379454317793767399556) (lf 14227767331) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11476983951) (lf 1004399483054063624) (lf 11476983951) (lf 11476983951)) (node (lf 15101190345) (lf 765702107344224292) (lf 15101190345) (lf 15101190345)) (lf 1657386792662171752)) (node (node (lf 11879587985) (lf 1144030866671910996) (lf 11879587985) (lf 11879587985)) (node (lf 7852171285) (lf 1004396186532397094) (lf 7852171285) (lf 7852171285)) (node (lf 1777753) (lf 8707655926492527198244) (lf 1777753) (lf 1777753)) (lf 8523833451)) (node (node (lf 12550627467) (lf 100066832859176) (lf 12550627467) (lf 12550627467)) (node (lf 34638576148511) (lf 10738532360) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 15570108472) (lf 1843297) (lf 1843297)) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824421) (lf 7600878300367170224158) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490495625) (lf 8781442889593360089100) (lf 13490495625) (lf 13490495625)) (lf 16040943819)) (node (node (lf 112709673787525) (lf 878301993499017246) (lf 112709673787525) (lf 112709673787525)) (node (lf 7583703081) (lf 1004407179904008204) (lf 7583703081) (lf 7583703081)) (node (lf 1080987069697327304) (lf 93469226237994) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 16846332147)) (node (node (lf 99516071190675) (lf 113259361976336) (lf 99516071190675) (lf 99516071190675)) (node (lf 855784546461073558) (lf 1004407182319927344) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777817) (lf 134151425392676) (lf 1777817) (lf 1777817)) (lf 139104664527069)) (node (node (lf 88521357598865) (lf 113261777895476) (lf 88521357598865) (lf 88521357598865)) (node (lf 140200551866551) (lf 7010528434717234380808) (lf 140200551866551) (lf 140200551866551)) (lf 1925351) (lf 3227973))) (node (node (node (lf 11208302727) (lf 918841536031588368) (lf 11208302727) (lf 11208302727)) (node (lf 12550758539) (lf 9371783751342576058408) (lf 12550758539) (lf 12550758539)) (node (lf 12249124504285601153092) (lf 134149814779916) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 139104127590605)) (node (node (lf 10671497359) (lf 1080971124227833896) (lf 10671497359) (lf 10671497359)) (node (lf 132504104607889) (lf 116008409301012) (lf 132504104607889) (lf 132504104607889)) (node (lf 134704470204565) (lf 129753110380600) (lf 134704470204565) (lf 134704470204565)) (lf 16980549845)) (node (node (lf 10268893331) (lf 86871619387416) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 1062965523690389572) (lf 1531963) (lf 1531963)) (node (lf 1827019) (lf 9002803834970951778346) (lf 1827019) (lf 1827019)) (lf 1148555359906676926)) (node (node (lf 319523) (lf 105565599039546) (lf 319523) (lf 319523)) (node (lf 12953567408) (lf 129751499767816) (lf 12953567408) (lf 12953567408)) (lf 7852564549) (lf 3457359))) (node (node (node (lf 110511187370119) (lf 1144021517937393688) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315267597) (lf 7600923349557583544374) (lf 7315267597) (lf 7315267597)) (node (lf 130306960629901) (lf 738671706507608084) (lf 130306960629901) (lf 130306960629901)) (lf 140203907735759)) (node (node (lf 1225005488064806920) (lf 918841539252813888) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 8929061900174174208146) (lf 129757338665068) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038938879508502) (lf 6494001601647080685604) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114783987)) (node (node (lf 10330573028832560971784) (lf 9297969744653746339864) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 532539) (lf 630578718380752904) (lf 532539) (lf 532539)) (node (lf 8389369933) (lf 1062946276330897456) (lf 8389369933) (lf 8389369933)) (lf 3178773)) (node (node (lf 1026919682161262724) (lf 139650862661696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747322053) (lf 882793497290637324) (lf 117111747322053) (lf 117111747322053)) (lf 16577798375) (lf 3473761)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 138553498501216) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 765688906225369100) (lf 1646665) (lf 1646665)) (lf 15638241449)) (node (node (lf 10403029131) (lf 15033983072) (lf 10403029131) (lf 10403029131)) (node (lf 16040419471) (lf 14966390792) (lf 16040419471) (lf 16040419471)) (node (lf 15101190289) (lf 1044925284241702948) (lf 15101190289) (lf 15101190289)) (lf 132507192107241)) (node (node (lf 10403094675) (lf 1135039060579942512) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 1071979318001647654) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 97867541135396) (lf 6510288969) (lf 6510288969)) (lf 16980599019)) (node (node (lf 10551960982613777399830) (lf 112161460944936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691405495) (lf 738665109437841416) (lf 106115691405495) (lf 106115691405495)) (node (lf 193520556818524) (lf 129755123646526) (lf 193520556818524) (lf 193520556818524)) (lf 3424567))) (node (node (node (lf 10000375941) (lf 107213658325027) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289447) (lf 9371783745845017919518) (lf 128104984289447) (lf 128104984289447)) (node (lf 15638012041) (lf 1062926485121597452) (lf 15638012041) (lf 15638012041)) (lf 9224444023324234301610)) (node (node (lf 112159850864778) (lf 900827138461597726) (lf 112159850864778) (lf 112159850864778)) (node (lf 35737416572945) (lf 1098994316951322636) (lf 35737416572945) (lf 35737416572945)) (node (lf 1080987069697294480) (lf 1098971778305130538) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 9224480056519836713138)) (node (node (lf 117108257235077) (lf 138548129792016) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220062870) (lf 1062972119417978928) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 680011) (lf 7010555472807673069606) (lf 680011) (lf 680011)) (lf 139105000063196)) (node (node (lf 123705863954577) (lf 138550545711156) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819292319) (lf 792708304966385672) (lf 12819292319) (lf 12819292319)) (lf 1990891) (lf 3375433))) (node (node (node (lf 7305658333200028598407) (lf 10939990040) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 401451) (lf 9298059825442386935848) (lf 401451) (lf 401451)) (node (lf 12249124504285601103884) (lf 6493992582353198022670) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 1135039063399416012)) (node (node (lf 13892706443) (lf 878307492533633076) (lf 13892706443) (lf 13892706443)) (node (lf 92487031301390908245950482) (lf 122606553661476) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9002984002601856041108) (lf 1062953976402378814) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443416757)) (node (node (lf 10671546515) (lf 102264782405656) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276715) (lf 1071984269629177960) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056403) (lf 7231979454286396899370) (lf 2056403) (lf 2056403)) (lf 3195139)) (node (node (lf 1368227) (lf 116560715481146) (lf 1368227) (lf 1368227)) (node (lf 12953452704) (lf 78074720927756) (lf 12953452704) (lf 12953452704)) (lf 15638241445) (lf 3424597))) (node (node (node (lf 92919001325701) (lf 12080930868) (lf 92919001325701) (lf 92919001325701)) (node (lf 892941) (lf 9298059833138968330294) (lf 892941) (lf 892941)) (node (lf 12322920488879339946054) (lf 93468420816916) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 17114718443)) (node (node (lf 9731956877) (lf 1135014321366990912) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579237) (lf 1826976) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023641) (lf 91270471270436) (lf 2023641) (lf 2023641)) (lf 16577781943)) (node (node (lf 972865490711134356) (lf 8855355973274968883224) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1024059) (lf 8781289765007005958152) (lf 1024059) (lf 1024059)) (node (lf 14832804045) (lf 104465416306736) (lf 14832804045) (lf 14832804045)) (lf 3408153)) (node (node (lf 12282306727) (lf 123158724870216) (lf 12282306727) (lf 12282306727)) (node (lf 125908377247941) (lf 1098966279404814348) (lf 125908377247941) (lf 125908377247941)) (lf 16040911047) (lf 3195235))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 15503646887) (lf 131955086458956) (lf 15503646887) (lf 15503646887)) (node (lf 8412670170696942895236) (lf 738667308461096972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1908841)) (node (node (lf 110512261177481) (lf 13087752250) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819243175) (lf 9371873833230728282170) (lf 12819243175) (lf 12819243175)) (node (lf 16040714443) (lf 801722101290909716) (lf 16040714443) (lf 16040714443)) (lf 17114718415)) (node (node (lf 9731940489) (lf 1080973874818842696) (lf 9731940489) (lf 9731940489)) (node (lf 64324987412501) (lf 122606552809508) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827015) (lf 8560054952304818077732) (lf 1827015) (lf 1827015)) (lf 135256306680024)) (node (node (lf 2080595987) (lf 102265185058846) (lf 2080595987) (lf 2080595987)) (node (lf 1564735) (lf 765699906710355976) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 9003074054247129382960) (lf 778319) (lf 778319)) (lf 3359007))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 6641584558137745408030) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101532535098123534344) (lf 9002776796880513089548) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 15638012073)) (node (node (lf 11476885643) (lf 16912449603) (lf 11476885643) (lf 11476885643)) (node (lf 1071953479747289230) (lf 950349690724188172) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 16175079629) (lf 792724804620124198) (lf 16175079629) (lf 16175079629)) (lf 16175177961)) (node (node (lf 1220629) (lf 86871082516496) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1044957720505810986) (lf 1499191) (lf 1499191)) (node (lf 1777877) (lf 8707718976887310499876) (lf 1777877) (lf 1777877)) (lf 16846315707)) (node (node (lf 105014166282395) (lf 138549740404776) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691372703) (lf 6494001586253917896712) (lf 106115691372703) (lf 106115691372703)) (node (lf 942183) (lf 130857453863016) (lf 942183) (lf 942183)) (lf 3375425))) (node (node (node (lf 13221798021) (lf 878288798419763216) (lf 13221798021) (lf 13221798021)) (node (lf 792726454291169416) (lf 7600869298665473605672) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15772262603) (lf 107761535320076) (lf 15772262603) (lf 15772262603)) (lf 8389501005)) (node (node (lf 43432789794827) (lf 1134996726899245086) (lf 43432789794827) (lf 43432789794827)) (node (lf 11879653521) (lf 1004392886386851854) (lf 11879653521) (lf 11879653521)) (node (lf 1990867) (lf 1044931881311469616) (lf 1990867) (lf 1990867)) (lf 13724936101521842143284)) (node (node (lf 954862087250813074) (lf 9297969740255699828752) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953558569) (lf 122608297689144) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007643) (lf 11140530214) (lf 1007643) (lf 1007643)) (lf 14093884496544902398014)) (node (node (lf 123708011454609) (lf 112162400469046) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581121) (lf 1062924286098341896) (lf 1581121) (lf 1581121)) (lf 8929278100447367282850) (lf 3375437))) (node (node (node (lf 40134926016521) (lf 878307490654584856) (lf 40134926016521) (lf 40134926016521)) (node (lf 892971) (lf 8855337974269622157364) (lf 892971) (lf 892971)) (node (lf 15906480325) (lf 855761998687174670) (lf 15906480325) (lf 15906480325)) (lf 69826438324303)) (node (node (lf 1187857) (lf 954870335600754742) (lf 1187857) (lf 1187857)) (node (lf 102816485367955) (lf 14161281080) (lf 102816485367955) (lf 102816485367955)) (node (lf 729111) (lf 13154648132) (lf 729111) (lf 729111)) (lf 2023543)) (node (node (lf 6715326495144419672198) (lf 123155503644696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855786745484361882) (lf 15973638254) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9224371956932425629850) (lf 129753781469226) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211529)) (node (node (lf 99517145063557) (lf 109964048269376) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 81373255860236) (lf 1663171) (lf 1663171)) (lf 16443547813) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 131955220676686) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302181895) (lf 8707601870102859120652) (lf 5302181895) (lf 5302181895)) (lf 13282128667113555558440)) (node (node (lf 7379454313395251101828) (lf 13423370312) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040583345) (lf 1004392885984198664) (lf 16040583345) (lf 16040583345)) (node (lf 15101190349) (lf 1098959680723943444) (lf 15101190349) (lf 15101190349)) (lf 62129856946225)) (node (node (lf 97317584773257) (lf 1135019269370642508) (lf 97317584773257) (lf 97317584773257)) (node (lf 64325255864341) (lf 1071979317867429924) (lf 64325255864341) (lf 64325255864341)) (node (lf 1630359) (lf 7010555471708161441828) (lf 1630359) (lf 1630359)) (lf 8523849851)) (node (node (lf 10671579275) (lf 131951999451166) (lf 10671579275) (lf 10671579275)) (node (lf 35738356211743) (lf 1044923083607834632) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827023) (lf 134152364916786) (lf 1827023) (lf 1827023)) (lf 3490079))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 57728186064937) (lf 9297969747952281223198) (lf 57728186064937) (lf 57728186064937)) (node (lf 13490512009) (lf 7231916387398939181068) (lf 13490512009) (lf 13490512009)) (lf 15906726091)) (node (node (lf 5167521805) (lf 878294296917508126) (lf 5167521805) (lf 5167521805)) (node (lf 1450033) (lf 1004399483322499084) (lf 1450033) (lf 1450033)) (node (lf 15101141137) (lf 11141382182) (lf 15101141137) (lf 15101141137)) (lf 1085498367919587504)) (node (node (lf 83418980840614172431630340) (lf 102264245534736) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 116010288349232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272217) (lf 127554355527716) (lf 15101272217) (lf 15101272217)) (lf 8389566573)) (node (node (lf 8191210140627843104910) (lf 105565196386356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200686117023) (lf 91268592222216) (lf 140200686117023) (lf 140200686117023)) (lf 1990885) (lf 3547567))) (node (node (node (lf 2617368583) (lf 878304191582781456) (lf 2617368583) (lf 2617368583)) (node (lf 1044931881915957384) (lf 7600878305864728363048) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8634004080183119200394) (lf 9003074034455920082956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104396091621)) (node (node (lf 9731956875) (lf 878307491728326696) (lf 9731956875) (lf 9731956875)) (node (lf 16174686353) (lf 14966439950) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400632900) (lf 11946688562) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664576213)) (node (node (lf 2080579607) (lf 9297996761853464100880) (lf 2080579607) (lf 2080579607)) (node (lf 35737953542169) (lf 1826872) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 7231916403891613597738) (lf 1810635) (lf 1810635)) (lf 140204578824383)) (node (node (lf 1008911880453079184) (lf 131953610063926) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1441187619047669808) (lf 107761266884616) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7047258149) (lf 3359055))) (node (node (node (lf 84122371432583) (lf 1008913529116033048) (lf 84122371432583) (lf 84122371432583)) (node (lf 7315267621) (lf 7600896327959819272246) (lf 7315267621) (lf 7315267621)) (node (lf 15906480269) (lf 1071944682177413140) (lf 15906480269) (lf 15906480269)) (lf 16175194347)) (node (node (lf 26939175837705) (lf 918841538850160698) (lf 26939175837705) (lf 26939175837705)) (node (lf 6863008549520194945170) (lf 116011631378500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 974919) (lf 15839002732) (lf 974919) (lf 974919)) (lf 2089207)) (node (node (lf 10330573011789929414664) (lf 7084261376612771282968) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126002723126591642) (lf 6051162634893771505672) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389402717) (lf 97868346441776) (lf 8389402717) (lf 8389402717)) (lf 3211535)) (node (node (lf 1026919682362613922) (lf 123158187999296) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 97926681079912863791333380) (lf 792721504743063564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047274535) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3195253) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 138552693194836) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503843527) (lf 91268860657676) (lf 15503843527) (lf 15503843527)) (lf 128108608430249)) (node (node (lf 1006739467) (lf 14228414548) (lf 1006739467) (lf 1006739467)) (node (lf 16040419495) (lf 122604673761288) (lf 16040419495) (lf 16040419495)) (node (lf 16174932169) (lf 792723705108496420) (lf 16174932169) (lf 16174932169)) (lf 1657386792662171696)) (node (node (lf 6493974569610265067656) (lf 1080987068958376032) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 99517816152213) (lf 122606687027238) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 96768029491236) (lf 6510288981) (lf 6510288981)) (lf 8523833403)) (node (node (lf 837756402512576650) (lf 102265856147496) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705591) (lf 6125057697579801018376) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457348696) (lf 15838576696) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326247))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 8855256897381701435422) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906181) (lf 9002803818478277361676) (lf 128107668906181) (lf 128107668906181)) (lf 16040943787)) (node (node (lf 79174300680324) (lf 878304192522305566) (lf 79174300680324) (lf 79174300680324)) (node (lf 4362477585) (lf 950367282910494732) (lf 4362477585) (lf 4362477585)) (node (lf 1008919579920498832) (lf 882798996190953514) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 16443662515)) (node (node (lf 117108257235091) (lf 116557896908816) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161190) (lf 950367285326413872) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 8560054953404329705510) (lf 761931) (lf 761931)) (lf 1139548161054703836)) (node (node (lf 106113677910169) (lf 116560312827956) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325087) (lf 8560054936911655288840) (lf 12819325087) (lf 12819325087)) (lf 1990887) (lf 3260741))) (node (node (node (lf 13355786375) (lf 1008913528579162128) (lf 13355786375) (lf 13355786375)) (node (lf 15772115115) (lf 7379562412976084877352) (lf 15772115115) (lf 15772115115)) (node (lf 12249052438445024641036) (lf 792721504877281294) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 9298240007368016167116)) (node (node (lf 113810124972175) (lf 1135014319756378152) (lf 113810124972175) (lf 113810124972175)) (node (lf 1080969475564830864) (lf 1062965520469164052) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 9003002018649834406084) (lf 134151156957240) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980549813)) (node (node (lf 10671562903) (lf 92369177608216) (lf 10671562903) (lf 10671562903)) (node (lf 4228341803) (lf 1098994320709419076) (lf 4228341803) (lf 4228341803)) (node (lf 2056415) (lf 96768432144426) (lf 2056415) (lf 2056415)) (lf 1148553160883421374)) (node (node (lf 352291) (lf 109963645616186) (lf 352291) (lf 352291)) (node (lf 12953567392) (lf 130851011411976) (lf 12953567392) (lf 12953567392)) (lf 15906709733) (lf 3539279))) (node (node (node (lf 110512261111943) (lf 13087522846) (lf 110512261111943) (lf 110512261111943)) (node (lf 303117) (lf 8855301946572114755638) (lf 303117) (lf 303117)) (node (lf 8707854107422429315212) (lf 9002749779680795328532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114734831)) (node (node (lf 1225005488064790536) (lf 954870336271843392) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 8929061901273685835922) (lf 130856850292846) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777875) (lf 747687701855387684) (lf 1777875) (lf 1777875)) (lf 16577880247)) (node (node (lf 88520954929301) (lf 7379535382582227583000) (lf 88520954929301) (lf 88520954929301)) (node (lf 8389140539) (lf 8707493781512778776584) (lf 8389140539) (lf 8389140539)) (node (lf 15101305045) (lf 1071953475719856176) (lf 15101305045) (lf 15101305045)) (lf 3277077)) (node (node (lf 1368103) (lf 112163608428616) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 1044923083876270092) (lf 125907840344261) (lf 125907840344261)) (lf 15638257863) (lf 3490145)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 139653010145376) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 7010528436916257636364) (lf 57729259970569) (lf 57729259970569)) (lf 128108474212521)) (node (node (lf 11476770955) (lf 16107462768) (lf 11476770955) (lf 11476770955)) (node (lf 16040583335) (lf 1004380791624548364) (lf 16040583335) (lf 16040583335)) (node (lf 16174932113) (lf 1062939682751217700) (lf 16174932113) (lf 16174932113)) (lf 16175194349)) (node (node (lf 12013707411) (lf 1144046259834699888) (lf 12013707411) (lf 12013707411)) (node (lf 99517749035156) (lf 14966636582) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510288921) (lf 1044925280483213348) (lf 6510288921) (lf 6510288921)) (lf 16980598971)) (node (node (lf 10551960982613777399822) (lf 113260972589096) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575611) (lf 8560027915313891016712) (lf 12953575611) (lf 12953575611)) (node (lf 193520556818520) (lf 130854635290686) (lf 193520556818520) (lf 193520556818520)) (lf 3506487))) (node (node (node (lf 11074117765) (lf 138551552344099) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402121) (lf 7600923336363444011038) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 9395699724) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1941613)) (node (node (lf 112159649513604) (lf 918841536971112478) (lf 112159649513604) (lf 112159649513604)) (node (lf 62126769446953) (lf 14161117196) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069563076752) (lf 11409817642) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 2007157)) (node (node (lf 117110136316053) (lf 139647641436176) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653868811560468630) (lf 1098994319367241776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007699) (lf 8560081975002093977638) (lf 1007699) (lf 1007699)) (lf 1139548161054703836)) (node (node (lf 123708011454623) (lf 139650057355316) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325175) (lf 8560081958509419560968) (lf 17114325175) (lf 17114325175)) (lf 1925315) (lf 3408201))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1122313) (lf 1122313)) (node (lf 3288686605) (lf 6863008549512073887796) (lf 3288686605) (lf 3288686605)) (node (lf 15906480331) (lf 90169483231246) (lf 15906480331) (lf 15906480331)) (lf 1135037413930598604)) (node (node (lf 10671480967) (lf 1144021519816441908) (lf 10671480967) (lf 10671480967)) (node (lf 92487031319405306755432466) (lf 122606687879206) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9003002017000365523092) (lf 1071961175657136190) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664461493)) (node (node (lf 12282159251) (lf 105563317338136) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 15571083368) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728667) (lf 8560145027595900534826) (lf 1728667) (lf 1728667)) (lf 3293443)) (node (node (lf 1400995) (lf 123157785346106) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 720657313635139596) (lf 1597507) (lf 1597507)) (lf 16443613413) (lf 3473749))) (node (node (node (lf 110511187370117) (lf 13087703092) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879669927) (lf 9298077847537477845046) (lf 11879669927) (lf 11879669927)) (node (lf 12322848423038629232654) (lf 6567833605142233874452) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 16040943823)) (node (node (lf 9731956873) (lf 1144021520621748288) (lf 9731956873) (lf 9731956873)) (node (lf 31339638579221) (lf 1004393987374891044) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777815) (lf 6494019616045590200356) (lf 1777815) (lf 1777815)) (lf 16577896681)) (node (node (lf 972861642219094152) (lf 9298077831044803428376) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 532533) (lf 78074452492296) (lf 532533) (lf 532533)) (node (lf 16980353237) (lf 8707746005082144538672) (lf 16980353237) (lf 16980353237)) (lf 3424537)) (node (node (lf 11342766215) (lf 131954818023496) (lf 11342766215) (lf 11342766215)) (node (lf 117111747289221) (lf 10738565132) (lf 117111747289221) (lf 117111747289221)) (lf 16040911015) (lf 3309923))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 138552156323916) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670172895966150788) (lf 7010501415318493364236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129453998121)) (node (node (lf 110512261243017) (lf 12886237248) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879637135) (lf 950336496316022792) (lf 11879637135) (lf 11879637135)) (node (lf 16040714383) (lf 9002812830075578630164) (lf 16040714383) (lf 16040714383)) (lf 9372026984762366017742)) (node (node (lf 97317584773261) (lf 1135017070347386952) (lf 97317584773261) (lf 97317584773261)) (node (lf 3825639461) (lf 1044957720103157796) (lf 3825639461) (lf 3825639461)) (node (lf 2023647) (lf 8707628904894762926116) (lf 2023647) (lf 2023647)) (lf 16510681304)) (node (node (lf 2080595979) (lf 105563719991326) (lf 2080595979) (lf 2080595979)) (node (lf 35738356244535) (lf 792721504474628104) (lf 35738356244535) (lf 35738356244535)) (node (lf 1040479) (lf 129754184122416) (lf 1040479) (lf 1040479)) (lf 3408159))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 6715371534432717832222) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532535098123517960) (lf 93467883945996) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 8855486620552901755048)) (node (node (lf 13624500363) (lf 16913031292) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176731369614) (lf 1004392886252634124) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 15101173905) (lf 91270202982438) (lf 15101173905) (lf 15101173905)) (lf 132507057856689)) (node (node (lf 46730922074131) (lf 92368640737296) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638441930803) (lf 14161362986) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564368537) (lf 104464611000356) (lf 14564368537) (lf 14564368537)) (lf 16846250171)) (node (node (lf 105014166282383) (lf 139649252048936) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200686117047) (lf 747672308692598792) (lf 140200686117047) (lf 140200686117047)) (node (lf 106994141370981130044981282) (lf 130857722298476) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 878294295977984016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044931881915957412) (lf 8264952085320225423400) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13758980235) (lf 8707908114877520871436) (lf 13758980235) (lf 13758980235)) (lf 139104396091627)) (node (node (lf 43432789794823) (lf 1135014319085289502) (lf 43432789794823) (lf 43432789794823)) (node (lf 16174686377) (lf 950356287928270862) (lf 16174686377) (lf 16174686377)) (node (lf 1728659) (lf 1062946279820984368) (lf 1728659) (lf 1728659)) (lf 16980549875)) (node (node (lf 954862087049461892) (lf 7084369458605781860368) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558553) (lf 127558314950712) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608356753915930) (lf 8707908129171172032550) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884496544365527102)) (node (node (lf 864779649745617040) (lf 113261912113206) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4362592313) (lf 9127264264) (lf 4362592313) (lf 4362592313)) (lf 7315726437) (lf 3391821))) (node (node (node (lf 40134926082057) (lf 900827138058944536) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315218445) (lf 9298086853637220974644) (lf 7315218445) (lf 7315218445)) (node (lf 13758931085) (lf 129751902421006) (lf 13758931085) (lf 13758931085)) (lf 69826438291535)) (node (node (lf 9346855575561) (lf 1008913531129298998) (lf 9346855575561) (lf 9346855575561)) (node (lf 133603213615283) (lf 14966587448) (lf 133603213615283) (lf 133603213615283)) (node (lf 680007) (lf 1062977066146562152) (lf 680007) (lf 680007)) (lf 8523800691)) (node (node (lf 1253401) (lf 131951596797976) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078634) (lf 15973736558) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810525) (lf 801737494453698608) (lf 1810525) (lf 1810525)) (lf 3293449)) (node (node (lf 125906229469349) (lf 112163071557696) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 738678309214519308) (lf 1613893) (lf 1613893)) (lf 15369543845) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 138552290541646) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181639) (lf 90169349013516) (lf 13893181639) (lf 13893181639)) (lf 16175145191)) (node (node (lf 7379454317793297612932) (lf 13691805772) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040468623) (lf 1004396184519131144) (lf 16040468623) (lf 16040468623)) (node (lf 16174932173) (lf 9932570644) (lf 16174932173) (lf 16174932173)) (lf 62129856913457)) (node (node (lf 10805715081) (lf 1144026468625399884) (lf 10805715081) (lf 10805715081)) (node (lf 3557072917) (lf 14161313828) (lf 3557072917) (lf 3557072917)) (node (lf 2023575) (lf 7231916400593078714404) (lf 2023575) (lf 2023575)) (lf 8389615675)) (node (node (lf 12550660251) (lf 138549069316126) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956087) (lf 1062937482117349384) (lf 69823350956087) (lf 69823350956087)) (node (lf 2089183) (lf 12751192120) (lf 2089183) (lf 2089183)) (lf 3522847))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128457) (lf 6863008537417445982238) (lf 57727649128457) (lf 57727649128457)) (node (lf 14564270277) (lf 8560081960708442816524) (lf 14564270277) (lf 14564270277)) (lf 15906726059)) (node (node (lf 9887797105876965343236) (lf 878300893987373086) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4362477609) (lf 950357387305697292) (lf 4362477609) (lf 4362477609)) (node (lf 16174882961) (lf 792727003643379754) (lf 16174882961) (lf 16174882961)) (lf 7852679219)) (node (node (lf 10182981059645083369476) (lf 105562780467216) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104703966975552176150) (lf 122607358115888) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777865) (lf 129753378816036) (lf 1777865) (lf 1777865)) (lf 14020088513050675347548)) (node (node (lf 8191210140627843072142) (lf 109963242962996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325111) (lf 6494019600652427411464) (lf 12819325111) (lf 12819325111)) (lf 1876163) (lf 3178821))) (node (node (node (lf 9597689991) (lf 878307490117713936) (lf 9597689991) (lf 9597689991)) (node (lf 1044931881915941000) (lf 9371765736944066543656) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1679437) (lf 129751768203276) (lf 1679437) (lf 1679437)) (lf 132507057823949)) (node (node (lf 87420906365063) (lf 900827139132686376) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751733905) (lf 116009215361044) (lf 106114751733905) (lf 106114751733905)) (node (lf 102762089264516544363790356) (lf 104464342564920) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664576181)) (node (node (lf 3691192343) (lf 7379562399781945344016) (lf 3691192343) (lf 3691192343)) (node (lf 31339638497305) (lf 1062972120357503038) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056413) (lf 8560081977201117233194) (lf 2056413) (lf 2056413)) (lf 1148555360443678942)) (node (node (lf 8265006124671624741008) (lf 138550679928886) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691323553) (lf 8707908112678497615880) (lf 106115691323553) (lf 106115691323553)) (lf 7852630117) (lf 3408207))) (node (node (node (lf 92918464454791) (lf 1080971123154092056) (lf 92918464454791) (lf 92918464454791)) (node (lf 401421) (lf 8855274924974350483510) (lf 401421) (lf 401421)) (node (lf 130306960629957) (lf 10738630676) (lf 130306960629957) (lf 130306960629957)) (lf 140203907735783)) (node (node (lf 1224988445433233416) (lf 1135014320964337722) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8929061901273753084066) (lf 127557510103144) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 581655) (lf 15973220462) (lf 581655) (lf 581655)) (lf 2023655)) (node (node (lf 10330573028832560988180) (lf 6641584554839210524696) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9224227823600260169882) (lf 6272523563778688778248) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820749) (lf 855780690384846896) (lf 6241820749) (lf 6241820749)) (lf 3375377)) (node (node (lf 1026913085091496068) (lf 131954281152576) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115941660810297348) (lf 87970325921804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449927719) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3277173) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 139652204838996) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893165191) (lf 6494019602851450667020) (lf 13893165191) (lf 13893165191)) (lf 16175145189)) (node (node (lf 2885787659) (lf 14227767363) (lf 2885787659) (lf 2885787659)) (node (lf 12819193999) (lf 1062965519663857672) (lf 12819193999) (lf 12819193999)) (node (lf 13893181585) (lf 90170691354660) (lf 13893181585) (lf 13893181585)) (lf 1657386792662138928)) (node (node (lf 3422724115) (lf 1135030264486920288) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573477) (lf 1044957720237375526) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385289) (lf 801730897383931940) (lf 5973385289) (lf 5973385289)) (lf 17114833147)) (node (node (lf 1302559) (lf 105564391079976) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 6272631650169745866760) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348696) (lf 107764890763326) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162419))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 9371765731446508404766) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 96766418878476) (lf 128106595131529) (lf 128106595131529)) (lf 16846250155)) (node (node (lf 918813498284261508) (lf 864780749256523806) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7583834161) (lf 1062965519932293132) (lf 7583834161) (lf 7583834161)) (node (lf 1080977173958426768) (lf 1044928582776586282) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 16577880243)) (node (node (lf 117110136283283) (lf 123154966773776) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220161174) (lf 1044957720908464176) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007709) (lf 93469628776486) (lf 1007709) (lf 1007709)) (lf 139105000128748)) (node (node (lf 123705863954585) (lf 123157382692916) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325179) (lf 8707628889501600137224) (lf 17114325179) (lf 17114325179)) (lf 1892547) (lf 3293509))) (node (node (node (lf 11208417415) (lf 1135014318145765392) (lf 11208417415) (lf 11208417415)) (node (lf 15771984011) (lf 9298023796645367906344) (lf 15771984011) (lf 15771984011)) (node (lf 12249124496039062568972) (lf 1071944681774759950) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1135039063399416036)) (node (node (lf 13892722831) (lf 1144021519011135528) (lf 13892722831) (lf 13892722831)) (node (lf 1466419) (lf 14161182740) (lf 1466419) (lf 1466419)) (node (lf 8117540287063797563540) (lf 1310776) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443547861)) (node (node (lf 10268893319) (lf 98966247473176) (lf 10268893319) (lf 10268893319)) (node (lf 3959840811) (lf 14161576004) (lf 3959840811) (lf 3959840811)) (node (lf 1826971) (lf 1062942977796014122) (lf 1826971) (lf 1826971)) (lf 9408965512754617893054)) (node (node (lf 417827) (lf 112162668904506) (lf 417827) (lf 417827)) (node (lf 106115624206496) (lf 720654015100207116) (lf 106115624206496) (lf 106115624206496)) (lf 16443580645) (lf 3375445))) (node (node (node (lf 84122371432581) (lf 11275624488) (lf 84122371432581) (lf 84122371432581)) (node (lf 892965) (lf 9298023804341949300790) (lf 892965) (lf 892965)) (node (lf 61028197556239) (lf 90169885884436) (lf 61028197556239) (lf 61028197556239)) (lf 16175194319)) (node (node (lf 88520417992845) (lf 1008913531800387648) (lf 88520417992845) (lf 88520417992845)) (node (lf 1482805) (lf 134154579869812) (lf 1482805) (lf 1482805)) (node (lf 1827033) (lf 8560036937906308562980) (lf 1827033) (lf 1827033)) (lf 17114783975)) (node (node (lf 88520954912905) (lf 7379562404179991855128) (lf 88520954912905) (lf 88520954912905)) (node (lf 483381) (lf 76974940848136) (lf 483381) (lf 483381)) (node (lf 15101305037) (lf 11811618864) (lf 15101305037) (lf 15101305037)) (lf 3293461)) (node (node (lf 10847144904496058220550) (lf 113263120072776) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713432342661) (lf 1062937482385784844) (lf 112713432342661) (lf 112713432342661)) (lf 15638257831) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 31339370061861) (lf 138554572243056) (lf 31339370061861) (lf 31339370061861)) (node (lf 12101532535098123534404) (lf 7231889365801174908940) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 16175145161)) (node (node (lf 13624254603) (lf 16107724912) (lf 13624254603) (lf 13624254603)) (node (lf 16040386703) (lf 950340894631034892) (lf 16040386703) (lf 16040386703)) (node (lf 15101173961) (lf 1098968479770247204) (lf 15101173961) (lf 15101173961)) (lf 132507192107185)) (node (node (lf 10403111059) (lf 1144052856904466556) (lf 10403111059) (lf 10403111059)) (node (lf 134152566751396) (lf 1004399485335765034) (lf 134152566751396) (lf 134152566751396)) (node (lf 5973286937) (lf 1062939679261130788) (lf 5973286937) (lf 5973286937)) (lf 17114816755)) (node (node (lf 10551960982613777367054) (lf 116559507521576) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691405471) (lf 8707601867903835865096) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101304993) (lf 129755526299716) (lf 15101304993) (lf 15101304993)) (lf 3522871))) (node (node (node (lf 13221601413) (lf 878285499884830736) (lf 13221601413) (lf 13221601413)) (node (lf 97318121808009) (lf 8855301933377975222302) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 8707718963693170966540) (lf 1663051) (lf 1663051)) (lf 68727060930637)) (node (node (lf 112159850864772) (lf 954870333990141982) (lf 112159850864772) (lf 112159850864772)) (node (lf 62125695639569) (lf 14966423564) (lf 62125695639569) (lf 62125695639569)) (node (lf 696403) (lf 96767761121328) (lf 696403) (lf 696403)) (lf 68727329169461)) (node (node (lf 117110136283269) (lf 9297870661063897497616) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558581) (lf 14161412144) (lf 35737953558581) (lf 35737953558581)) (node (lf 679963) (lf 96768163708966) (lf 679963) (lf 679963)) (lf 139104597410012)) (node (node (lf 106113677861009) (lf 102266795671606) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200551833759) (lf 8707655911099364409352) (lf 140200551833759) (lf 140200551833759)) (lf 1925283) (lf 3424585))) (node (node (node (lf 40133852209157) (lf 878294296514854936) (lf 40133852209157) (lf 40133852209157)) (node (lf 7315267627) (lf 9297978767246163886132) (lf 7315267627) (lf 7315267627)) (node (lf 13758980237) (lf 7010510423617259749390) (lf 13758980237) (lf 13758980237)) (lf 1135039063399366860)) (node (node (lf 13892706439) (lf 878307492667850806) (lf 13892706439) (lf 13892706439)) (node (lf 102816619602099) (lf 122606956314666) (lf 102816619602099) (lf 102816619602099)) (node (lf 729171) (lf 12751994942) (lf 729171) (lf 729171)) (lf 139104664330421)) (node (node (lf 10671546503) (lf 109961363914776) (lf 10671546503) (lf 10671546503)) (node (lf 138001528610987) (lf 1099008065611399276) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056395) (lf 107763548586026) (lf 2056395) (lf 2056395)) (lf 3318163)) (node (node (lf 1466531) (lf 131953878499386) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 6272559594774731063308) (lf 565315) (lf 565315)) (lf 15906676933) (lf 3490133))) (node (node (node (lf 110512261111941) (lf 12215148598) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819243179) (lf 7600923351756606799930) (lf 12819243179) (lf 12819243179)) (node (lf 12322920488879339945998) (lf 792714902036152340) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 140203773452495)) (node (node (lf 10805715087) (lf 918844288233209928) (lf 10805715087) (lf 10805715087)) (node (lf 3557187621) (lf 1004396186398179364) (lf 3557187621) (lf 3557187621)) (node (lf 1728711) (lf 6567806592340562624548) (lf 1728711) (lf 1728711)) (lf 135256306680024)) (node (node (lf 972865490711134344) (lf 9298239960631389061144) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389140533) (lf 666607515399782408) (lf 8389140533) (lf 8389140533)) (node (lf 16980353229) (lf 107763951239216) (lf 16980353229) (lf 16980353229)) (lf 3473689)) (node (node (lf 15503532199) (lf 138551887888456) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172896167502018) (lf 6272631652368769122316) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577781927) (lf 3211625))))) (node (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 116562057658446) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 7231862344203410636812) (lf 1630279) (lf 1630279)) (lf 13282160193960349040680)) (node (node (lf 6198790635083801870468) (lf 13087801408) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040468647) (lf 1004379691844468744) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092016033906830) (lf 97866467393556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1974385)) (node (node (lf 10805715085) (lf 1144024269602144328) (lf 10805715085) (lf 10805715085)) (node (lf 3825639445) (lf 1062965521542905892) (lf 3825639445) (lf 3825639445)) (node (lf 1826967) (lf 93469494558756) (lf 1826967) (lf 1826967)) (lf 16376463576)) (node (node (lf 3959676955) (lf 109961766567966) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244511) (lf 87970057486344) (lf 35738356244511) (lf 35738356244511)) (node (lf 778271) (lf 130853695766576) (lf 778271) (lf 778271)) (lf 3440927))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 7084306415907579953182) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 792710503989641228) (lf 128106595147973) (lf 128106595147973)) (lf 16040960235)) (node (node (lf 7453250302387237781643) (lf 17046986878) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176731336846) (lf 950350790235832332) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 16174915729) (lf 1044926383753330726) (lf 16174915729) (lf 16174915729)) (lf 16175177905)) (node (node (lf 46732801155093) (lf 98965710602256) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772796967) (lf 14966669354) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272265) (lf 107763145932836) (lf 15101272265) (lf 15101272265)) (lf 9372081034555501134010)) (node (node (lf 8191075032088930599054) (lf 100067638165556) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 8560036922513145774088) (lf 12953575583) (lf 12953575583)) (lf 1892581) (lf 3506497))) (node (node (node (lf 1006706695) (lf 878300893047848976) (lf 1006706695) (lf 1006706695)) (node (lf 8560081976655523119240) (lf 9371756729744811786280) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15772278987) (lf 127552744914956) (lf 15772278987) (lf 15772278987)) (lf 132507057873101)) (node (node (lf 9961593089371192508422) (lf 1144021518340046878) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12953460881) (lf 1062972117136277518) (lf 12953460881) (lf 12953460881)) (node (lf 1744981) (lf 11812470832) (lf 1744981) (lf 1744981)) (lf 16443662549)) (node (node (lf 954862087250813060) (lf 9297978747454954586128) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772715033) (lf 129756532932664) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827037) (lf 129753513033766) (lf 1827037) (lf 1827037)) (lf 14093884494345342271550)) (node (node (lf 1008894837821472912) (lf 116560447045686) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4362592305) (lf 7231979435594699227144) (lf 4362592305) (lf 4362592305)) (lf 7852597349) (lf 3457357))) (node (node (node (lf 79791760605864921497911300) (lf 918841536568459288) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 401445) (lf 9372080995515052818484) (lf 401445) (lf 401445)) (node (lf 15906611405) (lf 765699907515662356) (lf 15906611405) (lf 15906611405)) (lf 13503521126143666995278)) (node (node (lf 26939175854093) (lf 1135014320695902262) (lf 26939175854093) (lf 26939175854093)) (node (lf 102816619585683) (lf 116011228725310) (lf 102816619585683) (lf 102816619585683)) (node (lf 974931) (lf 15570567272) (lf 974931) (lf 974931)) (lf 8523800631)) (node (node (lf 31337759285257) (lf 138548666662936) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078618) (lf 16376291444) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321749) (lf 7010564485504485965872) (lf 6510321749) (lf 6510321749)) (lf 3326217)) (node (node (lf 125906229436549) (lf 113262583201856) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 747685508469276684) (lf 46734412161093) (lf 46734412161093)) (lf 9003074085041038983332) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 123159530176596) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 6272640659568023879692) (lf 15503794375) (lf 15503794375)) (lf 15638257865)) (node (node (lf 7379454317793767399558) (lf 13826023502) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819194023) (lf 950356287525617672) (lf 12819194023) (lf 12819194023)) (node (lf 13893214353) (lf 747687708834709540) (lf 13893214353) (lf 13893214353)) (lf 62129722695729)) (node (node (lf 11879456905) (lf 1080980471888609364) (lf 11879456905) (lf 11879456905)) (node (lf 7852171301) (lf 14966620196) (lf 7852171301) (lf 7852171301)) (node (lf 9076798002143725928598) (lf 8560081973902582349860) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523833459)) (node (node (lf 12550627475) (lf 98967321215016) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956063) (lf 1071944681372106760) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 1062977062656868408) (lf 1826975) (lf 1826975)) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 7084369466302363254814) (lf 57728185999369) (lf 57728185999369)) (node (lf 15638012101) (lf 8707655913298387664908) (lf 15638012101) (lf 15638012101)) (lf 16846282987)) (node (node (lf 112709673787531) (lf 819744752982736926) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288670225) (lf 116007872430092) (lf 3288670225) (lf 3288670225)) (node (lf 16175079569) (lf 801734202898137130) (lf 16175079569) (lf 16175079569)) (lf 16577896691)) (node (node (lf 10182981059645284720644) (lf 109960827043856) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730989123407757334) (lf 950363986791481392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564270233) (lf 130852890460196) (lf 14564270233) (lf 14564270233)) (lf 139105067245805)) (node (node (lf 8191210140077751713934) (lf 112162266251316) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911309471) (lf 765686707202113544) (lf 105015911309471) (lf 105015911309471)) (lf 1876131) (lf 3195205))) (node (node (node (lf 10134560903) (lf 900827137522073616) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 7084387486198430908456) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 130851279847436) (lf 59928551661581) (lf 59928551661581)) (lf 139104396091597)) (node (node (lf 9731956871) (lf 918841537642201128) (lf 9731956871) (lf 9731956871)) (node (lf 132504104607913) (lf 950356288330924052) (lf 132504104607913) (lf 132504104607913)) (node (lf 102762974726248130400632852) (lf 127554087092280) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980549861)) (node (node (lf 3691241495) (lf 9372080975723843518480) (lf 3691241495) (lf 3691241495)) (node (lf 35737953443865) (lf 14966833214) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810587) (lf 8707655929791062081578) (lf 1810587) (lf 1810587)) (lf 1148555360443547838)) (node (node (lf 1008911880453030032) (lf 139650191573046) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115624206496) (lf 127552476479496) (lf 106115624206496) (lf 106115624206496)) (lf 7315693637) (lf 3440975))) (node (node (node (lf 92919001325703) (lf 1135014318682636312) (lf 92919001325703) (lf 92919001325703)) (node (lf 892977) (lf 9371783759039157452854) (lf 892977) (lf 892977)) (node (lf 130305886822541) (lf 6567779561946705330196) (lf 130305886822541) (lf 130305886822541)) (lf 16175194343)) (node (node (lf 1225005488064806924) (lf 900827140743299136) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 8929043885775664726162) (lf 129756533358700) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974871) (lf 6272640672762163413028) (lf 974871) (lf 974871)) (lf 2023607)) (node (node (lf 10330573028832560988168) (lf 7084306412609045069848) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362559541) (lf 6493884492663606050824) (lf 4362559541) (lf 4362559541)) (node (lf 8389369941) (lf 1044931877552980016) (lf 8389369941) (lf 8389369941)) (lf 3522833)) (node (node (lf 8412526037914533249156) (lf 138551351017536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943859833552900) (lf 855771899526365196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040927463) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3309941) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 131956428636256) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486430125394151096454) (lf 6567806579146423091212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638241481)) (node (node (lf 9597722763) (lf 14228676692) (lf 9597722763) (lf 9597722763)) (node (lf 16040583339) (lf 1071979315988381704) (lf 16040583339) (lf 16040583339)) (node (lf 16175079631) (lf 882795697656070180) (lf 16175079631) (lf 16175079631)) (lf 1657386792527921200)) (node (node (lf 10134659219) (lf 1144037463741677664) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 1062965521677123622) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385241) (lf 9002812838871671652388) (lf 5973385241) (lf 5973385241)) (lf 16980599027)) (node (node (lf 10551960965571011592206) (lf 109962437656616) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216672799) (lf 6493992579054663139336) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348696) (lf 127556100358206) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359031))) (node (node (node (lf 13221568645) (lf 1597475) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824393) (lf 7084387480700872769566) (lf 97318121824393) (lf 97318121824393)) (node (lf 15638143177) (lf 97865930522636) (lf 15638143177) (lf 15638143177)) (lf 15772246187)) (node (node (lf 918813498284261508) (lf 878307491057238046) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7583703057) (lf 1062972117002059788) (lf 7583703057) (lf 7583703057)) (node (lf 1080987069697327248) (lf 1062942981286101034) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 16846315699)) (node (node (lf 99516071190661) (lf 131951059927056) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107986125593821334) (lf 1062965522348212272) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761883) (lf 792724797640802342) (lf 761883) (lf 761883)) (lf 139105000128732)) (node (node (lf 106113677910161) (lf 131953475846196) (lf 106113677910161) (lf 106113677910161)) (node (lf 140200551866527) (lf 93467615510536) (lf 140200551866527) (lf 140200551866527)) (lf 1892515) (lf 3342661))) (node (node (node (lf 13356032135) (lf 1144021517400522768) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 9371810772940340330536) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12249124504285601153036) (lf 10738581518) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1080994218402152652)) (node (node (lf 10671480971) (lf 878301994975412276) (lf 10671480971) (lf 10671480971)) (node (lf 32439284441139) (lf 116009483894820) (lf 32439284441139) (lf 32439284441139)) (node (lf 9003002018649834406036) (lf 1044939577892864062) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443547829)) (node (node (lf 12282175639) (lf 100065759117336) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124557991190806554) (lf 1062977069569114216) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1728715) (lf 11408965674) (lf 1728715) (lf 1728715)) (lf 3162371)) (node (node (lf 1351843) (lf 113262180548666) (lf 1351843) (lf 1351843)) (node (lf 106115624206496) (lf 8707502790911056789516) (lf 106115624206496) (lf 106115624206496)) (lf 15638241477) (lf 3391829))) (node (node (node (lf 92918464454789) (lf 13087604776) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315169293) (lf 9371810780636921724982) (lf 7315169293) (lf 7315169293)) (node (lf 61028197523471) (lf 6494019607249497178132) (lf 61028197523471) (lf 61028197523471)) (lf 140203773485263)) (node (node (lf 97316511015053) (lf 1080971125838446656) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825639475) (lf 1728672) (lf 3825639475) (lf 3825639475)) (node (lf 1777863) (lf 8707610890496253411364) (lf 1777863) (lf 1777863)) (lf 17114783927)) (node (node (lf 720660063086346376) (lf 7822320290746845429784) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8389091381) (lf 720654014831771656) (lf 8389091381) (lf 8389091381)) (node (lf 16980386013) (lf 8707718983484380266544) (lf 16980386013) (lf 16980386013)) (lf 3375385)) (node (node (lf 88859811120682653817520134) (lf 116561655005256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 1071944681640542220) (lf 125908377215173) (lf 125908377215173)) (lf 16577847527) (lf 3539297)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 139654083887216) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101460469257547055112) (lf 8560054939110678544396) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16175145129)) (node (node (lf 10403045515) (lf 16912449571) (lf 10403045515) (lf 10403045515)) (node (lf 855780697633505422) (lf 116009215295500) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 16174915785) (lf 11007164452) (lf 16174915785) (lf 16174915785)) (lf 16175194345)) (node (node (lf 12013756563) (lf 83572547584016) (lf 12013756563) (lf 12013756563)) (node (lf 134152566751380) (lf 122606955462698) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101272277) (lf 1098968476816965668) (lf 15101272277) (lf 15101272277)) (lf 17114816747)) (node (node (lf 86441664369572064459407374) (lf 123156577386536) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200686117051) (lf 90169080578056) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101272225) (lf 130855037943876) (lf 15101272225) (lf 15101272225)) (lf 3391803))) (node (node (node (lf 11074183301) (lf 10939924496) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289445) (lf 9371810767442782191646) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302231115) (lf 104463000387596) (lf 5302231115) (lf 5302231115)) (lf 8389533805)) (node (node (lf 1171471) (lf 1008913529518686238) (lf 1171471) (lf 1171471)) (node (lf 62126769446929) (lf 116009215311886) (lf 62126769446929) (lf 62126769446929)) (node (lf 1745107) (lf 855780696961564720) (lf 1745107) (lf 1745107)) (lf 13724936101522781798452)) (node (node (lf 810731505810817156) (lf 6715371526736136437776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772813353) (lf 14966718512) (lf 31339772813353) (lf 31339772813353)) (node (lf 1007691) (lf 801731996895559718) (lf 1007691) (lf 1007691)) (lf 2089087)) (node (node (lf 123705863905425) (lf 105565330604086) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114325151) (lf 96766150443016) (lf 17114325151) (lf 17114325151)) (lf 1990851) (lf 3457353))) (node (node (node (lf 22541666230281) (lf 878301993096364056) (lf 22541666230281) (lf 22541666230281)) (node (lf 352293) (lf 9371765743541136310324) (lf 352293) (lf 352293)) (node (lf 130305886871749) (lf 93468018163726) (lf 130305886871749) (lf 130305886871749)) (lf 1957999)) (node (node (lf 13892837519) (lf 900827140072210486) (lf 13892837519) (lf 13892837519)) (node (lf 100617462112403) (lf 116010289201200) (lf 100617462112403) (lf 100617462112403)) (node (lf 729159) (lf 1062957274937262148) (lf 729159) (lf 729159)) (lf 134705544077493)) (node (node (lf 12282224791) (lf 112160387203096) (lf 12282224791) (lf 12282224791)) (node (lf 102816351084699) (lf 15839420524) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 8707908131370195288106) (lf 1663131) (lf 1663131)) (lf 3547567)) (node (node (lf 1351717) (lf 138550948364346) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 6493920523659648335884) (lf 1614019) (lf 1614019)) (lf 15906676901) (lf 3359063))) (node (node (node (lf 92919001391241) (lf 13087719478) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879669903) (lf 8855301948771138011194) (lf 11879669903) (lf 11879669903)) (node (lf 12322920488879339913230) (lf 8707655917696434176020) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 17114718439)) (node (node (lf 88520417976457) (lf 954873085252239432) (lf 88520417976457) (lf 88520417976457)) (node (lf 3557187605) (lf 950356289404665892) (lf 3557187605) (lf 3557187605)) (node (lf 2023635) (lf 765702100364902436) (lf 2023635) (lf 2023635)) (lf 16510779624)) (node (node (lf 972865490711117960) (lf 92369580261406) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1024065) (lf 738678308946083848) (lf 1024065) (lf 1024065)) (node (lf 1135030266232471756) (lf 8707908134668730171440) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3490073)) (node (node (lf 127005875314855) (lf 139651399532616) (lf 127005875314855) (lf 127005875314855)) (node (lf 7822338331541218279556) (lf 6493992581253686394892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15503777959) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p30011 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c6e2c7815f031a06ba78cc2c907a13c5e22085629e2b055c198833509f201ac100817b026e008277bc5810ad61c2c77b433386c609ec198c3310a1a0cca6decdbd03313bf637b8efc9e27055c788c52502f13bf62c68efc9cff15342a783669caf163c72b4e29876238a271ac1991c6a0f2a2a3c54f0a8e39fa03ac0811bb501ae03a806b00413c3e16883d88f3f20943cf4f0d897a0f9c2654f0b806202da784c82b0f2d3c1e33c8f029e0b10243efc82b0fbe13c2781c6f10dea170a780c5431cb51ea63d587a89dff20c43e8c80b0fa13bf638a874e9df701840b74ef98af61cda1b2c587072e0d9277bc7431cda165a6e4cdc91d5d3bd62c783b71b69135e09d84d69cb3379c72c430b861605aa72cc3ad06ce0da41748e589de717d43124ef19b4e0082777c7170e6d3bb627584229dd71bbc3804ee98e16396a773c6151dba170a772c2c707a13b8e276816a9dc309fc1b44edf80c205aa76ec6450e321cca76dc5d903d53b662c78ed886cb1c2c1b28daa8b2b14642ca4ed9873a36d274bc57b09ad1fce06881ce8f071e8c3d3882b0fea1e0c3f98e9703313b5e2a785610e75387625f8e1c9dab164c0a587f703321e363d5878c9da70b7437783ad06693b4604086249d9f158439b4ecd861e34623ccc81b0f313b2e3f7877b90361dea764c6ed0dd2170a726c82b1c990d961b28e5a9d8f1c6c39b4ec587660b541b34ec38f461e9c41587f50f061fcc0cc85370b2d38ce71988289d83163c1d98db49d7f163c75ec3b31c613aee2c683ab035215843a74e819d021e0a75cc71f0e3a170a75bc039027e3ad600c80ba9d67130c38e86b89d63174c3124eaf8b1a1c841db87549d5b12fc2bc84d69d5712fc26b43f187e2134a754c14f1ca53a9e2e986549d4b33341e48cbe9d4712fc2694ea18fea1fca74fc11b05d537066e0816c9d3b16341df86730ea502460ae84110a1d023e047800701213a6e2c683bf0e9d3a662bb87369c8318547204e9789c6165a74ac6030e093a4e33c867f0b853a4636486d70b853a3e14983629d1b19cc3a64e8b85ba0d8a744c2dd06cd3a1e334866d0b853a1629881789d070d041954e7b8b0a39ea740c82b0fd539362c28e4c9cff057c0d44e7d8dc61c1273dc5970fd620ac726c7831052393273cc5311c7d39562c48e549cef062c06481a69c9f145c25e8e4e8f3b1eac3ce4e758fe61fd43d34e5f8ace397a739c52d0c3a1c12738c39b07a539be3858dad1cb639b63f58e6b905620a2734c71b1ccf15f432787389ccb1bbc0af8e6385ba0cd2730c5850dce0e343a14e5f824e376272ec16f060e05aa72dc5850dce0e5c3a14e5984a6170a72bc3af02be36d272ac5230ae61682723c5891c8d208e41288229ca7161c1c3818703311f5e3eb8e51904a1eea722c5311c891f6640d87d89bb312f428984cf1bb236b2727c4cf02da1de63eb88250ef139360cc84ef0e85392e1da874e9c931c84375858d073e1d3a723c5291c6d39160d9815302f1390e2f7874c9c831bac2c6860d0b861c7c334874c9c7f055c0bc4e3d818203c271dc4bf0daa18c42e14e398d8a1b3c2e1478b8fea1e2a71bc5770b4138d63c18e3390561e8a718c1531b6938be3758e2d8db238ae29187008f1f15e41f884d48bff019c3c7881d0ec117f62ff85fd0a1d38a63908e278dee1d3a02bc1d90bfe015a712c03901751dfe3fa877e9c47174c32b4e2181ee02ca05ec0a30ac502e605c80090179387e0ee811b062e37e270ec57309ad386e37787b58a5a188c38144718fd21ed2230c46108e2158a70cc039027d385e2f5860a8eeb026c3ba4e1587ba13241f64e138d0e194a6efc5d50c49015e02b82048e0f01046ef46ff8dfe13e43834e118c4e1952707c191031e0082706c39b06c51e562be87368eaf1d5c0024781831e0d9a3acc759000911b62ef865488bf11b422f85628ebf20743ca475d82de1cf63af87808d831b04096875d102d1cd639a854d0e7910161ef84049c17015c28743ef87ba0fbc3608e098f66205640188148cbb075c32e4e07903a1e3a702c1d7008617940f74e038ca63806314862b0ac537fe0eb85e30d6607c400582ee9bfb1cac3614dfb87be010c2f284009bc30f7c02185e508051dd631682568ebb1d743ba48198c5a195a001c1d504320c9c6f0800305b11ec627d83388ed31da440c87b09bf31acc1784df783ae010c2f281ec9beb18dc05282568cbb178c35982f1001607c232cc6590b5219726f9c76d1be320ac3c14def809217ac0fa47bf90161efa6f6c21504122e6a6f5c5890a521682219c09b0165109e21984270a1d37a631886849bcf1c9439185c29bcb36ec0d78de3831600826f0c5eb03ed377e1ef84d10bc21012318c6310c5e158a6eec52f02f5376e297817c9bb31fb46ebc8250fad375621f84529ba711242434dd183822612274c4ef09d21d0a6e7c7210ea1373638d873a9b97163437b87210eaa372614c83689b8f1c8435b82f09b8b2e8c5dc82191775370e0b78dc18f0620ac3bb4dbf8a6205f26dec74306cb1e2c3fa883282ff1be42e1417782fe13ec0bb436386ca15841b14dbb82b206240d74db98c9219442e14db786e2276a6dac18d035136ce28484f91b63021421d4daf871636aa6d6c5810a26159c2cb4dab829e06626d4c5810a36166a2c9c51b0b25369e04c809d0ac5) (ReplayFast.packedGroup 6 0x6340d74fed803204fa3ebc42509971f5c2654fdf8f0e1f3c4094e5b872e3f7c72d4feb89da107a7f4c01101113f9e7988f6f0e6d3f960a6834102dd1f96204847a8c0f181c3f287fc9fc700dc1ff4fe18bb6195240ec4430ac505860b0881c9fbf20cc3c5819c9fbb1c2c3964fdb9cda165a7ecc4cd1bae1fb42cb4fd782b200827eac70b0e853f4e2af84869fa318f43494fcf877e3e727e6c6e31f97180c3814fc98bc210027e3c40908fd3f1638983911b793f0e2a0847a9f83056409045a58e2a1d42002c0050b493efe37b874e9f7b07e41534fbb83f20ce27dcc7570ee13ede31982569f673ecc0b74fb5808617940f84fb38ef61fbc16c4fb19be23ebe3f582d89f5b19c438a874c9f5710fc23c4fa985ba0cc27c9c0d11e351de63bc84cc9f2307e41984ec38a5a188c21d85090e0538ee22d85629bdf198423c4ded8bae0ff26f2c6ef0e050496013812500ce1d643b14dd9868e3e426e8c6bb0e59372e019803709a920ae029850e87f30fe47514825843a333a40fc225197920760ad8020903718f422884790f961f0a363c6c71c75204e2c18f9289a712fc269480b8a62392a402c5811d851e0e2c0878287df17441f748038b1e3792400c5671bb11fee1d68dca8123163c04847f9842637b23fac21b1bdd166e0da8dd08337161c0cd42d98b02166a0eac1d505b10b6e0ea82da83eb07440fa43eb87ba0faa1f6c3dd07d911ee2c1847a899f12f426744cb897a132a2ccc5810b311d0e2c28742833f161c0cf41978b0e065a0cec58703391d162c287448e8316143a047498b0a1d22240c583090111fe2c1847e88f3160c23c447d8b0611f23f1c7f50fc51f9640f87e48eb3207c3ac47e9903e204a3d7c81f0f5d1f1e40587c689e3206c27847e1904a1f823e2c8250f89151641585448f431e8440247e78f4220023dbc7a10f6d1d963f487648ee7200c3b94757903a1d5a2d2c7fb0b491f963fc85a48a8b1f942a247e18fce1512278c7e109e11f8e3f184f09e3b1c4c0c38f1c9f4f17ac0fbc1d103ed16562c085949f4b053c0ccc58703313e8e28d859687e314842bc83f09f43054c0d447478b0a1d1a6d7c5871b5d390e2c68e429eb714c47ad4e9f83ba3a7a718c58f1c6137e60ee8df88cbb0c5432e4dff862a37fa6e7c58d1b9d374e2c58dd29b8f07746e341f183ae07c20f7c1d703dd0ff61ef83fc88070f7c20146b989861ae2090c4c5024107ae0eb81ea83db075c0f641e983ae07a2102c1d9040916862c485a089b712fc26d44d5897e135226cc4bf09b1112e1f1844a87ff0f7c1ff440187be100220bc3e1082d095e0ed8256890f162c24347558b1a1d523a6c58d0e991d462c6875085e3077417842f383ba0bca177c1dd05dd0bae0ee82ea85db07741764f9f82ae36fa0d6c58f0359069e2c781a68353163c0d441ab8b1e06aa3a7c58d0e9d1d4e2c687529e370ebc78d4f9d8e2a3cb277ec3a51df93ace3788eb28eeb076c3ba4df583b637d26ddc58f1b753b9e38086ff1e621ba47734f9b8e3e1c743368e411d221bfa7ccc15f077206be2c781ae9f2f103c2874f9587ce107a7c9c1970a8211ea7c8c14d0b27146c2c0816f1d96164a7c7c51b1b5a1d743fb4f8d8a5a187437e4f8b840618027c4c031010d3e1e086808e9c871bd47214f858b1610342874f838c0a108a73bc58f1ced3e062648b3a8f931fd43e447ab8f56209a728c6bb0dfd37562048dd5083e39443e24f7f8bb218927bec6eb01993b4e0ab8ed29ef7055c0bd4e4b8dd61c0438286c91c8103362c687211c95032606480cd0041165e2c085969ef30b2c0e74f77836a395a789c13b1e253dd625281c49ee7161c0a581989db7075c76d4ef98da23be27b8ce3307953dbe38c87170b851ef640d87bc9ed3192c7b442a18cbe0a827b6c6d31e513dae38a8e669d9f153c7674f698c8a170a7abc7151ead20a6415858510521d0a71bc5891c6d3d5e2c686731ead3a362c68e8c9ecf1c547b2c58d0dd63a327b1c6ef1ec31b4c3804f5f8e2616141c986e70e8539ee73d8f5d89c613846de4f5b8dde1c127acc6d30dfd135e29284d69c4f163c1de8e269eaf0efc3a84f558f961ee2266c4bd09993d4e2c785770a5606d42d044d389a60fc41fb86569ea316242d08f4f895e071271ac5871c693d3640386949e9710242114e978a463a5a7a4c34305760f2a7a3c5310e013d160eb831c9e871c142f9850e8fbb1bac380475b863a1f7418f4005800a1fa43ad4ed58b0e3b5278ac2dd075a3ce40c781911e29135e36e84d69e83052c0b64dab8b0e0e5c6d54e298b1a38a279fc22f173d1f7601f81ec8f571fd43ee476f8f561dba3e5c82b0f953cf638d86d30e6d3cee2f786849e731c6c7444171806202ca0b4c17109c605a275ec589036a3af279bce6b100d3cd62c68f349d2f12fc74b43f1897e0fc23c7c4bf0f1d3cd633987509013202c4044f3389f614343804f318dda183437e4f2f8e360ed4796c58d0dd61d3a6dac3af02be36d2794c7351e521c0274bc6d11d2d36d60c6858f1b6a1fcc0d747978f2e20ac795c7a30795135e25f857b09ad3c8e0a9858f0362069c0be817901923c8a6e2cd3b045e3712794c64b0c8a3b22793c6ef1e36057c14883389e4b15f439c4f23826201aa790c57d0e753c7e25f84d69e3b0e546dec5851b7904d609e81350041)) (q (ReplayFast.packedGroup 6 0x9cc64f519fa33e09841398d04a33f308412f8c0aa33b06bc0e3519b801200640a05199800e004c0a05197803a003c05d519588d612da8c9d19304ce09bc69151939a1609d46bb51918bbe07b28c7c76f0fed46360d981a8a317070471b51898bc607aa8c3c92b015627528c2c03b03d1460e10d8cf0a30308f40f4517f8bbe07aa8bec039028945ee23e91798a66165a8bbc7510ea61bd475c51758ad2165a8b9c03f09b545c601f804309a943a68748596a2df041c61a516d8ad6165a8b5c7890fa21e1c2c380c1081213c429c847aa2d314fc23c47c9887e198422b87c90e81459e28f857322c73a8c8b18eaaa2cb06340e35163808204fa8b0c54d0a9e0da28afc1fd0c011e3e290878e819f00e401e84d480db01b40678112819305640648de382b206b40d5815d1bc545767818752a2b7032c0678020a2b301dc0368020a2af00ec8894f078e9e3c1c3a85137836e44da898c1b7226145563898146a2a70e740c68366a2a306340d5514f89f6142c21d50cda19a3e928a6c6e71ded05660c481590351452e373832a9f8306247e05149873a06aa8a3c7650ffd451621f847ca2871c6c1b351418aba1d4289fc6610e8d44f60c782ee9faf05747eb4def887e10246f7513b81a206aa89cc39b07a944de1d3913581a206b281bd0370b4213e427d8ebaa06f153c2a683ab206e44ce1d5874e9e0b160c7825131873a0f52897c0df035544b62dc86569f8b1b9c7e2419fa1de067a895c3a90ea544a61d483d4a24f13ec2d05125a24a099c12f8273182944968928bff04c233ea892c25904da2ff26a8cc3304c23542891c03f2243178c0f84dc1829637047b9511f80c2164a88ec5350b2d446e21b91198852143a88bc5f30be2143a880c567099d3b362ea91009a63097c1338d5298a7314c1808ecc98a7314c69851158dce051e0a38596a227177c0f8416d829a05b2266c3e70999362e29b85351b79314e17e8d8a8f3b1e7441a45278a4e16825eac41b19c52dde5ea8b7701d6314a414c6ef1ce5051e41487ea8287051c0058142a223071c887c2d107a13e6e375874f1f361d4a886c2e905ba1b82885c009011144262948eea9dc306347708f1aa20f0b1c0e35105807602ca881c0a1004144062e98734a1ff0a141e850fd8ba61bfa87dc3ab1f3943e622090f781be121a87ac3a31cc942ee1cc90baa1e718b423650bb8dde42ec16e870306620c7c18e803f0bb208d40f650f18dee4372877d01108fd43b636983d121cb439439a50eb9b5a43a67fb87eaa1cf01447c450e58d4a1bfa871c3e30ac543861cc83d0a1bf0b3c1e850dd8ce61d4a86dc39f21b319cc6e750d780c603c286ac2c92151434e3fb876f01e1434616490cf87360f42866ce811b59432e1d48750a193186437f50c78d2a0aac1e850c587521a0c3a950c38dde1f741d287050e9e1d4c36b90c18bde3ae285fc74f0ea61f74382871f0e3a17bc2ea85c2a17b3ae43a650bb89f613e41cc8e629c9f052c093834102da393c3bb85371be236aa85cc79b0f321e2c780c82f1e0142de0c68f38a16b061c1ca87131cf542ce01d81f08c37184c30d85c286670e6416e833307a14136060904d08f942c63118704a15f094c1b440ed818203b2196c0c1032d07ce3f7877b0fd63c240a6816d02de048c02d831f04960b540f9832ca15b0b041e850ab874a3ae43a7503d830e40f2854c3a107a1429e10f8d74a14b017c6ec467d80be15ac6ec46778cfa19dc2e150a38bba1002850c4170a1d408e0a79022a13f03043f247c98f9220ca84ec14f1dd21b9c278882ea0a7414c0cb50938ca2424a84dc5e107f9426604b80b2a12f1c843aa509582ae05f2849c7010dd21bb46dc8f6f0e65424629f8456a11f3a842cc4545887e1512846c6e90d71422e01e83fea11314340bc50878c3e3d62842c0c10335420e2048faaa10314c483fc61f0e093f662b3851307ce3f6283ec61f0dfd41ee0d780db81ae036c010501f8812407a83cd05d0a1a1c1283bc6eb0e0941d60fd8058a0e701fc0bb50718e2a41be375874ca0db054c835c07f02f941a617486b8a0cf072c0a9905ca0cb13dc285817aa0c71b9c7ea50618c32170a82fc441090d4176298817aa0b7179420250598a1a05f282bc7d10fe141560a9817ca0a713b423d50518722061c7d2504f8cc211fc23e84ed209b15040cb504b881a12da824ce6b0f961c2c330874109d611fa33cc67f0cf238e2823c6270cad411630f86d10dfd410e2848486a0831f444188746a07f197c3a0503d872a3dca81dc03d08011eae3d5872c8fc716140a686e70fc620cc3a0503988f23bfc3a050378a1a06a281ac40901823f7c3de84229dc7109421184c91dc540ce2b781270d7a133a818c6d11d4540be1f2812309a940b6276816ea0571574239502983fe1be430050278a421b541fb8ea2a04b1bdc1de87549d371c5474d5023830e3f12810c04d0111407e0608812a03b022480dc013027d40661df90178e421d3a80ac4c707ce3f8c6ce50138e9e1d341c1865f033a11f4808c7d10f11403e7b78562a01b11ac05b500b8e161d02804c5090e09401e301843aa00b00e4059500387723eea800c2e11fff36e439d42e18de60b8435c4ffd8a7e1d027fdc5430e853fe612883689fef37c47358f019e0236aa7fac6f707761d3a7f9c3610ac53fc629e81969fdf) (ReplayFast.packedGroup 6 0x251611f850509ea1c1207dc0fb169d24fe1308ab0916b2b74131825f14f9140e18a873681f72ba407d85030b1a27c2281c949149a03ec1c18ae90b1615542a9858f127e28ec4a291e7145e0d9c1b482e3050209fc128850312d622d416182cb144e28f41a38661169122d62c78589039a29b2281cae90b1e22dc45a85030a0e289409b831300420164037806b144e0b4c0598afb1549289628384f502f62a0c0bc49458706480249fc0fb07062ba4282850706720e5c1c1858b0aaa154c8f38a7106d20a0413f893f14e60b2c4a280c1159524fe1cb858b14e219845798ac9018204444a240fb92920e0c16382c114fe03ec5269201144a0e541cb8a6b127d28961c18a4d24020b24160858b0b1e2c9c1408a37144a28c451986611632292c5a440fb929203ec526c27b164d03ee16082c70706480454b8a8105920b042c6827f163e2c441948a4d042e086454680fb16452a5e1c192010b1a163c54c4a7f870615542a9858d0b1e3a241b4827b14fe2a5c54cca3714692a5e2aa855307060da413d827f1d120b041638a81946e24fa53fc5550aa60e0c1b4827b04fe0a0474482c905820b1c53f8397127d292e10b820b04322a5c585921516b124fe2c58acb16362d2c5408a4b127d2a0610b820b04322a6253fc58b0b1e29fc51b8a3094ff163c51b8b65146529b6572832915b528de5a58329163525264a482c7059228da535c39705920e0c1468285240229ac5b28a6c94fb2b64550921b15e128de13182610b1616245b09195157925262aa85530706093c1b485050a0e479c19c8ae90aaa154c1c1824f06d2488c143828515360d4c2c5858d0b1e2a0451b8a7d0182252416591f714fd2a6e12f826304c22b0c563921b1535488e1c185050a0e0b047dd91e6a43b08fc0f651ef86260d9a57cc27b0c012ade55e827916c12a968f78aa504ea2ada574cae915f12cfe01d921c95d32ba459f522183ba076c1b54b1d9602097c58e47f595c2099c56c41d183a21fd290fc5030a0e41d2907d20f06cd439e08090e696b720141e54b4586fe268a54ccb0f153248545ad4b1583b6095c2dd80209627003405d4b0595ba097c56c4b03964e097c5874ae98786487c5744afb8d4a46445818afb160a082c58a4afb8432089457d4b0396262d141078b02a43f04148ee521d8bc607b290dc03b23212d3613782591699486628990e8a3f304140e54b43a3f22d0a90bc5d923cb00ec0f64b4d969a1dd45904b2d84da2cc216dc6ad05b52aae5968aab04ce2a92596c27304da2c02574cb3f15d20f0c596810b157a09cc587410b8aaa154c8ee810b23c60c4c8f2520d8b12163c90681caa42b176490a51e38b12141c2c784f523c548561209210a427141427a8702a42300d40f652078476481a8f2d1e5241f09f41b551ef84e647ba8f2c5050b1a141c2c791e4a41b01fc0e44b2d965a2d3a905c5b10cad47be13c8b0895d32a848f78ae524160f14574520b84c209f456e52098d4a0b4a596c3c516952a4e4e389d90726285207dc58b0b1210e407d84b8952310fc38591be95172a4c5458b0104462a42545c229043a2a2a549cb2d1606087c54951f180a201341514ac181822b028f3c58d0b1e47c490491e9147f479c51f5209a3e216342c78a2f14ee29a61ca8a68a40f17d4902c0510409480e1e68af8a403141428383389d1315542a98e88a3ff00cc04551fd808e019a8fdc3150e05408e373902296872cc41e48b42a3f30f1c1e28b2ca3ef19840888af296cb19845b251f58ad642d28f9c6ad0d7d47c62c791f1145b0e3c1c68389145947c62c6858f23e229bc1c38a34a3e316342c78385071628e259fcb4b07922cfa8f7cae107922b928f6c567216947ae1ca8a56a3d30e5c1c98a3683eb01240fa51e787222a028f2c3c105060cda541c5890b1e042c0e541f7809207da2f4c68d0bd21822535c58b0b1a2a0c1cb8a6a94a30e3c52841f58bda07d28f1c17b039147862cc82d90a66137c23d51df8e0a1c043068e90a3731b648dc51dd8b12163c0e54a4b8182292a8edc1f523b318248ebc7e70f251da63b48b45165a088458151d58a56168259ac5310e091da63b48b35044a2c023b4c21d04562c12056c221044e2ee2016c02d07d61da4056513b874e44ea8e9c52b038205e289dc1b72275474606f8f1aa39f0b1c0de83cea39b1acc17751cb8c4e194a818c5230af640c2807c57d201d203e3e0880f08461a54203865f090d46e6298813b1d5a46e426c51c98ba6176c37e409f8232027c01051c78a3245b28e2c51905b1470e26f84ed0b2e3a040cc51c182be0e8c0db81aca37f19848de874109c213ac2cb905708f146f641888330fa23a8423c84df0b2d41063308def0dce41028ddc6190e0546e637781570e0605ec21ac0370bae10d420051b78c5a46d62ef8656a36700ec05d51b1a362346c67a8217173546c68d8820b04462e9a8d8cbc1041a35028d7c8090fe146b62bd857d080946ae006801b0165460e2ee85e10e692e8e5d18221042a08b45c94ba3a306089c1078ba2a35346a48d55183a3062e5a8d5cd1304e630d28d4c26704da303267eccfd185a099c6044cfd84e609b46874c178afa194439c4b8b9716329c1068c989803300412f8273182d300667e82611801469e8d38d0704e630928d3c26104be30328d2c3212347046c17951a197f6))) (q (q (ReplayFast.packedGroup 6 0x277a1d8c6f70762494294bc40923cd29a61cb8a6898c330d45df80e518c14a561d681f9058a0a9a8f3c0c1087e479a949c6f70762425a948c0851bb91b6e36d86cd0b854a3e15a91b2a3cf479c0ce46378c6e112a84fc43f213d43661da90d89c3b147c70e528d8e360da41298656a5171db407852898eda03ba943c1f923c54a1628f80cf1f914a0e3d283caa5031bdc1dd8754a4ff1bdc1dd90dca4fb07e412151e98156190422b44e58b0e10fc06091e9032e13943f08784a4f70f9435d8ae0a4f31b6c3668e92a4ef0eb41534d1f861a347a93ac5fd04092b662df85bb07c62b62939c23d167d49c619c83310de60bc2937ce6b0e8d416e02f8b8487ff10c4217824d07fb010c82d403787fe0ff46fd80370bae0932936c061172149ae0478b90a4d300fc0f752678bb62062932c6410d2d498e0f18320a4c300fc88951a5a34a0c7292fc11b05e1355e690825f1aad49762d785bd0cad3f2628f8e1d1f92293292dc4311b96100292cc641056e02ac617512d8b5644b222cc62d04ad115622a853308b1495e17f8d64a4ab13e427d8336a4a70b041e752518d06425a927c4f909f60cd2358c6b10e4d4936060847a9f7f0e947df524b99a231a40b38b8ca4930cc419c815b05e1491e1008338a48b052c19652438dee1d4a920c2c907b148fe8de8746a47b026c05b523b85a20f5a780c7871e0148e66a982671a0d48de20a8486a46b1c5439c523381ba0082918c39f1b9d48be20786008de31bc486e522d874a0f423d8c4f90f6148ae1d490dca1e30e94878522985920f52913c6430156115a912c3a907a1412e825843aa44702fc243521f890e103425d521383ae0c6a269c52109a548364b58742a407079419052018ad23e8a8fbcecb1f4529be27c84fb149528e60a58f1c946b0e2c1c38a6e945b28b451a8a38a3d310fc060819723cf404423d50918a6a42428f1c3ad1f51474e688825f1a9d472e12b85a903e146fe1f084c10a1d46ce3208692a32b0a1c1418754a31b09f413d833882430b8c0904c33986613245ef412182a20482844c4f9211141d60aa80588823104483a4a63a2fe07ac2f1873294c3298c3308a60a31707740ec8336946b0e1c51a5181897a15b43f051699126225c010512790fe21f401044cb89961072891c15720d5439e1dd86f702ae3eea85bc32106361acc17948b181b2374a457c8af11620082461c8c3118a0082842c3b322a141860d581ad0a9e449a81bc661207140ce1c48385139d3ace0af83b9035913362b684cc946b0e141c48a3480db0b0c0364e5b829e396a752c38d23d102b611280ac9617163458544d18bc21342744c70b1cc108de11b90e69d0f054c8c64e7b813646ca6d8c03523012e8e29487dc96cb0ebc85b4b598a2e40ca590c1531641293628f8a4c969f14ac8c54b4d837640da5a5c31922452d261728eb29673055c8e94b318cc245a43a24b2d8e160e3c73d4b278b2a1fc440486969647070472a4b2183663b62378c6f50de23ae47438750963f102423c481b887e15c440d4b1d831a163c38d857d0ac52c6e0c681a6963306c40a9817d1cee01aa588c43f0fc92c2e26083e10a621bac2874b098e2646fa1e3cea5078a0f1c65e4b0587523e72581c48709612c06369873495fb0b1c1e74afb858e0f62579c50d0e052b96572890b0c822462578c07f0c492b96321863f12112b8628f85731d452b7629485750b412b6e3758b3495b31c9c2b14acb847a07b254bc5610e711fe65d18a970ff233d410f8ba695930f7c1f0852f08752b1e1ca8ac38e8606662778198957b017c2c94ab7859e0f62558c1df04ea467a1adc35b0ac52aae38d8738954b14bc1ef83e10c4236c2550c58d09820f8453ec6f714f92a6e38d856295330e548424a9797462eec687820d1a752a3611f875a950708fc90b4a818a46135253fc53109820f843778a7d82ae143a539c127112d29c63698a6d8a621f72535c90d120e0f9c48847ab8136095a314d1cb0ca618a43a6456f8ade1eac2674a4d8ae61352525c1f9075a0ce2268c4d1080528f63089060947717bc31785c2946f14a4519c6eb217d28c615b8a258c7e1a4a4b5c5350a863b523fac10b01f62aac3fa896b12920f424b5cb1d04b2099c57e494987361dd24a2c007002202da3fac7f504ce09d459c47f5960209bc584410b81f6042c2c4858f128a072c3fa494581f6042c55581070fe924fe337866b0b85042e085896b127e48348f1493f82160c4c51285550aa61414283836b128a252419a91e7127e2c824a4c5050b1a141c2c783c103f20cda4a2c5530aaa0dac07d85050b1a141c2c7894512920cdc1e04a2586320c4c4b591dd021607940eb80fb144a28c412b862d020e2ada518c5050aa61ae42c685070b1e007404d8ab70c5a170c0fe83370782479c5968ab0944b094418985530aaa0d9c4b5810b052a078c0eb8ae90b12163c906921f039204c4443802092d703ec570826f15e222d412c8add013611ac8d949458aaa154c1b38944929303ec2aa85530b1a163c1b5894503f20f024a2c5050a0e0cd48f38b4d1661042e07d810b03da00ec01f803523c622d6570826d1541042e2f185d9242503ee4b582c71292251407d827d021622d24b5c0fb240603ec13e894523ba22d656e82611169252607d827d1605251607d827d05820b0c4a291dd1609) (ReplayFast.packedGroup 6 0x4ae08a812a83ab1ab40ea5397801207b22d1c3270b454e562b081ae82db0d140b65393829e06729c8c1bf23a93bee28e8efaa25f0e9c897538f81be073c759528981824bd4944538d8382475292dd25b02ed04a608a8128990f412c25d4c75990e31d417f8d18990f0c3417e8c86a717103c21d40b7803a003c05b53898a5a14a425d5387888e121a9c2c68d0d1e36929c1c66126e54e062b3856914014da6441887f072221ca8c7c0ab2686463c077481f903e4da22d1ce070ebe07dc2d181d4a6ff3a846d64ebb8366054c3758eba813f14c4026c17d02f20134019809ea6fb422419a537b8d660bb2934c31924d1302e2e481d107d61ebc3c84825981620929bcc18d0e42372278fc5251e3d4dde31a82569a7f0b5c19f8d3ea6eb1bbc52553738f9639ac9a05371874a1bdc29190bea60f1bb437485c31c724c1a9b7c67120e14db654086e0a6d7342468d821519e54da66498c9504563262605c26704ea09cc6174825904a09bc13c8bfe904b34441368c0a903f207c1108824903f207c66153678bfa42829b2c7151d314d8e373832ea68715a42cc4479900e20343e58ea10b320b6429984df08f115162c185690a894d0623f847d09d63ff2240d2f50fd64d049a1419b833a066c27684ef0a82150c2408eff0e9145ee982917b25c71fac9715361804a17142278c8b88360faa638cc8b061e31c29afc57b1e471b447634b199e46062458c535d8dd64202891c1bd22454d6e1c79338a6b31c54341906ea46f037491b518b82ae1bbc8c553578dd6431230bc6170c1e3ae27aec1870e263d7416c53399cd637c499c52e3833a066c27192e2a5eb1f2c6f892f4a1af0ae486b517b8f1245ec9aac7d109be11fa9a1c59905b214cc9a153538ad61662826c0c11be21f2c98283830ea6197c826524d871e28d698287eb24991b5651e870487f31b5429183f8882301cc2084a2d946a28b279ac3a91e6944062899100a0d31bcc83444cd8a2a1332771c51d1dc5405620c9014965b15ac596509d8b0a42723ebc5150fad393e28b8e4ea1571bdc85551798dd648aa821d0430ea52af61a68abc95330e540c380c11532470c8bc535188c61aaa99dc51926754d3e2758748a677030499d43f18da20fc29a4c52326914d3618a934b8d661b82078c60501e2108c05f903f880e13ac81f8486a6931b4477553478ad6146c3f7877b0fda208c396931f06223d02804c4f720112b1e0c38e6b1be21c4c5635345871e19840cc530f829e4c3a926c0c1266e0b6429b853309be066c808924ca687138c95d53418a6e166295dc0c1257611f299fc6eb25cf1a0c99a50138e9e0e0c06092e709c6137c8098541033d4cf67fb932ca67710248bc4d8b85b2166427184e11b1539361c78e4ca673066c0ce854309d14cde2cc93050fd54cd61da9096833337c473587450e8e150c0cc53338bc61b82998c38f0f461e9c4028e6b1d4244742744b278c0a2c9a997c6ed0e094cb63f58598a65700fc0f8532983fa092a993c60f0e094c96765816aa6472d2c930873aa6430b9c19a531f86121cb2185c30b02dd4c7626284c305dd4c6e1a183caa6331d1c2758b30a62f1aec400531184a2029a3bbc7770ef637c43f79310a62b016c7615237888248da984c05f26114c4e750878b26233e8c29b8f729b7b146c0a583970dce43a44b585371b794c3e3738dbca61b148c756530ba11e20ca6ecc0651bb14c261a3816ea60f185437f53058f9637c40608fc3833a066c2768fc2a607052c0ce53018a3645b297fc50b067148f601d923ca5fb14bc8a7817a867713ec19d50e38982438a937c2b301dd024e93787ea805b024c01652fb88e6110425c52138402478a83ac1dd242507ee0fd90749e2f162c78b43fb87f61352919c0611f65413e060904e81b3036491952f98a12016297bc7af0ff94bd6060904ca5e70adc8d9504da09a13b423f52f1856e1a5a977c06308454bb61da8f06a5d70e6c94652e9874242b28bcc7891be21f443f5917908f54b9e3a6874f0cbe0e0c8bd819b0a6e15042cb905708f94b962b485970fd637c43e59052a5c714dc2cb52e18dee0e943a95053887e030482941978182065c8bdc7891be21f443f5917aa32b0eec8ca8338a5bf080483a4ef18a020554778505989f2416296ec6030d213fe67078ff8a5b719844f352d99b4e02ea932c2b124c94b5e65d826319d54b4e9698cd4a4ef07e493b44d18082134296ac3e713854b4e1e48cc6a3ef37047a0853723ed1e863d0879294a30e1c52852d1881247143f587cb1f550fbe01483ee824304c409049cf87160e3c4e752cf829e0e2c0ce52cd851a4a0251ac38f14694b2e4e9836f1359387636e8e1c8d971b2c83452c986f626d20fac21303e94b1e0ee81db06c5101601e918308094b162a6874ea587102420f52c1876a373a95fc5dd0bb63a8a95ec03902814aee3e9878d032d4ae64d5928713294ade1c88ed4a56b16c432a4dc38296370c0cb407780ee044a76ac56b1da94ace0b38c6ca563013401052af93be408c4e652ad942627f41f38a048243063c09052ab80f204dc0bb52a98716053c71a4ff99ff200826f9cdf301e14a9e0c38a98a4f7114493d872ca54b0dcc4ac51ff82fa05e419c820123fd4a8e2e186472543110c1298638a53f19cc940529d856a289294dc37313514a661be925186de)) (q (ReplayFast.packedGroup 6 0x37dc0fb8ca104620f720fbc5cd04ba32446fb82070256106402481f718ce009c0b380690ece1f9c1378cad047e385c65a42db822a168a0fbc5cd04ba32446fb8207008617940f8812b08320c4c657826f064e32b411f8cb50bd6475c7d3412b84ba324416d8b8307ba2054103823f046232d46508cb10b8a17ac1f68cb30bca010c20181f1098e0bd40958cb909a20c4c657872b064e1b0c0fb8e071021134602185e503e204ac201930d1bf504ae17a80430bca100c26384d1062a319c657802702ce045409585a30ee10fb61ee825d1922205411f8cb5046232842f582db1706012465882070052106c52c82f507da32e45a583150fd3319c6578167022a1d8603485a30ec10fb617a841b0b8a1cac1f6860b18ce1ff418987e923e632ba52cc63b04ba32441ee8815047e008c37f481584ba324431d8815196a485ca13481585b62e0c12e8c911bee32cc31d841b102a2d2c65c8cb10e5608bc39a8a58902b0b6c5c1825d192237dc659841b005218ec63394270eaf37dc65985cf00762cfc0f48cb905ea132470a87b3102a37f216dc2db07bb09bc65642db84ba324401a863b047a509c08082ff0165097631d94368097083c2f5804b23b508e611c8ef283a7045416d4095812e3882011d1891696178c89090b3040e008c021803504ba508ca1a93c104624d8465b8c6919be50ac672924b1952074c04a83dd0bd6012403487611c0e1d5c0fb8115064637fc664536184ca319c6598cb51962328420d936102ce01243b1c7b70ece01a212ec20717b609745fa8bf116d24f0411885cf17e62f9c5f6841b0bd601240b380690ec61d9c3d787e707d619043045427a84e2fa41318bf4a87332441318c9aa86f09d412f8cb69c471a947115435971a09945c14acb806a2b2aa19c26104e63242a18c5b90dc1475e8eb860aa85f098465d542d847e1bfaa15cce50836337aa14c2611969509e13c8261196d509605c942504da09645f45425817232b41308bea8d83132401781150d5a0c0c3605423a84609c41328caca84732dc12d8cc484bb2fac5fa825d17d1508603f8dbea6370ae498d541f83725032a0ec0db1005506e6fb84d8a83306e472b54178dde3eea525c157149506661c78198a6831e3441a87890fa203043309340a82b20b43c2871309d2394a7e1c7cd0f0a3f0aa09c52d0dde42c2a08c38f03323caa277c4ef281f13840b75173808645caa06c0d11d65502e0e781cb02a63fbaa04c6ef0a623d6c6ef8700a80f10fc9135331a66236b2a02c5130ace500e373915485c31c5c1704ffd9ffa2c7aa00c6d317454ffe0e18deaa7fb06dc1e74ff386be3fca8a0c5771e79410e8a09042a7f7148c75153f98db24c32825c62320954fde37587b4a7eb06ec71b50198dd640629f7c14927dd04d609a8eaaa7e706fc72353f182a64fbe1d98fee963314c458c4e71837a39c29f6c07902f53c7e36c8f1ea7d70d8c1b4818f23994fa61c191cea7cf0ea429890be8cf319e48384dc1824e37029f2c0d121094a0e3bd9282a4d314b43824f858a5a3e12742c1511d0938162f1926906c6458418a86b31c0a4db29f1c5e324d14b1637592c51bd54f860ee81d90661322e2e48c8aa7bf063439083b706d14f761c7814b23cd2f4e5e98da30836367a9edc3bf01be1d542ae8561090e142c0d75243874a0f441439242a6971bbc2988f5b0e0217549a553d9a63a158a9ebc0851bb54f5658588faa7670b741cc8fa927660d8a9e9cdf50c5a02f412b4e1d8dba15ec70e8ae10e6a1cdc09e85dd08c61c6420084a90cad4f460ee81db06d94f3e26182f0a56b0a2424351ff82ae47fa53ecbeb01ca2e12215c58d14f9105e2d392b480a710ac0298416a79b07640ed82a29de3054477853cb875e399273ec6031cf94f26291840281ef041407b81a6a78f148c2bd85f0a78b034c8e053c38316069a68fc00b05e531c663883111a3d4f0611f8edaa77f0e7c7ce47d787ce1f5a0cfc4090182067a97bcb350baa29b2846c5312161171e2e18de70d920b9484643ed804e171c20d84c907da4bdc3055149837645227e8c6610e163f4440393bd8f9639ac7d584eb0e814eee3778334a773146c77b53b782ae0cd29dac39b21594ece13d83cea7630e6416e8fa906c6080c1298e9121754ebe2be8f3ca75b39e47cf803302894436377839902ae0cd42988eeb1eb6175488652299c120daa88dc39924a5387e1d39228967314a42bb8b010da64e842f8404d82be0e840d98e87079e06b4026828509f20ce204fc09f035908ee29881570dde162488481c116724e3459a8f9f1c3e152488d85d5222e0cdc11d8624a75706ec7234f6d8a623db26e4c18d0e421bac6e4481d903a170a731c6ef1cc53906720871d20dd4cc69b987ea8f071e8c99887831cd63fee2708ffa8be31cdc37f87010be23dba9d4c15500e2376a9d3ce331ebd3d767ae8ac70fd54e963248738a7471404279817a9f9319342e14dcb8ae6372c7e453a18dae43f29cfc15f0fe706a43f981ae9c130e6c12b4d178dd61d4a642c5d10992385470486c298df042405c430d8b62189202bc5f500ab015c10280550a1d0c0624384b485ff0044004808a85fb0bfc186830f05fa321217fc30105fe0c4468b430198de0c04639539d998e315c0738bfaa7370044004808697fb467c13c826317f94e6608080310865) (ReplayFast.packedGroup 6 0x23ce14f8371110e22342ba8deb09cb06ec439429f86e2223c14f84e5110e391c2bb83df20621ca40ca858906a2070c2d187090e2a23cca22843f030e160c2b69181065a1e1481e885691e710fc0c3858310d220f443891810f0a4a9a272c4e510b623cc21f858911ee052c0c381950a521624375881525c2197c95d884091ef007400f819506a2064c0c384c1289a2b642b2832d108123cea1f819527fe12bc255854d11ee23fca2688f310dd23fe38688f310d221b443288710cc2206a479c8f3115123de29485890dd63efc40a48f3887e061c2c1903d0f0a1e248c087d1121e37bc47f44e591f2160c0c3843f10c61c342b8832d109a13943c2903d1ee623ec1c186eb0ea6437432f88f7287e12ac6fc88f289cb1c348c0943f11e50cb60a584e4853f06541b88351111e003c00e8017065a43bc07180c101c2223414f8863093a02249a7429f894615d429485890b76130400f801d0b6a16b424e819315b21bac40a83a50e0a189416081f904ae0a7a877c88d21de129442650ef8aea37ac0e18840865b0dc4723832d289e23c40e18850865b223c44684a321de22742bb858906594d3e477806116f50cb60c3814b065a03040ca83510b461c2438a88a908ff1e3441a87890fa219841ca934f08fd43be24e84a3018215dc0ca858906a221b443284090b461c54438866121de4a9aa28c88d289f1294420544d8e261c3448e53dd83624f72a25c389288d4b0e2b394448f7f054c585477d801e007c00e8017224e45a4420888d111605341a285171df601841f3877d0f7e4b0aa24c409284605bc20f85c9069e181a5eacbd519cd511e38986610e8951161ef800f003e007400b916920622292a21c187219951061de8f9c88f7018423d4e9d8dd63a72a1fc3df001e007c5268ae1027f1b6409f50e38e36438aa1ec72b08a1488e36c9222a877149426a50e38b1e063487152238a4a488aa1cc3a302be4eeaa1bd437287150d61d381b715f950ae0db940ca26306dc8984b7d80ca2df2a14c6ef0b1e057c8df54238a323d2a54bc54f152d50862bd8ea29c2f052c70b534d820e02e235ec6bd1cbd37e64f1881b88120f9c40d46b38bc64d320bfc6b326f637e4924801f02fd4ff601f81eca26f50a45f94f5581ce2da223dc40907ce10fc9618f5508f53c4609d8f108b9f173c1ef90309fab45b42708fd48b9f148c2e74fb7870645323adcf450eb50a9600f8144831706dc2c780d127ca44ec89b82c71f6e156c0c584fb0a1a01542d885fb04ae0a927dbc1b701a24f9489d82c7053e0a9c0c58fb6a7cf087469e53dd82a6508278bc57d1e2d44c60c6871b073a06ac1b4827f22614f3633093bca6631984998479d87261b9c3ce8f5ea6f306e4723536783724f9276cd3f509f63b62941c14d00c214741a2928302dd3cae15f838d22e23caa9b0c5291ec54d060478bc4a67740740e25319841635ba170c6cd05c14c361f38d7ca6131bbc8d1507f8dde41fa971c3a50dee185c3a7479d8f3a3a0e0a682d71d05492e37982e90669488e09d84d8a43b0e648e751f3a7660e640ab93ad05ce4eea8cac6f723293a3e16e8e8f1f51476e09d93f8a3b3054c0d88ec0a173053c85c9362a3af0e347fb83451e55468e294907ea2e339ac3e591398cc24c62896c38f033543060a980d1034d066e33093410182066a77ac18d1dea0edc2869379035541ae06f90849d6b00e475a8140a06b198431e8da4a03b057c37790029fcf102433080c121de0cb27a7c34b024e3d0276fc51d1dbd3bce20493dc9c8315d49c64e21a2e2448270bc51d00c240d200ac015003603849e64e0b9c164d9a265c51507ce10242654d6583820ea49624d159a2a08246b2466ba102187c16293070c8a19ac3554e158592381e1d083d69bfb030499d930525c536ce376860d0e091c1e2868db3010a1c1c6ee4dd5888e488a1b6c25306d932c68d182f30642002c90e4a8d951a0c723cac7170f2a44b2657c6d321c9328616893fc991f00cc80e4c8b87320f4a5c1c1bd1e1d29660148c8a902f06f48354815802e007c0b191be90230e9419c46178dd614b430b8704844335041108d368fd31bac68b90c10e9d1f5e3758e4116691d8637593e68eaf0f9c6ea46c3843e323a35fc05f25151a7628d8699829a4c222e7d0310da215ec8c18fe68b9b0b2489c45a3803a007c0c990e289a315b43eb4471a2fe462439a43ed81824bd494543eb8376395a1eecf4f1ca909762e986990ca90756313869d1fc10746313869d0cad01a60b3802700d104ae08484650171045610d8ca48047040405c40038436000a000c2630001000e2f5841b0052173c60581d10c824762000ccb10c760974648812b0832045465985cf00460f7465c94270076485c184872b03da07a465a85a707da319c1898caf0d5a1afc40888171c0e1d7c2388003194213441f58001005207545c183232409134631d942704de32b42268c6e87db00bc3ab43dd8bc607b401d942680470454659812b08320974648863b040e09bc656823d04622e0c650802900920f740118b4b062a0bd43f443dd84ba32441378cad022a08f4761812a83ef00bc70a411584ba32442f2811517062b2c1ee41159962097464880430bca07c417a8df7040e04ac20c81f719722d2c18a8c67195e009c0b3826f022a32b41188ca100921d820fbc25d1922)))) (q (q (q (ReplayFast.packedGroup 6 0xa941b8888f20e2197c38a86eb160a404c7e788b686170c8c18582a5115a08141ef84cf10de40c458086d311ba21a431d86ff10da36b430187f110124bc2267c32306160a94456851b05b21fc440488a516021b4c46e863b0dfe180c978889c864722b4454856b216a21cc456856b1152003c00f801d002e0c8c89382a5053e133c0719429074614b478c84b891d30e9c1e848dd96021b4c35186fe91b31a1c25b48ad853e226223fc0c10e2611fa185c371053e22a418587cd1132007c1a885bf05e242d4191837711b222b4a1c88d686170a7c44c88a9114a081442d888f054a0a7c1b887cd110e0f7c81888dd003e0d442df82f110f6146c54c800f003e007400b8a731cbe21cc1858149029a449c1d393ba86171aec7d187ef0ef6146c1ef8abd1dbe0c2c43b931511152376007801f003a005c8b448c9830e4912152c2a51152133c420881787523b92267c371110d0a961b88887054a133c4208ee5001e007c00e8017074e0e8445742a5854a205c1c986e70a361c4c14f88fe902f133c14f8853286a22fa267c2a5030e052c2678fc5053e205c47244cf854a0a7c26787cd207a37c43f58fa310a60b1c7034817872a13760c3851b1f623dca267c3a1032a0a7c1028ee5038d0c5e0db8e1e854b216c102c317054a0a7c10288991d76133c45442a5853e1f3410288171192081440b84dd053e0a943e6888f108241443c688351ebe4cdc48b48c9917e0c8c4634817862e2c1400782a5003a02cc1a885bb04ae0c5c56d881710922b6c00785ad03da08fc912484995622ff240bc5bb0b5a1a8c32a44dd87220e4c463431786e2223c14f8205054a213418b88b702a64f5447a84cf8f9a0c8e9858f5e862f23d41c88a34840b0a94298829f06e2223c00e8017040a213446e8a7f285222dc07081cb15810816152829f040a0e841c1888f001e007c00e8017099e2392102c205054a0a7c447800f003e007400b831711ca2124191935d154a1f8447488df115e0e546fe4323911e0a7c1528205062e2394424800f003e007400b88f7115e06cc0a993d709710c5e0ab9416840b0a942988351001e16fc00f8017102e0c8c3f0820502ae1bbc4148eeb066a022c178831702f508162da80171192081426e47e18366387a26ec849111e003c00f801d002e038445784dd072a45e447444dd8182318c62e9305042e08449454323902e0a9414f888f001e007c00e801707060e844728849064614340a98e73115e37f446f4323854a205c1d08849053e23941c1888f001e007c00e8017161623a438988f30116127c47083230ad210fc2c1818701823f0c97284dd0fc123ce298800f003e007400b817d036622bc6fe88df0c3a2b2240bc2a50a620a7c1a8888f09820f8440b891310a62394215942911e6245c45f83830335205e152853106a2223c007801f003a005c40b88f31396232442482bd11ee22bc75d81b302a641540d688e900b602fc3309373251523de51a8481072a197c68b88e891e7003c2df801f0b5a055c53f86ef066a0bc40f687f4902f0e0c447800f003e007400b83a1099f212451a8323874e22ba152c37106a2221c1528323099e205c5c183a11395205e0de923b0a6216fc00f85b50b5a272c0ab86ef1cf20cd403a82f1062e189438144cf8a62448c40b89ca86470dc444381bd15fa0a941b8888707be003c00f801d002e133c47b891105a2205c19188dba44645a2191c00f0b5a07bc19183a911b50c8e19185b5002e08141a8801f0b7e0bcc16b83a911aa23cc69f49118752246a47bc38311ee0a7c3e682a51221230e1ef800f003e007400b88bd2062230a488c89d095a500c28c888a899f23dc1c1829f099e1c4c373851311ff1f340a344cf91ee0a7c1b888870f9a0a9447f88a9037a05dc091853120aa144c53686bb099e0f643ea82d11be2414446048ff911e0dc444382a5122223dc2da85ad00fe020431288ff22f2241a47fc9110c0623fa488c1bd15b63c3c48d48ff80b6508c3de87ef1b5923de14f8371110e0a940de8f0f122523ce19f8d14902f14c4840850d102d1f3647b8898854b1f343f582a5122236b447f42a591e60a7c152891692231f3499648f38f9a1fac14f888f06e2221c0de88991b5a23fc2ca8b0911e610fc488815700ea222a488c8df0942238247fc56b288923ce7af86610b2a46f421f888d11c7128444542a586e2221c34388e309420a923e6c88f06e2221c47987cc91ef15ac96148f39cd64fa4a2348e3837a16d42d68adb0c4a0b3489447cd86e2221c0de88a9058e44a2272c28b0e9d0a962d685bb0d0e0dc444382a50ca616fc1a8801f003a095c5728b611ac629fc17983551b110a960de83df001e16ec2da85ad2062195c58082a520e642240bb8ed116690a7e1b88887053e4e342a7857509ca1f3445d938d0aea162453f88e11aca408c48647cd853e2d3c3e68d65095e23da3e6c88f053e4e342a784e511c62d3c2c48a7f10e622940c3843f0b061c348c087cd0f0a061c82890531091238e59188bd1646162453f88e31aca408c48844e5874e3a1a14fc00f003e007400b943f22d20a7c1b8888709ca0a7c4398371110e14a471b88f310b6003c00f83df003a005c5a69429224e22a41c988f7095e12a4420808911160f9c03083a7178d23de45488a5089a223c2dd85b50b5a1a1432990351139) (ReplayFast.packedGroup 6 0x12b445c856907be231445b8e8900ba230a002c88f032e21ac05b80ed0e1e234c44192c1000a22a443580b7095a030c47e88df0ad24cf2061d1c50fd63fdc540405d87ce35f4229827108a1001696084ad0d0e1da428d814b10e2001406182d90fd601749ad40c3921a241c8ba84090fd637c43e5881300bb02fc94a400582960014486890711aa15a4032834f0b2500160a5851b07b61994331838f12d60b6440293130eee1fac3f687ef10664d6c72687c50f7a483406280c308ee11d429b81830dca23ac46788cd1072181ca24805d000a0fa420e48eb869e0ab41e548718296146c0b2800f0b5a005c47788f1081215a48ba87eb0fde37c43e587bd0596204c05f9295119602340f680651e96164c42ec22b044a2e5a3b4c4ad001e16b442e88ef11e2218c28c8a7f02ae45d49ba87ef05960eb446587bd1cc607bc545876900b6180c7a5485da58212b4475886510e247141c787eb26720b2c1d680bf24ee21741568d7891d729fc16583ad1685234e44188c585a2433a387c70f25a22232387c4ad111503b6076888c896747140cc87ea81db223c32f84ad25a2222a05bc86b032e223c00e801710821c3c07088d301da12cc05b865f118a120445948c58cbe223c47586eb202e0e0c8bd88bb118a451482b935291d7197c447848111762314463870b11b102de05b88c511da4b0448e891b1e32493447c40b7816e23ac2b593530fda1f14a03491b870628d2475c8eb1efa243205bc56b096602dc9a987ed0f8a501c4758a35071e434447840b78b7616b445d80b70cb6190c0558bd68967030445d88c5096602dc48cc6430156313246cc569087e46f49de87410fd613842cb44b38b7616b432d40ed91a621042c8888f07be0f84259852d0c3a10ec02d88730e5251144468dad0fee1dbc05580ec91a7164425b470f90d621044478a9911ea2b243878a7311a61c6c0c6839d06d20d9c2df801f0b5a4a345808f2705dd234e48e890b1232198423c92f28e1f1c3c443483ba8164212387c86b0b2212dc56488a91076164443588f512360f7c81893810b321fac735870f15021b9c1c687468e1f23d441d85911236003c00e801f002e449c44786630cca21ac1ef9031270221042cc87f70f521fac735838d1cc24c6c38788370d0e21ac47a859111a6187425948d387662b6241dc86b10822b2447a8a99111e16441ed891d1076242c21f85690b321fac3f687f71cd61f143d488d90d0e2a4447386e7071a39843a3931b0e1e1c4433288d30766187c3038cd709662a940e746078c0e17242e2845095b30f7c1ed8d951b2e172430348d991b22462564d01911e92a662c884b714e6223c420856b0b321fb43e28a99280e23c254cc88f032e2104441856b203216643f58a910fda1f14735940715312af6296843a9533243474488e095231644a14852d096529ce0cb90d11105246e2c78e5714fe073a488c569152121ae488886b1081244647a886b0b22244448d8a73157a22a44358a730b22246c47a8a990396434444784811583198444e4abd9c92072a471c6e711c529ce4478a7301822a6648d887294e7005c435801d1236038462b491b91ea21ac4478ebf0a621efc1f184c1163a2c84a1485910f9a16643f587cb1cd6246c48e88f911ce0e3473091710a7e246424f890507661f9405f940a92371efc4548b210b221f342cc87eb1cd614c4a14870b15023984443491190b6246c43588f5122216445398e57039e434425c4a73911e04fc47a8a7312212a06007801f003a005c8934a73801e007c00b801d224e146c2c887cd0b2e1fac2c1800f003e007400b814d22d2222c25e840920321f7c37388a8923724442969429093e0f8c26088f5163a146c447859107be003c00f83e1003a005c3e685970fd61fbc735877b113a2294893814d0d3a21dc311843b00b605bc1a288871c9222a433086e7201524464358591111e007400b80e1038e21cc0608c5692031984373874091eb065c441486b832e21ac44148e38cc23ff2468c38d166121ae2c8888f1efa238c3e688d110d61284454888b0b2a1fac90e8887268a129c44e486b8b2221ac47188f5039223fe16390e091ef2d6443d48f5801e3df400f813f0282164446887cd11c6223c2dd85b5094e166434287eb1152216c44e8661268a31ac4438a73276621ea479c6051e95238e7be8591001e007c00e80170f9a23444549127072e1b9c479870b028e146447148f38b221f3490c944491a321ac439413f87be003c00f85230af23a8c09f88c18af22a02435c86b27c922fe23c929c915b1aec38186030c7e1a42435c1b7110e0f8c2608b1d10d30dfc4524815831a4522267c3a1239d0c2e0d89134854b067c42e429f83625032102ca4d16962b820cbc371110e0a940cb830b053e038c267419f80c2017c466419786161bac2c682050a5a46fc0cb801f002e4b843a983ab02c5065e18586eb0b1a14b48df82a501c639cc1f083df040a005c0078815010e10ec301888f115a067c32f83a9032e21b4435885c832f05244348197118222ac435c2bd08f21a520cbc51b030e065a434d42910d22464468867d139521a623c90c6902b14b485844cfa2f212e2191c29d035d067e18586eb0b1a0a94102829f06e2223c7ce90710706197c19188f510d63bf487d88e5117e20540a681870a5a067c48043238616)) (q (ReplayFast.packedGroup 6 0x106c3c4486f8da61c0a436c04701d2019a435c0310982131404b92b090cf12fc26292bc90cb2194433826f04b23082433c26d10cb219413c82631829219661782611a9d218e28a8f0c90c34d6c3f5485f879638cc3a24845a5f612ea1aecc71060e0c141848c7286b70d741ad4839986630aa41bc06117951e0e1c78782902700bc64248058e424bb23c4c02918151df61c38f5c8d831474919419f840e067a2e8c5d10d81132e2b684ca8ed315a485241fb80de07ea387c51f1b951bce37592f6860706ec76c41d38606074a12ec62704b907de2e881f68cc71c8c331463789320012052c0a50c6d0fe62bc83f88dcb15f480046cb889a40521ffc51b23ed00de1ff80368ccb146c7a046638de61b2a303c573250917fe1c78a688b271d0477f8fc68b071bb42fa8b348a7b0afc95483cb0a6e423c3d344ed84060ce226ac72320d111ee68d821b19e50fee2bc83fa88ef11dc23d8dc5045608a45d3447b88ee2e9469b822d1a8111de23b847b042608545e0447b88ee2ee410d8d6e88ef084410c821717750886110847726d6084410c8d0e844311ec110821d044a34ea23dccf319e208ac67a44778412083c98c4475978a083469044538b5250c2205c1eb03d216a4004825687eb12e41fa847287d3057c93843db877e1a0c06f9042865f1a0c0a983bf01be4f6c0d785091fa50c2e29881b320a90a961cd8afc824b3a8c18c84d481c3054c18540c58af6438a061c0bf0566463a002c00510e6031447a80c301c23df447d40e1818623d472488a88187030c092859d01c1067e0cf8065109d065e152884481c3030c0928575065e03840cb88f50b9a12d2197c0e10186065c09285750ae615dc39f888f0b7616d40e184af0d0a33b42d685bb0ca60f7c330890f1212240c1f38ae519bd038606184ab018604942bb85ad0b7615d425486530e7e16d43428005111e003c00e801701c202d42ce8ac107be31546748ce117ee03042278850824b04940cbc0c5110d0496061938d287e225c061938d27fe223c42d88410a2e0304092888d032e198444e84a908f6222a0cbc56d111e10fc0a580c311ea4aec97a81810f8605b491388a4824b210442d8017000a0074070873f0186223c00785bb0b6a128c24e8685113a222c044866100c22de2062c197110603147be88a8818b030c0628005111e04941bf889d0b1229fc25784a909460f0c0ce885510de242c7798904833b07147234125911e0e3c06180c50b1229fc0cb8125071e220c42d8f73030221a40b6c58907c613042bb8a9a824b1e243c687d1106a44e2062ca81032e220c7be838b0186162444783e3098203144548125114a15dc38d93f30ac621040c08fa50f121f440cd889d094612a4446909f11150496452838b0b120f7c00783e30982007c00e8017206215dc38d91691e7a158c42d851710f606041a28dc0818b22a41c5814f1d1220cc3c580c50e52030c44785bb0b6a16b40ce80c128a2210422684af037e194c44e86850cc20cba062ce89106a1ea4419878b105e1dec1c5814f0186223c1ed800f003e007400b885b106e50fc1a28f7322d2067485c83cb0a7a061428b80c1018a42740b6816f0812084c092405da1c2441c6454005800a017444c41478002331202ec14700ba223c2058453036a216ca1f85292852227425183e888a7102c2949429028e01740cb888f0b7616d434384530d0a22a44208661036a11d4430885f071a0ecc6cd4475883a21fa229d0191105102e0a3805d081622a41df92c48817065c441873f1082391c2949429111e16ec2da8ebf08161a1c342845311ce10744374453857e003c00b8fd108a612740448661057e0f7c6708b8f08ea217c432838d083645c47a6447580c2107446f445390ce238420ec3451e55102e6f585750ae6227442d83e989521df20a3c05d0186051c44e8887028e2d34454888f0cc214a49fa85ad0b7606ec6f585750ca616d45a6868515ca33a2197c63d19d1051e44384a90946065c447800f003e007400b81bb1caa2104441888d111645a440a8b210a2a02fc23d885a8187001444c405d832e01749f2888280bb00140dc8898800b001402e88f5203222a205bc77b02d9017647a886b016e0014446888f0ad210fc06183e90dce48fc37380c30ad2038c3308147065e01749f241478186102c28c84090ad2160c2cb81470fd61fbc29d87cb162213c405f93ee8817476443684ad10c90cbe37385830a3605341a28597028e164c3f587ef0fee14ec784877b0f521f7c197816d0796102420581f5004e084c2ff43e99f2621fa061cf9327ca21fc1c6805d836e221a002c86b111a065c441886b016e001444e80c30dd6223c1ef83e11c923cbc99a865f00ba18f41f4853125a211e445f88ef0d22020480343e98c7a15a41ef83e10b324b4423c87eb0fde1a4c34887cb0ef6180c7d584ed09be22fc43188ef0a5a10ec02d808302de08ac465405d8dd64cd432f8e4900ba23e2061c0c3113903b61619276818716ec2da86851152223c3308591111e0f7c1f0847919da367c08681070962313c296844f25ba10ea02ec479251d001605b886b032e223c007801f003a005c25680ed000a22ec45988b9087e146416591750fd61fb43e58e6b0f8a2c4405f805d115e4a5445580c321c222da061c2ad07be35f41f3837f1185017616592c1118e) (ReplayFast.packedGroup 6 0x4ecc1298203038e42ec24780051d211b0688883d288c31b4c7998c94825b1184360896119c227644e3851b025a284c4f4916d0fd639ac7449019142904b60a6851b05ea224444a8a1313d226248b6834507161ddc3f58f4102de3b546f8802703060614967812d008e3ee2670c9d9138e258428d8a1322da1fbc3bd8cd31312063489d89330d3a4ed44ce4cd7890e142c7f74cd39b7a392450a46c188c228044b089b314262764360837d13d11b064e3814d0682146c8b687eb1cd6392450a86e71b7a1c2c3a08989031a44ec49986c113ee122424f8a070cc22842230ca010afa118479e89d888c3118465bc9b306f627a2230c9d914024ebc4ec93bf142a32dc1ce871b031a0d9c98e83690b1e15f47638aab239a37fc2308dbb04fe46a265bc961138e36f44c44c9d90663a8416c4c958dde3d8c87686d316021bfc1e883390a5a4e8411c43238ac20c8a648cf9b0e9d32168248661100e28c2641d021273931f60ab918c98f74c849d64c739cc20d147b84c7198e209d413c8c0898e331141398d28974b083c5d240a5814a0d6a29cd0390a721f8a21fc6610e1615c431e843f277a1f0c410927a91e7147403288f298d7076c0ee8e0c98c722044508373110931762328a4c98af31544d542fd85de0bf262ad29b13712386470895a989f4e042cb4c339c723b9a325c64b0c9e40c476480411f1a428a27ac2d117ae13d2614d11322421cd2613c4f709f218025efcbdf16de059c6134c238e360daa60acc2b04c2352a27ac2d109ea2d8660a8b611aa5305612c826d184908a61148c15240e308c6ba82091a85308e10593e684533484689822904222e7c9038cf8984330546908d1304522e7a60acc15178a08745df4c158446429a605cc0b04be099c6564c0b992609646484bfda47234c412c8d1297af041c1ec4bc7978e2f5c12c826f1a092f5e688826319f52f1e133827523a51e063c08c2704de30e23c0c27904da35c2171c2e30f012ee624d8004974f026c3ba866fa6ee1ce227ac2d109ea2e9c33786ab07b2041c412861f08e119be27a849b0e6a19bc319800503b638e25d3c4f516012bf604d8afc971f270c4e089c50996271a27ad0d108b20074322864b03b63b2435187050dfe13cc27a872f0e624f4a5c1c09b1c11218e2b6886296272c4c6a4826719fd2c4e12f82591a1119d633a8005127d07fe00d8b1282b71be43ad831f03c607fc0a0815b066d2df66a8826d04b2308a5bccb7d16f231f25bed25716f30c1c17b8c7a96c3098461a4b438032002c05d4b318a6236cc71c93071e8d062e06d8de280ef50340c580d100ed2c8e0f082b11a112c2e2928ac096133b243804afd806202ea56dc001196d2b666de8a4695930e9c04f4ac18af63ed4710942089b715ec26d4aa582ae05ec27c8334953738847514a998dde3ccc19c4a918032002c059426b84d630a2545c57d01712a062f190b28d6b1ad437ac5311dd509ae61e826b18090476009811d214119fe33f86f5266929ce8698da8861f1a245f9430994e60c3c1848c9494e7334c1828c9c83df00fc92f85ab03dd1d3e37581170e9d29b616e8201066129a617286b8947715e49fd421f843e088c1148d0e843f35bc10f8d1a8ed7144c7db409f8366054c04f8fa086ef25fc4c88993133e061c3b588d512a60e440c38a6d06ee263c36c90cd13391dae1b289a48d6b0bb49bd86b51e8d1d663ac876a9237020c761490f871a4452485c90b20b924360bd890b82ee054c0e54909a0163cdc348490382be0ee483d48fd947a1bfa47dc5311ec123e628e87bd0ef640b420f48f586520c9c6b348f18b4e482a476c6c50d71239e3858e5a8faf176411f86248dbf1b7c75546c78e3a1c7c749915c8d7b001c80d45fb80123fb208bc721022e17ec36389590e42220c44087608bf71f5c4d5872111da274208bc5fb0fae1c8447888e70bf623c41d486eb218a045c1bb80050e42276c4408a36822f0ea468b86eb218a23c40b285fb0e421b1c44081170d7a2762363c8ed11e1045e291867f000a1bac38e85610a9a163474986c7022e3aaa478c5fb0e4223be1bc89a891db0ddc2fd48e786ee2742470c12713d123560c392b68de707e44c745fb91ce1bdc47087150de6259c45088a50fae27bc46a871d0e42345c9b892e3146e49240a18a1313fa28642fd8127215623b49dd8dc70026002c47786bb0dfe18644d1808d069a2df2477c567024e44046eb87ed0b29234e4698eea91db13ec4698f3291cf238438a86f312ce1c844ef88d50e3a0bb44e6834105ae239c0a18a13024e320a473cd170dd61c5445088a50b1a0fda470c7150fae0ea44f746f38e2a1f5c4f783a90e2a2284452871d1a2e2b6c3798a3a87ef15842a685231c561c142f786c6822f169c2ac854d22c63a8c009811707ee428246ac71513711f5e38a87d711aa26e246fc1b523a9235639087d72535234e2ea87048c2f16348c58a7f0c2d1f5e1be87d6919f25fc0da899e919b054c0da81a88faf1c8438a92508c2f1c7438f85590b1a055c2988f5b0c2e1f5c51e91172811232e0af80d1035d0ae615c8938918f13149e748c59fee1f52461c309060e2002218c4311fc522ee5698b5d09922d4245bc1db0986130431685df0b8522ce0fd8020915f12fc262850109e605140bd48ab847e1c0a447c5e30e0521c614584868f13))) (q (q (ReplayFast.packedGroup 6 0x271a0adc04d12c2283c28d8593062215fc0c6839d02b6271c62787ef0ef644ec499869921be26720adc51b009a280478d80bf189e1fac41487cb13ee2c440ad457f92c2283c2c9898919220c442c983990d810c465098961141e146c0268a010ad2164c508863d22ea1fb43f788230ef62bc40c6839d0622271c7248a150e1624443968a070d7644ec06f89331fde1a6428684bb0f6a2672188c59315e206342c78a0f009a28044b0851b142245d43f68823142618f42bf85691cae43d40db8143136639243778a150e161cb498f86bb06222b441ae8c892712223c7014af1941e25842c9898915e2324666989c695e32624507804d1402258428d8a1122ea284c31e8893112e164c7248a150e164d1c9d889b29543487c25b48d5858e433a464c55d0abe0d9a2c9ca0f12c2146c0268a010ad227644378a130b2643ec50a87131192271c5499114919332dc4ec459390de284c50789610a360134500856913b2262462790b50fd628546f8859290df0de44ec4811874611823f0c3a108c11dfe2a5855d0e6d164e87d8efd131241444e3458781be3aca271c57d0da6424c58043f58dfe1ba43704323829614742c384091c2e03047ef86030e0a1b8c8b58ff109e101ae16390a8809b0c8c56e832309461134026806b14220c8c0e189330382138c1fa82b7093a4efc4b08a1513ee122c03083ed940e19841f644e38646070c49981c107ea1134026896100d628445098e490a5212742458a1513ee281c38586610182385c73e859287eb276419183f50946284223cce951c2d0fd61918575271a0c8c56e89610646113402681c300d624cc15b849d091627dc5038061119203046f94323889a0134507406b941e06ec4c4404d940201ac026832307ea27a41b98a1314e22bc21fac04d0ec20c8e3f0896107ea0c8c4e38989009a23545828a1287eb1f8402690fb19210c8e3f0804d1dfa3242048c15f074a1bdc68b8e2706462042026c77f14222854389804d138e1b9c7af88331cd63a84670859905b2281c29984df206d01363bf84e30122258402683f5142a27a41c4871314220ee40708933057e14c4377901d133a2a844fb8489140e198423c885f0d2a0d24301886f13652a8628c91c50c0a018c3f587ef1cd61ef4776874287eb2a844f4404d89c602444b0889711260132048c4e3142a1c4c3bf8a111126225c2c8851b1942057c64e89331b521fac3f787f70fe20ee473587bd0ede2024377901d133a0af402f8a7301e602fc05481af0a9e156c2af8ce9140e1984479869313ee18ec296809107ea200a674c489207e3e0c4fb4cb7877211841ba89b2993b328428d8a150e261dfc5088cb713d20e246748c9d0e8933a6330848f140d32dea1584e2994328544e38f5f10663a846d44c9186f2284a271ca151312138656387eb05b2138c2708f1c9647262481189c695e30dbc4d94aa186e6284a3bfc77f0fc30dc44f4477f8fc21dfc4c483a31542225c449809e8eff1f84591877f23ea284a3f0caa115e21f844c44af1938e061c550877f14261d841b28a148ec3224c44b876095431dfc5098aa112c22bc44c483a3105232844fb8933238a01843f787bd0592123480e8a07133a023ca118bbf04562f12578caf1164743c450a4af1830e0e5476a4aa192c21dfc50989c71542224c44b8af107563242578c9c70a360d4450a8a9322992a864b0877f142623544c4477f95421dfc3f089608eff435455090fb142a0d444e38a930dce053427a89330c9e2c044d983411d061e6c3bf8efb093e27da550d0d51312271c8118445960a285214ec1171e6904b60408af081e314c48c58aa1088901ae2c88a01025a276467489c701e201aa0add1d1140d01ae4f483ad02ae4dd43778e63133a0ce419a89b306920b9c9d6815b14220aec03581cb28164744142829d140e4a4c6b98661142901ae0ad8a1102ae0eb473186ef066a0b9c9d68339040227a44d99375133a0d242988893112e032c035916902f600fc0888b2282b7055c1d68e63136632dc4f440f1825a28044ec8b21131233b44998ce9138e0eb40ab8893112e14c49ba86ef21aa42fc4ce8a1102b6285415e8a130e164d4c3f587ef0fee37c43e58e6b0f7a1dbc8278a070882122407889f699db33a490e89c699d333a44c48b21031a054c1d989e9035e02fc06f8a0719da28446788dc9142933c6373838d22e244fc33087eb10624d5416c4ced9efa28547348a131d1239b49a94ce999d227a41c58ced126628d45038ce11fee4cfc50a4ced99d227a42538a1119da28541da86eb212e123c7ce865f140e22fc5094ced9fee1fac8e284a113ed33a67248a15072e39c44998a351fee281c670c7eb238a12244fb4cb786fa39a45094c9584065022110c229044111161d2853121861d3a065c0af088a06440659310912b191c7e4488f8bb2223a3bbc487000903c628c806301e1056e0ab83990dde0ce41018a4b27760ba49f0857d155650246dc8489000904b6500812d13b21ddc4f4815b11230dfc509415b8eee224c44b8cb70e3615f416e86d31b9a1b9418e865102b51dde4b0851b0b221bbc7248a151122284c3bb8e571e364f2c0db80bf136624cc8b687eb23a24074503899d069a017c8248a111ce64d023bbc5911122284c3bb8381136522461cc871b21c23b8402e477787324f8416e833106c6) (ReplayFast.packedGroup 6 0x3ab46fd4667871a44fa208c4112839181e647870e819f147c2b980cf016a17ec30345ed8bda199a63dc1b120d9315636b91ba94d31c9495049e98dde31f2469d29918a903d607a909891971bbc46942db85f60b6a407c3e1101d07be18981ee8e471c8c53446718772232a336c04d13d119a633686690ce200142e14c73a0e219a4336936f000a38e2627ccb105d92dee36893c68b974b1c7fc45078a0e3bc216dc21705b5012e2e5804a8f2b1e5439a4b77872a505253ecb7714fa03a47aa493f9bce24fc95140e781ce2dea5a6c117253d2d267da820496470efc3634a6d9fae2622407c5ad0b7e203a339c3bf0ce603442c1473387c20f8c3bb46c78d8e3c1a325c6d11d2e15ec76e871b0c961cca191c3ad27c213541d691e314da080c70783228ccb0d2c332432385ba478c1d681d9064514f61c5853c941f14c436c813b23b6488c0bb9089141d10d636c843495f70d8c89e836895e70eec94093e1088910d6799843495e32d24568c44526692a4e748907c949707747a2450f871a31ca1d7c2851b750cd673a931a826b148c36c813482df017c1a7816e85cf1cf400285230dde054c1d7833505ce0ce425f858f0a1e3c6c0c6873d120623b4705807b20c926260c683b3131110d636c813b2446476c82e84350dfd28de338906e941f10d43814989a7a241ea40ec4bf07f215e46f3881c91db04cc09c80da88bf0e3482042e58dde38aa062c0c50db2063425f858f0e360b942bd845e91bf06c486042e58e360634910858f0af6063425f8e9720620104368852305ca37348518e01257e3b242e1860f0e05225e38a8ef888bf40c422f8dcc91271bbc716486f800a456a41acec923bd203e33a83e321ee00123e0c4fb15e51e7e22e80b88f0f1bbc9db45f98bf237a2383c6230e0e42323c2c15304030ee419a833905be0804a0e42e58e361ba417288ec8ec3025c151475d8dde292a3a4cec90e051cf606f93f08e1b0ee49cf46998e02377c3824695875a055c3778e6318f518e6377815726960cd2314c18d07661fca30bc6cd1691164e09b93ec876f0edc75745838ea61d442869394876f0edc2868fee8aff0c9c520454788ba11a42b1447f822e3d92222c683000a3a4a214c61720dd0fae75c906e86af048c98b432d83fa3ae216bc6050d29093e37583bb0ea61a0c00293e1146d08ee46f854f119906f61c6928280bb23cc032875d0f81013602e8897112601345648988809b06f4868804d140201741968b4f141e06f427a89330ad2224c44b89d9030e2cc438c8645160226cc11d89c70ec22a4c0a7905105ae28548e187850f1a1c4c37391e70f3e20d43a48357140e197c12784470c7108ee86a81bd809a280402e832d169e283c2b4823b277e28540de933d138d06f602e8531169e0134449889702ae0e6437791f321c21bd47ad88d3067206f42c18239050a38e421484b7050e4e1a11dc9d900ba0cb45a78a0f009a280411d89c707af41447409342865b0fac1968a1307ae271c2228a151dd220cc750847f0b9911161f590db06590f5e1f5910d00b90cb65098a1107d6392450a832d126611144e3839707ad11fe02e804d140207049a18a0e888b01345008e49142a1c2c02e85310c7a15c40ab86ef23e60704507859926ea1fb43f8899d1046202415e872d0d2e0fb635d8fca865b0cb41f5423b93b2017411d80f1141e138450a43eb90de284a1ebc39b1266284c0268a01142218f432c80b9015630f2096c1bd02590db60ab83991cc50cb6738805c825b14c45808f611eb223c49d0812d20b105f60aa817c8647379c1b685c2813f29fc04f42a5a13e4044953415b837a2bea02ec05d02b606ec70f805d02b606ec1528e4714250a9602e815b169a285415283eb138e1b9c0c68a11009a280431e870b0ae206ec9f2912f1266281c05587c8854b2844152832300ba056c5a683a70376149c2a38a9319b90c8e026805d02b6164c25a42a580ba056c5a68a15009a280424c941f140e271c54984ab208227da0adc98902b60c8c27a805d09520a92191c15b00ba15dc508832d13b22aac76385db277e28540268323126626244b0839b215a4a344ce81810abe017c15e83d709220fb21ebc32312660af44b0805f02b6017419689d91312052c4fb83d70a3a18148a089b3069a3bec6e1873d017e203a196c15b088a2624191893300ba056c4b0814b1126225c81e878708fe1dec503849113ee14740308e5d167226ca191c05d0afe056e4c4832d13b2056c02e84a900ba18a4152c93312c227dc2948323092e281a0adc2a5009a24cc5098a010156056a1ebc9f71312258402e8a070a520c8a152c32d13b20a9402e432d94260cb41eb82c914210f5e1638698865b26240c38a130e1a0134500857112c201741eb8933065a281c34c849714211a66499804d140218f44c481870e1a15c44b0832d140e01749ab8a1516462b1c88488211ba10f5e02e84af00ba12ac50889f700ba070c1eb8499140d0f5e1eb804d14020e0c1d083a9138e410450a462980ba070c2e642a583860a922c9c1bb074e037c830457f8aee4ffa188c6eb239218a20adca010cb202e43218c4c80bb164c0ad8961141e146c0268a0100ba0e74898893326861fbc3bd8311138e1a64856899c86230e7478d815f0dde43fc19c405d8b26056c9df8a1512c2283c4c48dbd00ba)) (q (ReplayFast.packedGroup 6 0x374a70bca1f131642d44ee48f791ee216a682ce17123d1056682850b082a200a682cdd3090e157c6824eaf8a5a3aba7a3c6ed0a5a4c9a6c8c20b173d2f3e6958d9104462f3a7a2c82924d53d0e4958923127224d48fa893a9e7b267c4d18993134a47d44bf4f378432328a79ac51b00be3eca793c927057a26da786cf0d133d3c76207841309692f266bc8bc901d630fa786c9a512a625fc6de89909e0f0c84783831e9e17146c0a593251f451c3e189870f09b11dde00280d50eed3c1e189941a9dff46bc9a94efb874a1d3a21cc53102ae3d6c516843902f53bce1c1874e9de315f47ff47778b5a1dda776c1c7276514be06e852e9dd31b4c7ac8b011e7a3b3c766857d25d504b6298812c9dcf0e6c7d48e8b04060a4c85d829104a61ccc74844e38da6292a096c4e302593b8e6e18c4e9dc309e434948b38dae0c823c2c0b9186914be20a81fa80e3163c53f852f1166054c1dc878501b65074284807125bd109e25f86d12062109c3814edd803e0f7c818814482b30e9c0ac4ed999aa332c1938caa9dab2dd461d822f188d3b461ec8f6116021b4c3748ce923493abe3768f969d5b2ff45d391a89d5714b411c4ea580be0af453947498da61c5c38c91a5147a07943a44c9581c632526fcc0991bf1343e01d8d0e85cf462c173411d8aaa04726e2c0f91b8917a611685e8885f10bc6fd4b0b89ae2c2a2eec46f0bb9203e2e0880e80bb147402e4077874e01da1fbc55307ed0476262811c9ceb1bb47a14a33875228ca096c4f50259385623183fc8e471c8c51e870281b7037c00280da8e4b1c948574c21a24a1164412452f8a5e39d2208c153252204c409b80db08211e0e1c7878295873f6c7af4277838e3852110c221240a3082138c27104ed0b7e0ab813105be4df23c1c7a30f0637c473585370a6a2b0a751d0b5131924c606f89309d1b072466e474b8dae4322196c6eb20fa187c74686d720ee1bc43a5832c855b0ab44d04af198fe35ec2648d8295a31bac56886c915e13a5603286051dc53a4e6d691af14493a1e03289e29d071b642918de4994f07f49174211845608446534d1581363452740c3a527c2430a73ecd47041a2f4273bc98713a641444e040158d52005273ac157026e01ec0bd4e71992a334c031895c9bdb426c6f686fe99eb33d44aa833d12ad04a601381289cdb048c74b88e09cc72d545af844f1575397680e898e9c9b0304982876d1c991d5e28a80630ead3936055926e9c6702ac5ba47798a3a1de2685c6bb10c5039e0738b7499eb0d141a589a6992b059402f8cd294ef1c2c38989de8ef315b409383e70ef23d3a53ac51d00c23e52516c6ef02ae1d741d68c9506710cb61968cf48bff28b42ff4a538dde1c141988f9114a5293e0af900292eb25d44f6427784ee342a526c68122bd28fe2b98f1e8dbf14ac2b9813b0dbe2932517c33f14e9289e51391eb149d17fe2ff8a3f14ed17fe2ff8a2e83170e541cb89bc82b305640c54a2f9d4a28ba715c2bb057e2492710d01d1341385e4938b59126533063308a308eaf15b43ab4b87970a330420d8cc2822b2e1c08a8cce9c0f11ac63742fd801600e417e4e038bbe196a6fecd9f1d9239ca6fcca91032537ce83a8e90961338e45844defa7a645942b14de383b60a548bb4ddf8022442a6e5c5d30c5a076c30f860d1d9245fc0f685c31d22002439184589b8f026c78544038012100a6e2c0972019370e36287949b8346ac6dc80b89b3f176c87e4d97a2c21cda6c4c00b02c535ce0038011016535c628692f89adf026c882482b883212ea027c04f1055009602480249acf2b2c90a8d658bc61bfa6a8cd410e71353e13e942689cb1bac272906e9a8315348154d3f839634ee0a981ae9a6f41c41458f9c8357073c0d54d31839650da68dc3a507a525e60b389789a2b0a0413e92311a291dde2df83e3088a1dda0bfc1dd02fd34569bb87508097106c0254d118bb21a0c00281db052e1fa2046c0110012023215cc2b913dd21b60eb886c9a1f485c0f481ed0dae1bfa682cfd7035d33ee1b086b705e51d3601d804308e5019e27f85590e990096012806699eb13dc27c8601217933b64f289e313ce132c33641a5834a07323bbc3e10eed17a620d85e899c30a3c1e8412982ce04a2436c5e30ce91e8621c869f19c117b634d90468bd300a42e4886d228e17a20fac1f50f4217b2674c5df159533862f782411efd17762ee903a99a724944a98061132d32de49b89fb00c22592658c3291f4d328628b8f4e92eb4b6c4f8496f92de40cc4f0838d137925be4e889f1072626fa490c92112ea018c4b74c9d8bbe2ff2648d02313952fe61d083d297e32fc4501864314392fc631f864114092f6e5ed8bf109922fe2647c5ab0b721952393c6350e4d19fe030851d0f7a1dec33f4a4d949a147c2b9925a991300c47f480b292fb2d2428f85731caa1294257810702223222276c6f909d925ee3208c4c92f325ec4be864312f125ee31f864112f532264129125257e2062560c53126be1b4456086b518a531ee1cb930e94a717d434c494d8cc245124a0ca53128201944a64a5380c2017c529467f9fd63b7a29cc51d0dce19842048538813f0e8c9f0858f013d185e30b867f0afa36e46e6927914d21b6a459c13105be3f020c4c8df031203440d881531cee31ec95584f7116531f609b92628e1f) (q (ReplayFast.packedGroup 6 0x210415f889c91ef0eb474548c38e361b44818873b1c36428a191c2dd063a0eb4191924f111d22ce1d684ed1cb11c3e28985670b2e1fdc3d482bf0e1d22b60f288b28d83188c29686c11d92329a408c34f0a26159c2cb87f70f521fac784838d029a4d8c1e582131f1d1c3e46183ca8d833b246f9872289c30f7c8c18b7a89ab0f4c46a81c6899f07049d9435386a632b221cc1cf03590fb61288a6c875f1e8c3d387cb1d4247821d2c25904de358a1d1c3a31a5a098c68343a384be09d46b143999a8a08345e6436d86ea0dec4e84357931e26541b78992866749547bd4317862e09d41398bf4862f2f9413c8c9a856320945e38a8b174d0a8612c8bdd0992307209ec26d04c231dc2648d4a8123123c506406b81224354035815f074604f437788112776370c8548339075e0bc20a3c98b12ca28e44ee406b80d6051c0ab80911dfa04f42c893490a623d6c37a804d18c2180c35d85671b5a20043fb87f102461dbc404817b00b6435470b82b70d2e09e407941478b22071c5fc40f1828e096456d409f842e2f9a048c0f1203a027c07882a1059a48b4048813d131a259c28d89df14422b1c7d742a18122027c09e898d13be16440e384e11a362882078c0f1012204f44ef82a1114a0e9474092430f6103c604f82b1027a02447a683a31442013437780f1278a470418b8a0d017e4cc450e40f181e23c6450e40f1809a259c6d687f110121fdc3b789a31272017c157856701e609e434b8b270c0649a44fe409f81e2024451082b1009a159c048813d13be027c75142b1827a024444989df05430dd44dc427784ee099c13a8cc484ef324c1378c9a827b23fc09e420184f2361209ece49027a43d42c88eed06da04f686a82010b22322c0e38f1b027a1c6c1cc916506d209fc8704201827a43841cc935f1a8610e40fcc357009904f686880911442164450e813d0eba259c6d487eb2236071c78d80bf27064744506413d812228744dc8939134604f44b3834d1d4a3cd405f814b1e36263209ec091134626e409e91890de904f60ab81e1161e348458688c3009a14943778f5b223228b206acbeb04ce2f92048c091285603541d280911a3604441e840d584ee03542c883a10d8103561d082010dde04f4048827703f215ac70b863f009a36b44a883790fd61fc416389e11cd6202415089931f7613ec456865f0cc23ef406a89d6854336b43f888090fde1dec3de86bb05623a544e9852d1bca180c34b4201827a07e42b58e17009a18fc2b58dad06f21fb44f088231fb907e60488399221e0e649f08ee7027a01346d687ed10460e043f888091bae1fac735839927c21bbc04882770ad623dc5ac8333136e0b1c35d84d5040207e45378703147a094c15088ac84031aec4aa89b71b5a1fbc3bd87bd0dde263c74a89ad0a5a1c0c250820084ef133c048c27701220fb413b83a31e310fb613b815f07461bbc7dd813d009a0fb43878277013e2894533c37913b928966d687f110121fdc3b7863f06f20adc512869713c225644c986610c0a017c53343ed84ee027c09e804d21ea36b43f687f11bae20246828b59070226dc66091d1136109de2c883ed038e346c2c883ed038e15ac13b93b30e523d0c4a88eff10522adc64a8f449dff1ca42c8856b07da071c09e804d04ee36b49d989511e861fc440487f70ede385c31f8379056e0e8492989e11326330402f8b2714cf275c0798eff13a50fb607883ec8e1f0de449543eda1aa0fb22b7c70b0ade0de431f89dc87db04f40268dad0fe220243f6882304ee1ca42b585910a620db47a18e170c7e0adc1bc869713c2180c3858dd11bc909de2c883ed04ee04f4394910d11dd0fb62c883ed0e1e071c1d092528e1f055c1f6838106f24dd44d443ed87421d3c1c089b70e1e263c30289ad0dde14b453383ed0e1d23be1c088ee9e4f20942198bc69e17043421d4f079bee049254dcfb515353bfe24491869df70a0413f87329d6f18fc593413da1aa04f2413c51b0a32257209ec13d104e38be1c089b6904f18fc09e8efb05ca209c38583811375209e2b586bb104e1cb2533c56b0666209e4138ea126a51c3e4db898f0c7e3c9c77f8696866726dc4dd863f1fb908062b58fa30fe2202439486590c063b6c100835d1d6e2092100c9b7135e49944c7413d8666148ca14815f0db2292c377901d040204f4783433386661c3c1bc89828e1f0e8439483330db246e471785230ad6164438781c724a625447a18f0714ce3cf2387c3a10ad60ccc71791b91c2e3a0c30182c712a23e8c38787f11e9e0ac4404863f0d2d1c3e36c85230dde1ed47c8870f24fa0c8402d81231e153d3e4bf8993216a26924b4c9591b7a26f23cec79d13b9108e0328422915b402c37188ac92a325644a890b512d12d664b48b59137521be06a886e9e9b01342b389df131a42d451047778b821dda777c955134e42944c7483d907a211c72f89329d57184499445278aee149c25a4d438dfe2a647758ecd1d5531ee2ac8553222e3dba630d34912663bf449a8567124624ac85a893a97573bbc8d245358a6a31ea533c12300be3c2a075c0c1129903a6103834700be4d02073cc6101ce03a40758bd88447350c5d5822319f129765338a5d1b7a28aa74fc39328092d9e6298e9f06b92d56308932e87eb0fd43824ad596ce2d542648ad482fb01bc0be4dd38826) (ReplayFast.packedGroup 6 0x6cc0028b2100d614c4722830b1d76048c0078a0f1da201342898ac9114e292c45086bb0add003e0028b21002e00141858e4500660dd4007401791022b22007c87902b1001607985bb0b5a001432b91970782005c00e80f30b7616b40028657232e007c432800f1c120bc200fc017058e022a002c08b091e001200bc08b000a123c09f8899002e221c44680f3113a1ca4a228dad0fe220240458005001e0f8c00f85c107c221bc243865f251d005e443813f01e6065c2d685bb0ca622643e6808b000a0f7c007801f003a005c44e888d1152229431e870b1b3a125444585190b2a0f9c48787ed22d221fc4118dd105c9065e3bb808a827f18dc04540f39772022e045889901e6125c002408b81e604fc143819701162134260880f1085022e1438887032e0a1c2c8808b001e005c07985a3011204fc260880f039a49b445c4197850e065c42b80f30b46241c09f85910116003c00b80890e1e49b20cbc1970b22022c007801701e6168c044813f050e00142df85c10b5a28dc33487210e66345c0d2819f24da222a0cfc84d06e6212a0cbc0f3000a065c0cf885726de21520cfc1970b2203cc4a8808b001e005c2d18089027e00141ef819f20624dbc5358837120d067e045800f002e03cc2d18089027e0a1c2df85c10b5a2474482866924da1ccc0d28d16832f03cc002848d032e131ca2241978b22022c007801701e6168c044813f07be1364427885510a224cc42983e7024e2f2c423819f210e065a26cc88d09b203cc2da880f117916d609f85910116003c00b80f30b46022414383df0b6a01841f38b890e1f203c0e645b581e6222c2d1c4930009136609f8287110e130628d838f262625ac41987450cbe1ccc05f886105b104fe045885a81e70a1c045800f003e04fc0a0885b0982073c079885b108223fc0078017010e0b4c82d887681e7022c42d801f001e04fc4208287028213043e6889d113216643f888090fee1dbc47f800507c60f8426c8a7301e602fc243865f1dc11366045885b003e003c09f88410282130400283df00b60184445852d0912412a260c89d1082003c00e80b30b7616b45128657111a16d41e0864101562b2c5f08c3902ce2dca1bec2751a2504fe2dd85ad07be40c432a828711fe022c007801d016650fc09f81cf15ca331477d9426850f21a4007801d01660f8c2dd84c1003e16b400b85a3050e2c541be84d9163a195c1e044d98b7616b4536437d8b46001406f83a7002e007c00e800f050e2c547f784fb031a022c1ef85ad03e20df40a091ef0a9a04921bec5ad001e07c400b801f003a0a1c58a88691dd2168c00280df074e3fbc28684fb102a3c6c1f083e3090e197c1be83df0e1e0c5438184d90c060134454883d1082227445282b71d2520f648a891311ca18fc484470f90d216ec2d68017003e00740078287162a3ba432a85a31df602cc1ef91531a8216d6420889d24b22232143c5a3074e003c2d6828705e342b40f6428790d216ec2d6808b0b461c3c32a93ab001e001432b84890f9a007c1ef9031028213041f18b1d01be0f8424383a7003a02cc2df85b518420b0414386251eb21bfc178889907d21aec63a8eef10791c3e007801d016616b438745a3801e007405985ad10e2168c387c86505821c3a2d1c87110d2003c00e80b3011600141ef85bb0b7e007c2da85ad0caa195c8188a250afa01340a081c709120f6416081ed0c4a3d642d1839b10e5168e002858b07be168c397943317b521ce645871b15f521c6434800f003a022c002858b07c616ec260801f0b5a005c7048b151df621cc43886550cae1c6c2be83d5144a37ba439c017003e00740078b150b5a4ed40f64871801e007405983c090d3007404580050b762544164880f092e071ca1287bf9c120f42387c1ed07810df69ab800481170df4045800507c60f841e983d9051221c21bec88710d2022c723837d11321ca4002858b14fe003c00f801d002e2104893888710e651141c590eb11521bac7d68a71113a1c3c43d437d8116391c44c87cd0e5200142c58a7f001e007c00e80170f7e449c44188a8811700142c58a7f001e007c00e801701161efc0da81b30f9a2264893888711520df4441d4450a262b0c39e888286fb003c00e8017000a162c53f801f224e1efc454838d07be45341be851311b621ea045c005011623d49ab88d691eb23d404581c111320f7c818804d000a162c53f800f003e007400b912710e6220c9b4944291eb022c0e087cd000a162c53f83df001e007c00e80171c92235c81888f491af022c0e08917001e16ec2d68a3903e2235c4a88a6d8caa0f0251cc7cd000a162c53f83df001e007c00e8017244623d602688a91132144c89390e910e5235e2d685bb0cb6003c0f883c08117022c0e543c190923bec412408b944a00142dd85ad092e167432b808a82db14c483c408b800a245c24884970b6a05b477d88490fae022c00785ad0dfe2cd40f883190a1a4172045c00f002e08f4045416d800a245c24b858b14fe003c00f8865147248d454b87390e6a05b467d86d30bfe0f0476e88f50e660a4446b48f58526235e47f8d391ada2de447a88d69473001424b8a2515ca23fc6c24a258916001248bc00f003a02ca1d2c3a51aa6098c6c248e591ca1b9c48b42f385e60c7a429c8511266214c7ec884e92a3123400248ff910e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1db486b89a116aa007c401871927491156294857709a627ec1f3856d1396055c7ad86f50baa1aec45c88630e721f6c31d87c7015611522b6c3e70ada0dbc4ee871b0e6e1ce435d863b10c61f543ed8df10f8e36ac2a0845089a70e3c2488e4d141513462b98e970da240c474c873500821c6423184d32145133e101880e869b285c49b834d099e287c49b8965028e15dc9bc84ab094a262c4fd8a0309a226dc8a0936119222772268c36f0ef227747918a10899f005c4f6434d942e005c4f693f3028f0dfc50e40e99ea6262a00bca170386005c07481bb143a133c49b40e9943e005c50e870b038624dc4c5834d13961b9c2688e5b028e0304505839b12ca24dc856849101d22682268ca1d126e0704267cadd09a10d3600b8303143a0d342678a66869b070c00b83031316287449b8529112644243778705009a1aec301834d093a13465018659017224621a6c52912ca24dc65b89fb08f21344505848b14050c0e7178a1c802f287c5a7857712ca21ec4db801706063b1c4c586bb069a4ba44e58e4f26be28421a6c13d134207841a68d20802f005c43dc89b109d1e5e160813c8b971e5c1c6914a8b270eb42e583ad248d09c64db837b13d909ae41291250c5a3f841ae8321136d09a66b980b31082026c1b4417984d609c4134415382a6164c0bc817d0262036c9e18020866b262c19a837113b90cd629881530e360cd41bd89b70242164c43d49099b5a4d0c8e28a1114060fc44fd4335836224dc0da8a1713420cd4483c37b136d0cd626b93cb1422272c6d6838d066924164348702920704040b84891912219b2092c125153523fe136826f18890a8625482a091fb2fac1378bf491af235c26dc4db04da09645b648d791fa09b413088d691fb2f7c12c8c1902ce2f7247acbb704c22dd2476cb751886304c3c48c4691cb2fec13c8cea827b04f436991888cdf116433748d79a92059c63b44db96de09845d6413d9bee11c447285df243607b43ad8009007e136c46b83d1009a04f41ac845891af11c447285df0eb623b46fb921b03da00fc004845909b6013446b83cd195e3d642308ee291db37dc47285df03da00fc26d921b0e36013447688d7079a365a476c47104fa3c6477448e5960211c241cc83904da09bc6208c4b09922f8246dc71b2452450a46bcbdb04c232cc63384c9197104f609e8b7c90732bc413c88388543127432b413d827a0a8441c48bd86621ec41898e3e8b8337dc8bf91850b81032605880c885d7047c1af90b705d50c8e31985c282c31bbc0b08338800b001419148b3800a22ca360c0050d810fb600283ec9173001463d48a9800a28ca06cc00501b110560028414914f00147784159800a0562208c00508210cb6002832c8e9300143a44723800a1c8a452c0051b9522760028de2913300146fe4895800a37ca446c00516110fae00283ea906b001441a488b800a2a4a30bc0050c2d06260028188910f0014591464b800a192a441c005127d21fe00288ec90f700144c44135800a04d240ec005103921e60028f1490ef00146194873800a2252438c005166121a60028ec890c3001447e485b800a240a378c0050de11b1e00286c687ef00141fb4857800a3da242ac00522b11fa600287e88cd7001433546db800a1b6a429c0051fad21460028b188a0f00142834805800a2012427c005167121360028f6c909700145bd45cb800a172a2e3c0050b8d1b9600286e482c300140b04847800a28f2421c005201d21060028e0e81930014064461b800a186a33cc0050cf119de002867690170014405483d800a3dba41bc0051e5120560028e4a901f00147484803800a38e23e6c0051e051dde0028eb88e8f00146f34733800a200a388c0051b71170e00285c28043001401041c3858e070c1ec470f89ae2b0236acb9519de085c67f466984ea39f2329c88f27f918de31b8d2904be357a31bc27504c6340a2f8cbcf0be208941138bc48be33cfc69045c19a82298a2dfcd7f04f230b22ddc38106f627ba2dac27504f2300a2d6c2811049168e1c0837b14a915fe6dd8f1b23990cfe2bf8995067e26fa2bfc349067a26422b7c5310e0511d65998f81159d0be617c857e8447088c23a82171b21136600284170caa16f431383ea89832b7405c43ff87c2303413c8d2c87c309d41f043e3993e097c65d43e184e631321efc291022509a6691826b04d235da1e0c9e112d2260a185cd4d04da307a179c0051d5e38e2178cdad1d963282172c0b510910a1e0ed81d72249077643c81db03ae07746ab830505ee346205bc0b7105d07d63d2877b0f4639ac6f88f731ff63d020d2c0050da9067e00281db2205065e1398d02825b001403586d31eb22c045258dc30ba62dec77491a5027e23f411f86490c5a04b45b08b431d6a0bca096c0051eb201ac3698dc31dd2469458085d3027e08fc52588fd0c5a18440968dc116c104fe8d2875b1a3e07b2079cac313b9022e28b85670b2e1fdc3d487eb1cd63c2425e814d068a1b9c1c68e6126c63e3c1e587471e0a1c440fa4033800a226c36987351b3e2dec5088517003e285c2b385970fd639ac7848ecf1ec61c044e586e31d9205341a28f5f071a0cac31689dd05aa308a00fc0050e6a367c2bb85290be100764c58965143e36f41c789cb07fe048c74b831f14220b742b38e16802f27741ba89b6801f) (ReplayFast.packedGroup 6 0x7625284a700ee00dc04889eb13e200742b5848f0942279c4f185950fd61fbc3e58e6b0f7a238c4df829f203a256c479899481230dfc00ec4a7006e129403b801d143228844f780950a9e15e450980910ce227346d686e7071a024a04ac01d094e288401b8095012319840484095812a129400e84a700ee27bc01b82b50192123c0c481a701ee032c07941a7894e00dc00e807713de0ad4510804308e6157c06b867127ca0ecc4e68111071a35e207bc1d710a607c407b81ec8313169c2d484a10bb2179434289fd1b0e043c5e94095894a0074253807713de00dc0eb80af01620ad442980950312169c2d4848f0d0906260eb90b323ca03de0c4862901e502566c38095020a2c6c06b40c98b1e177c708865516c638040c680d6803b12942be80c90b820074614803b05862d82064c01d01ee03242358b608193007407b86490bbe18ec2be81a7094e00dc06482b504b6075c1b886d30f2a12844e982650ace27648b982c303d909965938861132503de2be81d70e721cd454b83a507f203dc05780b110a5096e064801d0afa096c0d38db684b74b2406441a78e3606342818c228193032400e857d00ee129c7da85c1034e02c461441a7935600dc247897527ba40c4736814317c631e413284a104b609ac34940c9803a15f403b84a703ae1b4c4288dc30e6e1cd44ad87190bbe21844ca921b2422128474388f4803b03442be80c907e6158438d871911be19c43d5866f003233ec1fc801d23360c7a00ec3f30e321c6c3d584d3094a075c38b857d01a203241fc87350e2219bc00485df03da07f4161863b0ac219c400c8cfb11be129c03b801d05ea1ca422684c7024a13dc27c84fb0a221fcc0d38297021a180430183ef04da35d46b58d3d03e60c9c4e443ef98a2310c61b8b750d5a0fba269c3f30afa034406487190e361eac1fc84630e690fe62ae857d0e5e1b7423984a11bc10fce2be80d10192163c39c8c170e6e192418a81590f5611649e9800903da0b0c181cabb04da2cf20acc18d0766450a064cc29001219bc38d818d07661cdc2bf836680ef075c0db83a702b20b1c0648076855326b4302898e84e327fc33089f484d7201c3e58e6b04d627ac50d8a0913f2512c204938311a2276c05f8f1b139109ae4068ea1100e1f2c6d68a15140e27dc33085950a662c7a0f9c697235e0b620cec82705b103ce06b89d106f227ba06bc37f01170dc44ef405f94ba25c201bc01d002e01ac4e58a1f0116013401b800f21d6262a01bc0d7143a38bc00e808b143e005c06b896500d6272c0268a1d00be0d1c4d08e6f131605342b38513097a1b9c44d8581074e50d4160935315861fac3f789dd1cd61f7c3bd818d0e4a402c203865f006e016c0b58123115a1b044fd8c891e0a09ac50581e301be105201bc89b0b223aac4078037097643e425c40379d861ed401b83f310d1017e4b2806b139639bc4c5814d0ace144c373889b074e50d449b9353223e2b0c7c789fb13ba016c02f818d0e4a268416086231d56203c0f940d7803a005c06b812d136d035e00e80170116013417a814312ca049c03589cb016f0d04646408b803a005c05b898b001e259404589b7143e01ac4e580d726be1e7206bc08b060502de00e8017011626dc03589cb143e02dc4b2870f143a15ac99e40b7803a005c03589cb1b7a287a045ca1f003a005c03589cb0116262c21a8dbd12c9022e50f801d002e01ac4e5800f12ca146c0458a1d0ad603cc29186d9143a003c4b2851b0b1e226c03589cb073a06348b687ef286a1c943bd89370d3a268439182c10a1a1ba437688691fde207490181e501ae389432c882481170074096801680674f4c154401d803a27b2002c6ef0009007650f889b006624dc1a68907003a277404589650a36067405b8ac30b2e272c3fb87a912ca09c44758e20816f146c57485670ad615a45088a1d14063a5c09180e9139602dc7af40e987f21b6429184bf02be3a0c45c91170dc9022e428898b216a15942b38f1f1421007650f84d313961b9c019893704e2241c1a6856d0da603a44b283450a3600740628a11102236b404589a10fee27ec3d4862307960aac0f940e989ae28442b380e88adb287c3738033126e09c4483834d113628749dc896510a210d44c58e6f1421134e50f8033126e09c4483834d0b224f2c7698455875a3a3219ac6ef0da6001616e831f063a00fc002427187120e341c789dd13963e4c4c540e98a2643a48ec898a806709c450f8033071a134c4e5403381d200cc50f845513960d144b284351422144c2b390eb229a2b0c4c58a1d13ba0cd475f4455943e00cc074859101c6226c2b681cb08aa4a1c1d682d3078d15b6377815f149e0ee427689a1069e2594038940888ab27740cec77d131503a60198a1f033a272c48384d308aa03a2269c38307120e3c4ee8e65131511563d187a71cd63a844848fd5143906764838a1f006611544b2838d033a28748a684350a2628420cec38d033911561c686e7277228740cec9090fee1ea4074c2b3079500ce0198a1709a2051a019ca17033a0dfc50e8a1f113600cc074838f09a506761a68017142e15b450e89ed1422287c44d8a030ef206744b2887b08aa26da0ceca1f0ef20654071816503391de6074803392ca241c29480328adb005c1bf89ec89a714a42bb849d091627ec50580c1260a)) (q (ReplayFast.packedGroup 6 0x26d40b780cf136e030c4d389b90ad606b44aa867301a203849f884ad13760e0c4d489ad0dce14648aa41ad8186269c1b9930113521fac80c8e6b1d1226ea0bcc16f019e12bc4db416f8e4e249c0d689b5037a26bc06789b70186269c1e18f6b0c9e15f44dd816f071a26a41d981591b9a1c6c41d93eb239a37fc13f8a9102f106f615980cf136e030c4d39343231e0dfc3f587f7017e26e473587a91eae26ec1c68f5f079626a49f88cf4835b249c15980cf136e128c4d780b9015606b41628c34835b033c4db84a3135e06b475e84a9113506b61e1836c82df030c4d38f5f10663a8406789b7268647144d7849f1359033e06189a70786033c4aa809102de26d428d82d90fee1ea40d68927039e0afc1e58385071a26a477a89ba835b0f0c067895502de26d406189a70a360b643fb87a90fe2202404880d1035a26bc15a91b30796197c1c6836d076e26ea0d6c0cf12aa05bc4da80c3134e146c16c87eb1cd6123c4d881a11376045c1df8f9d0dd626e43aa81a98cbe22fa0d0c6e70ccd05be0b789b10932249c06780c3057e25544d38491135a06f49418ef3137505be06789550186269c0b78927083a26ec393811703ba15dc9b287390bb6221a0b7d37926ce234a067c0c3134e033c4d4816f13763d7c4198ea1034226c40d489b5036a0dcc72389b883534d0c8e289af091226b20d0c16f1376198406789a90186269c7af88331d421c4c0d089b511a623648e28dad135e26b41f889b2834306d472380cf11a505be06783bf1f3a234a067c0c3134e4fc41d9873d1d7a02fc4d889b519e237244dd40c3818626dc1f789bb02de033c49382bf0342255478d80bf23a240744d8898f27061afa0d0c3ef137605bc78d80bf018626dc7bb89b523a20b9c4d89331136505be0b789a907723e74483416f878626a40b780c3136e033c1dc815f0b1e26ec1c481a1136a073c37785310f0e231c19c81a91362382c8b88c570fd6109c06441a982de0f0c06180cf0342057c37783b9039e1e1c463901d0a62163c19c85fd1f0a50220d0c16f036a25544d489bb0e260e2406189b7019e249c15f83b902be06840d78dbb0ab606a442f83cb0cc21e8c3d289b11cd61dec377901d1f0a1d0c64a84ee83530ee41a786f307d106861e189a913760e2406189b702de033c49382bf0772057c2c781a101be26c43308d9b18ae0a342bb8b2f09da37a20b7c0c3136e0ee40af8e57035a26a405f80df136205bc4dd8389288e19849c188310fd61f4423e8fc7228a14cc4d689af0b3212744da416f82be0ee40d485611cae26a40d680c3136e033c49382bf204a4b3414c8353197d033ea0683ef13763e4c4d487130712030c4db83b902be06e40d889b512aa146c06881af0ab6033c3f587ef1cd61ef4a25874313621b8c2758f85203a26b41548423131d033e8e29175053d030e0618b4d1375030e1dc80c3136a12a42518851135a26bc11d80e312aa10c430380cf00c238ca061c15f07861644061816f0c5226a214fc9af094226b20b7c7130712243c4d880c302de249c4aa851b05b21fac735874309ce19c40c08545094e26ba0b7c9550a3616441e180e3039e0b6472b87eb0fde26a4735877b07121c4c274816f1cb9030e061829f124d030e48986391cce26bc48480c31e35244e48986398772234c173863892271c6c484490fa3a224261b889a8920f0dcc4dc4905928a3e22479c14b071e0f2c71a87a30f4a150c735877b281e1d0a1f9c71f07e505869f0816085f322b4482420b84160be2270c4e120610fb60ed83ec91d70bd45b342fd80760bf241bc8ad106d237e10c8cb08d6f0eb474742fb9e0e2a6a094c2fb0251171635b85c48647076c19148d180763712456ca4b03b9224e83a81dc90f7493c5294221840e088217ec2f505f921665258a8c90230f9c3e187d5287a218a218c43110b21b141bf8966886312a442884a3102221ec44d9309058a224c03081bd177e271c218930c9137038c3bc808f017238ca449c85101c60f0c98482c51382331c1c6850f038a35e438983b313a521ee15988509023214429484a909460acc4f9806101c606f44e1907f011e26641a78bc48d8b14a42bb88110d8a1b3c6d987f290a312bc41f85291b660dfc49c857710221b1436787f2903b0dcc4e948118a523a6439a8f310e2e215a3f9c8570fb720f439c453b8a7639823e6c37f12711f1e76080f28f3b2c9412c8263166d1de60718e708e4f0dfc4dc472380b20082360cda722091ab61ae8c530286046c8b3463192822482304c60919fe09d46aa460984be098c68e45c586c21c9a2e0c5c115fe09bc58345c184ce09d459b459581720ffa2bcc6bb136626b443189ae8adb46c42b68669043608bc679456d8cd246c45cc8219172503562b6826d01a915b606a8273192508265c08b8504122dfa2b2c37313451446420836a8a072a145438562867713e419d43238bde0c8a1b6c36d13520dc44d544d38dde15ba1fcce3d0eda37c43e5901e87e71634318906e843b08745dd43ef822e389a116c21f045a089c684439588ce38ea1a0c1cb193d08b6116821e84d71f3499a42658d4a3d6a12dc035111e07c20d3c1330041062633c87dc81ef18b432d40cb87220e5452f40c99b5a26ca04ac5c50bd6086c30440938bb24f048598864812333d44ad89ab068226fa03bcdb713d5) (ReplayFast.packedGroup 6 0x8cc592819f116e1804000855b0a020a5c8ce83ce8c1f183c11f82d3061e2c941308aba8c1f139c592860f116d1886250846b0bfa485c11f8d6f0f3917f627f84f30e09151659284e784c209645544001839e00042734533847e1c1227acae3159a0c1e18381f289cf12fc54f827904c209b45778b2515be177c70a8acb04fe2a2455f80e509ce08fc90444e795122bac27e84f315da10ec20d892e80030f0c2738d6f00022bba1e1c46b017106ce0d98261078506de27a8d0104e606da185c261061513d613081b6823f13d429984f50a8a047c3cb91a68b9b09b460a4527982a096460e429f853e307a27ac11f0a8a2d821eac3cd16c105860c88160836f306c12f8c04823f1514316811f0cb2196c1648526823f047c1d383d107aa13d43bf811f036e06ec164859984fe166227ac62d0bb6195c16488e9023f18b42e6811f09e90ede1db8a04823f151408f85290c5a076c2ef88a510d21c1227ac6210bfa18b42ef865b07aa13d40e381db10e118862fe82c90a8a46a2303caa904ce2a8a2fec62d0b9b367c32b459985022a8227ac62d1b3e195c27a865a8a4f177c8d443d58b3218b41ea865b0bbe151406a853307ab16649208545236e17341ea852704fe0abc14082c71541149e13f82af1c6e070c29384f70502121a2e6c27d235116d61338c06823f0b248d44119823e046418f45998a8a15e6a178bfa8adb2c941308a9e8a8b151490d80b9059a4d341ec4545817215144a48ee48a8b2ff405c810507c514ce164865889df1be497f8600827704eca1d44e9845e21721aec32106ba017a273caef04ea2b5a259cd2304e630f2014c41b14b200a43b1447d84c22fba22accd904f22fba213caeb159a132457a430f827a43ca08ac279061e2fda04fc115242e109c04f827917d9109e6688ca9042e2e3208ac115013e32a410c8ce4813f000413c8d6f013e2da2211d3770ac50fc628084fd098a1c8a02cc4f709f601621f7c6090cd20fbc36a821704c633da1f7cb9504c62e721f4c5df27f90f761ee8c1f04f2357a1eec26304c231121c2c0b904890326064826107090f0e67f827318310ede0558938870b097c60442af8cb218ac3bf85db0cad0a963168e02853f096461642458b6a30e41398d1c8487098c62641b39832097c601419784f615b2064c197183d017e0f9805f055e0f6202fc2450366128c0f9805f01c607041e680b901922094892829504860a94126829f131d090e1a98009002218b412180868193017c07181b3094607cc05c8245079a07045a481430192444c004803506a6235c4aa43538c5a3822064c1c11692050c0268fb501c6128c05c83cd03ba219441c85e322420024704859d0b7203249b6424583e60b2412242b18a6236ca11dc23b17f90abe16481f2853f0abc67e429d806200e40bb41b383e60a7486881b3053e26a44c089a7204626ea122c3d103e5090e164828f1c12090c12286211bbd0abe15782b117fe089c5b742b184e631640728b96840329145208a2315b225b20dec201186906ce0d98e1f03e506ce0d981f3059e23a20d9c1f303660a7c02f8353037a39a44da8955131e269c33e89b8837b26d40f98353037a06cc14f805f01c625544c789a70a361a743bd87ef22da26e432782c9056106f614f81f3027a3ed48c281eb22fe07a42d58d4100160bbc8a981bc86a707cc0d9829f00be26d44d78955131e1da44d342a98e364f648a142a58d521a8c412429fa1aa07ce04889aa80bf02444d5892703e60a7425784f5036e056c4da806b00be25542b5851b130226ec87489a684770e948ab8b6083e7249c27a85cd037b23bc4dc40c98b6203220d6cbfd21662d820bcca81074505be05f8f9881db0e341e587a30f4e39ac75080e1a23a3982066cceb04ea327a064c5b90fe5030e1c78ff70f464c6a048c0910dd60dc406689a8812302444c089bb018626dc07080c9135a14648e284b30efa1fac32f866113523fdc9ad89b1134e02fc0b7848f135e0ad432081f301da0aa20b7c091078603844c089bb019226b48e287eb1fee269c3be89a9075a16441c781cb19b9032604880e1018626dc4dd89810192249c92689b1081a05bc3f587ed26b606643e280bf0cbe122424389af087a15a48f4416f871e362a064c0e102de1fac06480e102de1fac9a189af07e21c9a0b7c091018626dc4dd8981268a12544d840e18e4e033e4da80c3136e26ec0488981019e26c48968661124e4d1440384a5251e26ba067c9b5018602444c089bb019e03844d48b771bae0774268801f0922122c2bc40e18e36030c048898113760f0c72384d1038a12442458e99136626b451689af0d76269c4628862819f12644da40c3937602444c081dd018626a40c380cf136a42d459685671372173c4d940cf812226042518851095226bc4d68497054a26c2061c091130226ec1c780c3136a128c42889af092e39344d840c39376030c3f58dad1366077432593531371030e0488981018625540ee8ff7134e055c1d6837f249613b429889b910ae20dc38d8803152e42ba061c0911302059406189b51b7a269c1e1838f08a9030e04883c307ba10c2048c3c306da05e44da81dd019e26dc07085cf136605bc6d687f70f521fb43e287eb1cd6030c1e18091134e39a480c89af13760e3473083cb04de09b4848416f82de476448440e182f2))) (q (q (ReplayFast.packedGroup 6 0xfac30880570a9a0a8c07e8dea859b2a045d1405d80ba2772134cba3001a19e212dc1111bd61534272405d9326274c02e89d683ef4a944b341d38c66189c5e3401b852e2f1a006c0150a52077400d849d280212ac006401b83ba076c0eb80150a5250040e98287178e11ac188400d83b6075c006801b06220b920e9c1dd280214a400a81d31efa318a0e9c1dd0b7a076c0eb801b0b6e16bc37587dd09b21a6444a8849059a401200ac47f03a60054257883e83a714a440a40159d3a038c375847f2456125c29481d320de15347a8880b002a41da0e9c69f03a314a483b41af89c6213a0a2c6330d55040629488a880df01bc010402f897e00bc0268001035e051411e810105fe44120a2c1af007605142ac854903a24e8c4578b4b06261cec0e980f283a306bc01d81d703a2098c592827b013609fc1f841d1835e219c5418145005e12fc0008de116a22d1c5ab8a9515a6106c0b38976835f000425f8de1028a00bc2ab854908e6280400084bf1bc2398a0a2c6a7000213fc27987050e024f043eb86d3082d00be01781450bbe00042ab84fd08d6042446886a703a20c020a2c1af028a00bc27f84f30d4e044429982d2835f00bc35384ff09e614cc00084ff09e604f420b8698828b05141e9827d0ad905160a281af097e00046f084f5084e1b4c07941af95ee075c2ac81af03ee00ec082828b04d107de0d7828104b506be0178ce9028a4e8c2ad84fd09fe14040fb803b04b609fc45b827d035e2be4316823f0d4a4f041878ea72282072212dc145097e00046f0855b0ab213fc2798b2506d6096c18a93c10e09096e1308ab304b62a720fbc02f0bbe156c2ac84fd09fe13cc88981ed047e08c430088b723f60daa0a2c02f09fe0fa42798b4b115500be25f84c5005e051401784bf0002378417783150c1e07dc1318b25013609ec01d81d704fe240c1f842ef805e156426184c509fe140446382ef05ea00ec2c942f5898a130c01782ef118e12fc0008de103ae156c280860f0bc622ca12dc4c9157107de01784bf000237840fb88bb0d6615642a4873883ef12fc2628145807e0c4c0a2402f805e2d045a384bf000237845a885570a9207dc23984ff0a020bd4592827b066e2c5c19392d5138100be0fb802f04f60bd4592402f805e13fc28083370aae152425f80011bc207dc239855904b60d541e48b4b064e1cec13c84bf00023784559862114f60f9c53c402f83ee0f3c11e802f0bc648421e7c1f7274613fc28083370ab615642ab854904b60d541e4832712ae09e454e81670a050f2613c8aae86ab09e4556425b84f22a9a0fbc1d303ee2d2c27f84f315061c0a0fbc1f7164a2a0c25f80011bc2096c9d1826316a22d1c5698b4116ae2a5420d816706aa25ca12dd273063e36c20fbc03b03ae09ec04d87ab04fe16a456583f083a7156c2ac920e805f12fc0008de10c1d00062fe80011bee07dc11f802f03a62cda0fbc4bf1c2a0002017c26f00020aac25f83fd005e119455a41d3800218ec25f83fd005e1194554412f8bb22162011c02f156a09bc554400189fe13cc12d80010632008c381402f84da09e459b402384b6000418c803f09fe17643da81ec800313f427980230bc604bc21d80010c464792000c4f309fa04bc21d802f0002074c55484e704f22c940158b3683a7008c09784f309fa10ec2f18001047e1aa40e982d302222a7c13c862915dd074e27984fd025e10ec354823f0ab6096c01185011bba0c540008559023e04f40e981f7079a0d9c1e4918706f20eda1e4c55b0ab2155c2a48aaf153a2ad44bc850285eb098c1308ab483ef353c1e941d3823e04445778279153d04be011812f19d2178c00081d709fa13fc9089215046617b430088b7164a139c43582a2825f00bc01185e315962cdc3ce8279025e2aa2017c1d3005e09b401185e3000213f427f812f04de2ad445b9215242208cc2f68600805f09b400084fd09e610ec0e9812f005609bc55a402b8d4646da011c023005e00ac0978b2504b22cea011c02b000213f42798a83004610ea017c02b025e000420c82f5159e2ccc0fb802f0f6e1d9c3ce80b92436038c103808301f22a3c8fe8ac485eb00ac09781d384b22c92097c0011cf500ae12d8001083213f4279812f08760f2417a844f00560f3c3518638805712fc136866d0056074a227cab904da2cea17ac001097e0f2450084f309fa04bc21d85d90d520bd45a98ab9089e18a45ae42f58792096c27984fd025e10ec354800105ea106423a860f0bb218a223aca9d15660f3c32c872910250f3e25f85490ab21cec55a872b14250f2627984fd025e10ec2ec8001079211d4354865b079e000427984fd025e10ec2ec83c908ea1aa4325465b9572192e30786299032098459243c985560f22097c25b0832183c674812f08ea0f26314826d157104be25f866d025e074e1b889d8825f12fc3368ce9005609b41e48aae80570d4425f866d05ea2aa459d8acf166607dc01587ad0f661d7c3b981d3025e2ca416e8b2b068a271a31cd1b70a8918a623a826d079d18863958ab88c1f15642a4873b0c4222ec30782791571188625f88908c1f22ec13c83cf953a1324559425b89fe13cc12d84f309fa10ec3118eda833f072425581c48003127424f84a10aae131427e84ff0a9213cc31084730bbe183c21d803519d24844273808500e6) (ReplayFast.packedGroup 6 0xb14280858f01ee169c27d850d00aa05742d782cb0d0e0ffc1d18f89013609fc429803d0c2a000a12fc50d09f6472407b425b8f560e8a10cc1cf0f8d036e0ef81e700ba03dc2d782c90b7603cc02f93f10242036c09b835d0b5e16a42d3880e83cf077c02e80f70b5e0b2410c85bb01e6017c9f8812103ce036a11bc27d0e65086610c82c91ef1086616480f700ba077c2ec85e30f821f1a0efc0f703be083e2ec8d6483bf083c10c82cb0592072c0ef8340841f08dc10780f6846f086416582c9046e0d7401c84331a610916586827516bd08de07b821905960b2436b8d31048a2a4411b4245807210ca11bc05f239a31d210cc6a7094603dc16581550bc61652107c2cb0c9a02e20fbc1db04a609aa025c26111d9000e001827517a231946a38da100963672001cd2b1a4e33e45cf80031a59078669282751b31077e1398bfa832f450c13e8c2282eb364c13c8c3a81ef05d407b81e103ee065c13481df0d4a096a0efc27304be0b2c16281df041e1a9c11b420f8d4e08620efc245011e077c24f890483bf077c064820f181d09a6353827b04e609d40ef82cb05920b141348237011e127c4828c71041e3042134c61d0c62023c5e84197832e07de0f082c5059226520f0c1e1058a01745a241e1832e1aa435380f705960b1411b808f093e24141f041978d521a9c07b81df03c205d416586ff03ee065a12dc1df0c1109161228d33041a2eca122c227041e2e8211bc275046e09ec1cc8227041e2ea211bc27504be077c31b82271769086613d8237156103de0f0817505960b24162825b0a52086425480f703ae479490881ed007e09a4318883516e209e41308bc30c5a2eba07bccaf094605cc12280f7036505ce25181728433096c0f0817506fe32bc25182cb01720edc61d41978d521a9c0cb821883ef086412281f71b8d0a7631691a684c709f413f843884b705d41628d21242207b401f82cb0592242c0e78cd483c30b140f5805f02ea0b2402e85a303c2348210cc6a70c1105d616282c900ba05d402f837b070228bc2d1417582ea14a402e82c9059a075c131883504a603ca0d2c2cb0b2905d612d82cb0592073c353817504fa098c0d2884882eb096c35382c905ca2b2c0ba81a511260c6c424821910160bac13f8d3b053a17fa172c25b05960b2416282cd03da00fc83342cd8d4e06941ff429d91261c940a84263858a07b401f921104c609a6298817b0a1a1aa459a426384b6017416582c9038a055418a80f307660d8a12dc6a7058a096c8f29427058a48448f281d704fa09fc13d86f108aa017416582c9058a098c04f897f139e29241cb8a5684c70b2484280f284b71a9c0d28316843312cc13c8275180906960b986a705960b2416284a302aa1b6436481a523ca07dc8d58a91039e19d495e9437216e09ec534888310d21834804860083ef069425182c523ca0b2416583a304fa09fc04d8433200a0a7418d82eb1a7d069602e81a507fd07460e58316834b1b2425182cb05920b140eb8df724222d2c18a886d1a821aa4804816d034a153c0e7942704fa0d9c07941a588e6110c0e785c310d22be4a1341a3952242da0aac6a90dfd0546298883480bb0b2c162815121ca1b4c238805d0d4e0e1202ec05d0c9e15f473481550e6901762be805c82e70b2c05c4155967e2e9c304405d8d4e017412287390e6a178c0f6871b00124dda0a8c2c9058a0cfc657805e816b08641178b9280bb017413c8263183102563c987e70f221ebc20d8a590c82025202ecd5504c230e2012c41b0ffa1ffc3d7876514b202ac0124057813609f43a88dcf26ed006e23591a8802b0a04895400d8a520034454801b00ae003400a852909ca0b4c375871d0e3e069200dcba3001a01742a6906f02a22e8c00d80b52311045e2ce8a7c816b14a4375870500ba15d402b854d20de005431186830969006e0fb805d0a9a41bc00d8f2c80bb07dc5d1800d016a2f1c02e811702a31b2436b8444822f0a5c3a7406794ca250c9448a2a80bb02d40338deb0a52017402b8ba3001a1bac3a9906f077e045a08ecf1d0c01045e38f86eb266a163408b880f02e639d205ac5290dd61c145d185e300ce37ac29481f700ae003400a86eb0b1a1fa40a886110c460fac3bb8d1110ca00ec6d380b5096a11742b181a3023a3df40c940b5891602d20a8c15123122e8a0a8cba30bc600343f480670a5237ac0fb805d00ae005436c86c9063207442e18e430bde17cc7a3855d1bc2054414a8487096a35bc2394151974600342f186c90a52015c02e81f71bd6019c18c81d10b861fa42f783bf0b1a445c2fa8865007607140aa81510ec200820e8c7e90b621c7c1f983eb03461e84191886500760714283817a80cf07dc5d184c300ce07442ea83230f39093e294870482e7045c0e2842902a205cc85b41f78a521bac8e48ba3001a005433c84d88203181c136827315fd0176006810080af01740e1805680bb2e8c36c897c80af14a400a84a504d20c4412d8057104a2f1c02e854d1e5a0a5c837405d820e37aa02bc24f1efa12642948015094a09a45d186bb001a1bac2c685e30d8e015c14b906f00ce0fac2a684ab27221c1473a8b550c0605246768b8f03ee0d1402e8373141a281450984cb13f9015e5d185e3049e14a400a84a504d20c4412d800d0dd6163443282cd0d921114382906f00ce)) (q (ReplayFast.packedGroup 6 0x9205ad1b1044a02d2056cbc1015a2e62096c5230e05049e01786c081ff1a2461840b784f60f7a046c34500630ad40764015901611fa007c015001e205c495400f802a1bac007898301fe276c04689df26a61fac9ab904d13ad0056007898301fe276c03589bd06222782007c0ff13b602344ef856b0062277403589bd1102003c4ac851b002a02dc4f0830114ee1b9c4ea917512223bdc3f589d7070639ac06f87410cbe23bc20a943503c624ac8528992816f02344ef803113ba03fc4ed88810dd60eac89983d10ea60fdc155865f1d26013200ac0ff13b6023403580b70dd60eac89983d1002a1d3c3a9871d074607548d240b781fe276c018800f12b2146c04689df0ad6277431f806b137a22044f0830114ee1b9c08f89d522ea244477b87eb0fda275c1c18e6b1046037c3a0872d0cbe23bc35d8415286a0c8401c8aa11bea467a046c08d016e04f407f89db00d600c40968dc305da26a43878c7503f223aa05bc03113ba2204046815b0a620624160830105fd023644084e1009a03fc4ed806b006204b44d489bd12b2050c09380b680cb193c08f403182da256407f89db00d626f444080310c3a185430f89d3132601941a38bc524220ac40468903045103fe006818a806303fc4ef8031059e05b41e8838312b2276c035851b137a45348bc89e081ff00c4440816d0dfe1aec4ac85cf210e31cc02689a90316397c4ed4031932605b44ac817b0be222041588031191203fc7874031932605b44ac817b0be22204158803110523d1c4de8221068e0b442198d56856346a41ff82d1023e191c44c808e82f7264c80486ff1a1e37dc2f181ed2422002455e8ed513a6019447a827908b22f420b6c16d22f205ea0b6c15b0152461c15882f502da0b3c0de416d8152056c8c382b105ea128c4ed806b13260c6419186ff07fe06f46b393e302d90c8e37486150df604fc35a89a903d6314a18cc15b230e128c4ed8319125639cc59a89d30c06146403185970fde1ef47a5848d13ad0ac625189db00d60ac429888811b3e21cc32386e902a2420459a87012312264c352822882f7056c193888102f6367c327864713be0544477417b82b614c419382b111020c8c199907d0c3e0b3c84086ab09fe14140bd84691b4e18bc43b86b086670ac40c589db00d6264c687805504410c9e08f918701720c8e17a805518690c66440856b0ace277c2e7804c8603062c4ed806b137a2784180898306234cf429b853486030c04495818b13b61a1c03589bd001e25646d487ef074e1dec34e90ad13250c0618084a113a50c060c589db00d60c040ad943507810c0649582b70316276c28c89e10d0e01ac4de8881238a1fac3f787cb1cd63fdc3bd88e31306275c00780df074e36ec4ac8061029a1a747f28edf132626a4091812d216e4fe44ef81e3009a3a4c32f84148317070c495818b0946277415b8add093a122c0dd81c113a6275c4c18959029601841fc418b8602275c0e1918713aa24ac4f083110952274c0c58e55156e01343ab89928317102429481bb0382260c4ac814b08f2479c377818a86230c044eb81c30172461c4ea811f125627844ee82b705fe19043308fd11892277c14081af058211c44244301838602e48c3811f0602125c01b430192f6275217fc92b023e275405c9258834f04e40d342f584da09bc62642ef85021d42175c18d07660b8c1f6836885cb16ec0f942e1863631d44db42ad856a0ab2012c41b0bd6009430542cd95022192165c7891a790b1616180b285070154169426b8a622d52134d05d242a0c82132c4a50cad098e70c8c5c849f35645d8841b1ab5080e0eb81db178d079e2358658839b08cc902417b8a1a13e40b8900502f505762e784d0819b06d42958152813f20f4388873880bb173429340558d4e000e02a80cd04f609f4162800305960b2404f840b00ba055c19887b1117a07bc0bd8acb0b52095c05181e705fe12a40e5409f80ba033413d82c500060b248f1805f08e216ea02ac0cd04f609fc13e828105960b240e6805d00aa1aa40ae8f1b038a16ec02f82dd067639fc2d04055819a09ec13e8331058a0b241658003019a09f413f827b039a0154251923d24fe027c32e81c51f323b5c079409f9d66027c22a8a2714a225fa0e6c0cd00060b2c164805d04060734127425f8e6a03ca127cd6f11c9080e0af8262819b1a8406641738ef2247c497806519a50336127800305960b24162805d04061cd423885e316960c5459f9211019a05ca127c003058a093c02e852b04061cd42f18b4b24223dea101c2c90405093e164805d0d520574101c5bb01e623dc02f415d8006075c16482c50aee1cd423882e10bc61fcc101815d09de0ee47a841e78006075c004801910b601720b9c1cf284d033619982831549000e001817304ca03320b9c1730745077e07b873882e701744f480cc81ef1c6c9bb40cd82e60b2c16481df039a033416580f7017203dc0f3939904f61a9416481730596077c0e6844d08de08666718ce717221e2465541e7859205cc16581df039a0f8a0efc05d01ee0b2c16481df0ac2063405c8e6701e5077e164870d02e705cc07b41a584ea2f420aec4f909ee3e2a07bc6a707fd036e377824e80bb03dc107800280ab12a404740038d4e000c25181a48007000c06d81df00ba0b2c16482188007036c0f381df04be) (ReplayFast.packedGroup 6 0x6be0d7804480df048403741cd806a073411985a703d906b66b982031bd21a146fc88410602074a0b0ce7b04ed036e15284a321e502d65cb827316dd016e05a805b0172127466940b59c8202e202dc0b908d615d402d813d02c1016e2948a911ae6016c232849d0946003402285891a1e089495e832106361b5c0d6870501b602d428684ff24e906b631285b10bea0fbc334809b0b8a095c586835f0a8d04a616d87710251065e49e894b2046251a0c4cd2d04ce36120bfcd2f04ea36920bdcc1304f2351a09fc17f1ac609e46124003837a000c0de817b1db60c7c2ec813f04720c2c627825f07422a620bfc261048504fe0bd8edb0bb214b477587010dd204fa0bdc23f037905e69cd8170816b02d40bc40ad845a02b20bcd1b102f22e945cc4179844e11ea012cbd11b3a368462680251a8d05661178da0828b00dc080c1011b4636843458d80828737d47da874d08e6026c8e5411d839200740e74101a70a3614344868f1b0d02f64348700813f095c3588df50179024e049804503ba15dc2688e471b86050c04f8739036e1cd438d87190012026c3678803185221a441282ed02220a0c13d88470c020474207833a813f050c049862d028a027c08086cf04c904060a1862d02f2391c04981dd008a027c36788030cae116c080826b03d60b4c8d44101808a07143978101185237fc004815908b104062bb804503ba05ec0bf818d02024c740cb417b8c5a162412b93d3002200240508501046e04020bcc1431c8e024c0ee8529008a1bbc0bc87351d321bd437e862d239222e432b815f1ee905e60ee809302861bbc0bc8e470aee14a402281890e7206dc38c800902f630a4168882483131b3c0ee809302861bbc0bc8e470aee14a402285890c5a1cbc32b82a1094a116c0bd82d303d604049e98a2d02ff2c740e24179813605e40db86cf0c5a11ac32b4145828a391a0bcc5290e6a3a6423591c911e220f20a1c1431c8e05e40a28bc715021cd20bcc1431c0e05e439a414588d64d320a1c04506da024c0228e47047604441418dc303ba15dc294871b0e723a640a18afb05120ecc14581c504d605ec388862b0e0e12d424385090a66469a0a1c75d2675024e0ee86c500aa024c8d484a3095e02e2049c0931db6462437f4093969214a404940cb828a2192049c61f07ea178c83e40678bb6083a022c1c3008a2b7403380b9023e0c5a033c04515ba047c72385291caa019c995818901260fd2022c0cb02fe134402240cb808a2d242518143019505fe0228b4900ce050c0bf804516920ffc0a1c0450382070c5488263017101160e08067028601140f58189058206b20c4c06703d607c40048189041606dc1a990ac8417019c0f581f100124ccc22986af1c1214a429983d0836f15dc0ef418980ce07ac0f8800921663ed402682c1031106ce2ba830083130f441a9883882f72d544014045838607040338143064e01141ae86ad02f6062405c849d191206cc160827b066506ce0e08067028601141ae817b0312079c1d1418987fe05fe14e865482f7011404fc1dd003d011619380451c0e0c9c022809f038602e42ba81618e722aac38c825a813f070c05c849d0946027a022c045093a032e08f83fe814715dc3ed4045864e019c0e181dd008a047c42482c9096a027c2bb8739107a03dc1408f1d1161027e29480670dc20fd4160830a808b0c9c16084a3064e019c2ba8529013e08e41e681c1028606ec00681c303ba1624047830b0c4a1b842d8833b08c61cbc02280a3019605fc9f581610311032e0d981b706c6300463a887b064a28a40658a5a814707040a1800d0386023c2ba806709460c9c294809f06161b8419d8463008a1cbc22d86250df608e42458591002e06ec0ee858904fe028c1f891170ac605240c0817b18ea249c10589ba8667088c4c7420b930226c47f389ac8147019c370872f064e0f342c4801901460ccc8e6839504160cfe1398b0c84172a8c5568aaf04162a9a19dc8490e7203dc2018d40813f07741fa87051b861bb404f433788d6047a193c3270386209405c85751e4e002c0048bc70b8206ec2c4879f066e18d42b1825303250cde4128bc717060f42193c01b023d083e316865480cf083c03342fd95ba047a033cd9f03860ffc05c8add03860ffc05c8d7300ce175c1d1809b1522077401081710baa2b84026917d15aa39042d5858903760c9c0b182fd0b3e18644c792750445019e2d485a7001a070c2c883370376070419d85e107fe02a454880b91c3215d4251849d0916005c644868507461eac5558327239a31d419f938500ce2f446ce8da51376106c53040678c7e1a24033433f9b4209d4695433b8bce0ffc0e1803d08660e8a19bc3ff03861302199c27b04a24922193c529119506f617a81bc864709b462343199afa09b4621430b8b5616cc312430188861d3217fc9f1137e0e5c4c242ed8f5616b2168c11105050b3e3248dc30da62182158c35b084503fe13c80fe855309b45b9429f84de09e45b7425986f2003a114c30b053d08964608a3b0db23862110c39d06c507e66728cdf171a1e2465441d581c635ba0bec17d04da098465641a7953e09b456f418b831633141368bf4831709e447e418988b60e541548501116505f65f4825917d505ee2b085550ab6153c1af93d282db069c292817c82b700d488940258b92)))) (q (q (q (ReplayFast.packedGroup 6 0xc00c828104fe1574550800f1c92000c009839b07a6001c8b2801904a240141b08c75063609ec198855d050209fc012848919ae023c1118200804b003c724800300260e6c1e9800722ca0064128900506c231d418d82e10e4a005c13d8281004a088c0bf8a470cc2290a012c00702f1006639283690e360e8c00bcd9f0ca9001e0018007234e001c001803d0171001e00781890a6239244f4825104f6005c05c843302e240141fd80070e3611ac7924007801e2c840018006802f0624009827f00060ffc140800f04a631ac298811f1b3e083c434888d166a3d1c2f9905f0971004e868800e8017000c1ff4007844601344d189a5132225fc737899e8007005c02a800b0026343c0518013002e343c012800b027a036c003800304b2006402a80db04ae16a40f681b3076e2fc462640078a5202540dd81c10016005c13d8013004a03ec1e6802f03ae3ea412980890bb2171c0f69117000e3622044c6ff0e0a1bb440740178026005c2ec81ed00160f440048353242e06f200bc00b0026022400b83d1017a46440048352802f0c3c1e886ff002e178c0f68009013e18cc0a240bd81961bfc04f80198bc64e5a005c0131a1e002c00c84a3023e015443240198026343c0058025012a04f40eb800f02aa040411083cd038e21946cf811f0c8e0542005c013027a343c04a800b07aa0402005c0bd002604f42ef81ed0016002420b846d023e343c04a8589037614a42ba849d1d621a6437f84ff1c02064c70283cd00310406007815506c502f6009813a8147004c18781e1001e02546fb81bd079a09fc1408e7f119211cc5504025a30a009204fc7bf10c9025604a8089013e003c0f08e0c813f0bf4a13409587a609f41ec40898026343a027d21b01e1006606d8b60802f00341cf800e802742b41cd82c10752003c2c881ad0026047c432829700321aac0808016803342b40d682c10026047c432839b001e01140f181e507b24ba412c804f003206dc1db82f51869013e1cd83a9001e047c12c842f040a01340e083a7028220e4294921510ca0a54011858903ae0224008825502c6445c051804f013d02264328df50b1206dc0c9821b009f045c0cb894e802706b4856839b001e01140f181e505820f640e0858907520e9c9748575093a128c245859f0416013c044828f049602f400880130326025205ec39b001e0ea424e8575008a16241d381d7045a008c2398de11c3a02f400c8134817b008412a809f017908b6022858903ae0d4c06d80190472058c181911681130b040d68b60809f377c04480130326086c2a2886523e2013c70085f70d09086e22c80230561082e22d8df510c906b6856839b001e01140f182c107b207042c883a9074e4ba484c8d73152202e40b1849d0946322400b80b9094615d46b785890b3e11ac245879d041608d488b81ad0545082e125829b020107be6268c6501ca2f420f0c025001e0c540aa87351d8e15f408f417b81ea0ca40bd41d384f236720aac025062a0c4c37f8f3304d206240aa800f073623541e984d522ca3fbc392827f08da04fa0c4d0cf001d04be9da800e804b04bc01282c122fd00960978db127823ed409f827b004904be0de911300120f441a9823a80970a7c5de4003a85a1bfc09781ef000500b613c826d1aed003e016804b040606f41d287ab0b5216c42dc800f046e01ae73d8065831209bc1be400f84b20194016804b074a06f43d586350c66432c0078a19144201ac4e683931ebe464c41983a70f1641444c64065805a012c1d281bd17ae35ba025c04b058200b4032813b9a1e04fa032c04b04fe0a0403282c104fa04f40168259001e286403589cd01ea0e4c1c88a210b06263207acd9904f230fa032c2c71add012e01683a307fe026c13e8d1526ee078416380b904b23c94510800f14320e4c03589cc805b086c08f863b00ca03d4155813b04b2286423591a719d223d4353846308ce105c50e820b045a00b4301823f086e1a5c17d880d26fe0132016c20b234e33a447a811f089a00b402581d30f1234d2116d1a713fa1f5c20d81d2827703d4032862d00aa323c236806704b226e450c806b234903d6032811f01ea08b43ba84592352004400485df21e6444c0f690ad25d20a5c14783a926a2092c24f84a708ce022409d804d001e096450c89cd1d3e2882116c33716c103d6032825d045a2d845fe921b00760f6411a80f4845b174c03286a3041d019608f857d045a3ab40328c290476002422c40f581ea0a8a032c065023e15f41168ead03ae0b3c09e422d801e047c2be86510f2e00f41218b0504fa076c116884b136a269c4dd8e9f0099090e03587e1136908e62be883d046e1b3439b4237907a1c44792422d88c21b4c5d54227831a0ecc1b442258826293210dc375001d00f61d1846b234d00a610d8028803746a400d80b9020e03e48d4801b17fa2bf404d80bb007a1a8c34d8cc702b3099c6938b9f1a5634bc2f48c5a812b076c158829507e101a65a28994805b047c2268095046209ec6fb83e911ea082c0e9802d0836296413082850f6e2f8c5ec8767008e3b540348c3a812b33845b0402d823e113413d88f5184a35740e9841b0b920a1462f80e5005900960ba80251daa09e40ac8bd0804b009413c8c43188e2dd46098049012a2fec46f83cd187d082e62182611ab9074e6b08261188d) (ReplayFast.packedGroup 6 0x25404680cf006227ec86c89fe81f70e1c26e40cf806202544ff800d13f2033c4fe80fb0dd64b9c99a81a913e903ee08f80cf806227fc37580cf1d36261a067c03113fe00344fc889713ee1c540ca8dad0fd637c40678ff51ced033e0188f2f13fd00c604a8031011b0dc44e94031800600c404a837b03e500c607d812f12ba00c44c3808d13f236f419a89c0811b04b407d403181f6033c04a812f12ba023472b89c1068a27e4080851b006227ea097c08d1d7e03ec26b808d1c8e261c4fb808d13f2144c2b390e90d2a270207dc0fb0129047e04a881d13f903863848ec4803f22b400f408d811a025408f89d306fe0dec4fe91410121023604a811f13a604044fd89f901c22704097813312ba209c0464133812a04044fd89f90e7a4fc44fa80bf19e104be07089c113f20c444c340e18006025408f89d3020227ec4fc80e1130e07243ae8ed300d207cc1a482bb00b5038604a810123a20382096c11f019e274a08fc3710129033e04a85910e7e047c8a080ce823f0dec04a41178da6024a07fc75d01fd040607980fb86fe27f2079c8dd00bd03a61c68345029a172a070c15f13ea27ec07487eb01c227fc1de80f313a606343fd8fee81e727d44fd80e90fd603844ff8373288227f2074c9f901e6274c074837313f903a64fd80f313a636b44fb88890b1e27d4a2089ff04e21c4c46c89f301d24b2a079cdad13ee0b9c0ce40e19cd64e0ca2580bf1e36274a06dc003039d02f630292ee81470d140764041871e362c001873f208a00dc74b81230da215ec29184bf0fd61fbc563935b03323fdc3bd80bf0cc2028c05e81f30cca036c38d804112ae27140b6858b04a2369c2248191014d010638d8e9720620104368857b0dde198c09688c30c22229a06dc959137a42542698241061102f63f58ff7158e1fbc81883e51d2e048c36884d7017a256449589bd0cfe386c4e940bd89ae1cfc82280371d2e40c402086d10af6148c38d8dcd0c7602f4377812d1186184437240bd8fe220243f58ff71cd60e3c4948957057e1a5c7e6920c8147076c0ee887d11ee2202034c0db017a036c05189a500d2267c07d899101c204044bf8ff70fd636b44ce843501e5040600180e101b6028c4d280fb13220e341d991d9124a0a0c1598d7881c3036c05189a501f62644373838d00d2267c4a98f0d0a3605341a293b9076606344d1914305aa0cac3cd87991d4220bc07040fb8006036c03483ad01f604040e4837b01220b7447b833104f60f1a080c0031b6903ee00183ad01b601a443a8101134603ec1bd809105ba3ce443c924f242621040e581371c7d03ee06d810101f6268a080c37f01b5028e0518e2901b602f61b889928147028c4bf80db017a254c0348101133e26441c582ad022d028e0518f7d1325028e1a88fcf014502f637580bd1336047c4d1812f266a197c03481011342036c45f899e825f028c08fc0031f3a29c41da8356817b1bac06d92e726b202f208bc14f0a360d145ad41019ece268c034927f1efa3a741bb40bd817a268a07fc53102ae39e437783ad0d2a13b4099813923fe164c2a690270e8d036e001899480d3000c06d89990946268403489950b220034723848b134a129424e899b124a38ac89688cf1f0e05cc1418bbe81f72d94079c37b131d036e06d800d1349036e06d8497000603cc4ca89a1057e032a079c0db0932249206dc0030e7e01a42bb89950b22266c06d8851124a0d349c884ab0cc2254c4cb908308be1f4c3e889910f1a20c4a258993283225fc1c78f730a861d1206dc003132a0acc065c00301c6113414180ab0f0902f61b9899280d3000c03440a38006264c2b28994813f000c4f740958006278a047c00313d901de2a7818d27a5017e02f8055000d017e02a805f03ba01dc8bf915724c201342e7866b00060dec4708c8104da2f8a03bc055047606f473d84a71add016e1c787830795013600182e48093000c03b404587124e9c98d402993be47b45094025809200a2005cb612352178c00581eb037a1b4c033401b800603ca00cc01904de31243468c44803316fc07f8c2e8017000c00581e3062a042c2f1828716c206f4107862d0afa1cbc36d801b04660c0c9e98003050e0bac128928700de072400c401b80062d840de810b050e0c0c9e982eb04a24a1c0fe824b0be600640e481cb024221bc0fd80208033000c76c92d3137d003e663826d17f5002e7da823b001615f489080090cde0a1c01a81bd1b86003a00bc31911da09b45df82cb1b01003e00185e3100a1924226871104d6211c0fe811d0431002e87981bc8007002c00182c70311002e0e18002800f006c0324003800e003c00183a3001e002c00185948017390424e800b01360114001801707a240141cd83a10345005e00780030582016c04781a5173d002e007800a802716a4186400f80060cdc003811f001e469c251862d002d003e0d78007825e003c86780070026003c001839b07a6459439280250032005c1ff40198026000c007800707360f4c8b2801904a209fc392804c804b004c001800f000e0e6c1e991650032094413f8725004a0136774809511b50096007801307360f4c001800722ca006413f802506ce013404ac1c71fde15fc799404d81720094009800f0736001c1e991650e4a005c00187f5048a151a012c013001e0e6c00383d322ca)) (q (ReplayFast.packedGroup 6 0x4c40d54029865e2634013809f20b2376c97381491ca6277a013c029139a02345108027131a018c1888a1880c700a44e68027131a053c038808d1442027c1c688510952125c2518031141a4a5c5024027805227340468a21004e027c0da8a19017a277c1b78f5f035620cc7508062817b009c0da8a190362010401489cd011a288404f88a10e7a4fc450680bf075e02f43f58dad268647145098a05006221fc3c740bda7e202fc1d9838d0f9639ac730853f0fca00c415980e880e30234510809f005227341c68027143a01c405e80691e921e8c7358ff70342263439e8a0c829b06fc02040ef914211242208021140a342c63e40bd8052273401380bd036a26340a7808d144216143738f01143a027c1c681bf0082066c506849100620afc7fb87a307960cf40d58a3f1426145425e84f1080e01c4450826b09161d2c2e392ad1bda111c33d8d95256a35f205ec071011a288404f8029139a0e3450c80bd03560cf46c683b3131a06247fb80e0817b009c1358029139a023451088a1086a1d2c2e38a130e8e094c2898567044e43a44c64071811a00a44e68a21004e027c4ef92af06de3d7c4c681ab106606d47508a1900c736b421a8a128053009c0148041037e28640468a21013e06c44c6877d13be3b4c08040298dde009c29880290062055c04f80e3034a018c0388a19031247143fb876f0772407419c80691c16435c2ad816e80e300a40188063141a1bbc013808d1442027c0da898d071e03048969305143a1db48d190d700d1018e0148063092e009c51681e080c7038c0148031011a2884013809f1432062428c91c50fd61fbc3fb8e6b0f7a1dbc038806921ae018c05f8f1b13be29dc1c4874309d6234c05e841f2372287424692ac80e3038c80e81888053009c038898d011a28840778041037e28640a691b91da600a20a6c101013d03be04f808d144201c44c680e3031212a450e912d09222832038c0270362055c04f86ef00e206ac1dc901d067201a41a4819d01de3c6c92840ef850a35d2038c027114201c2046c08d139a009c04f808b0776055c37b83390a621e1c87380691da61c8417481ab15e646540e18349111e2c4a046c09f011a02544c640e9a6360f2c034833d082206aa046c00d1432027c0ca818901c237c4754808c81c31fac9a191c5140a031e2508030808f1bac24792e7140a0f5c4ef4027813e035c023898d004e27344b3809f018e286406d80e11efa2882070c51b0b02053404f86e701460ad450e849b095a2834018840905b21fac735853b0fbd031e0c681b900820acc0068a210a1e03840744047804e27344b3809f032a05c40b680e3001a28844288a1d056a475a013c96703c207ac077898d02da009c0068a20804f027c0718851143a0774451889f071e05a49818f730306061415a941111e60f2c330804703ea031c013875882d3027c1c781dd1be21e8c15a83ca81df07ac0f08967013e06e478d818d008202fc0ee91d10ff628345108169143a19849c1876d100e0afc349827901dd05a64b3809f094612a42188a050062147c2b98061162205a43e741eb83c205c47c980da83c3035c04f41dd869e0d2c0349287035500160028253099d05a63bd88f9205e05a20ecc26d04e634320e8c61f0112309c44541cfa72e11620e5c5d30c1a171a0e4cbd5172102b61268069015a13a410f821d1735071e07b86d31e4101e627e8001160501be03c806e83870a4c1478750838304240938469017104d66fb80430bca08fc8d6873b0e3204d417c419782220c5a0c3c041056e070200fc117003d051e2ef862d04ae4f4c004810b03e105162e986a30942195a089c57d01ee1cea062c0e3017102460898090816f02dc148809194fa0102027c04f1815017e0b9810902e604445f94041828a051c3e68101228205143e68145107e070c020808f0122017c02a83b3109a036c1e34091907e010404785cf012224ca020c187028a24d449d80c512461e0c1c78189038620fc0488933008201a47158f4900b624a41a780ff123d02460c489230386061c0a2893b126a131c2b3851321d224a434a8335123e0bc404840c58386061c0a2893b126a071c04880c512660ecc0cb80bf266224c20e3c37b028907167c28030838724ac1b88144830f05147be814786e224aa047c08f006e3e7401b83b50706070450b8037011e1c544ee83bf0776262c4e58187219a3be4508408f828e023a0e0c00d006d000e00191f88377000c4b741b3800624320d7c00305fd067e001819e835b000c0e841ab800607ca0d4c00306d9069600191dc8347000c4ba419d80060ae20ccc00311c1065e001883a8327000c9c7419180064ae2085c0030215062600181ca82f3000c442417380060a0a0b8c003039105b600181c482c7000c4f3415f800627aa0aac003137d054600189e4828b000c49641418006256a09ec00313e104ee0018984827307640eb81378ff2091c034405d89b6106c02e411d8006047400741358a5a4f2208dd05911f502060408030807f000c66a803f193e0c140f9403f80060c1c00181dd18da1af42fd803f0042046c66582f703e504ce2a5855d0e7104be4018736825b04b4088916e825b331c0848bfa819f02547e780cf06f2027a08fc0031a7606aa080c37b0121033e001901913a202561bf83711f9e02367be89de8063) (ReplayFast.packedGroup 6 0xca024c0250e76373441e81e5035100ce01882ab004a12ec04782c300d207b430285e300be373413c804927022c9a014c58b004a01c422084890916123c014828104f609f413f9237090e13f4209808d0866105403b8033010a2112019c0710ca220f44218841006501de03881ad0ca220f403b8842811b123c24584410b16009400480f71e2e023439c80779c0e01dc0c491a0811b002407b8173089a00946b3823f0e9a010c03b8189043100a624781730916110401e802f011a00a40f181a9163a02560c485788053123c01e808d088200940148fb5222611ca014c48f02e600f411f8d67013e08c4017844100e2162c0f280951086210406e86d30051025601e848f02e60794038848b047e359c046809f046200bc2448031004a025478b8d370da6028c39d88a70dca0a2c23186e9037615bc12780db08f9028e91b80710da61cec08c864900420be427b88b0813f1bb4112409580e220f420986812052309c3a4408d805e05cc22080710b1600948828127013200ec84c871b0352079442186811ba5022e90b813e810b01d409a407b804a077a03acde10dba3ed2038c1d703b600f2035c2af0265018e47f85be8097012c14f82a8808f01c413682791af50116079808e804b0114054804707fe011c02285770af615f41fe80631ace09e40358111008205cc06d80ab047e08c40b28da11a8e074c0128bd080d7011413c804719d5018e0228047015206f2016c26d04f2360c6bd80a910ca20e463f85d10cda35a41b889d90f020d641e2802c808f011405485770afa152c398804700c633a42ef8b61242241f48db4063a352469c353810f0b31011e02282730152011c8d491a7173e09fc62d80e5008204448d04047808a02a42be804700b22d82023c5df008a1cc4054857d0d4e2064a168173022215e2022c57d008e02e4031810718de040c022806b074901162be857b211600c40228e7b0c5a001c32b8ecd03910116398857d0af608ec08d8eb5008a33549598b9080c7011c2be80b900ea040c03140758af615f42024063808e018c2be80b900ea39ec1d287311236486a03ac0b900ca2ff407c862d028a04dc14981590259018e2be8c6e808f15dc023806303122fea031c57d0aee011c031854f0a96015425b80df243e0a2c08f4047808e018a038cc2b04de3102031c57d037a2d848d4805981e646da029c6a30391011e155812c808b050400f80f312ca15f44af86411d2e258415a89631b5a1fc440486970c061bfa014c0591ae21c0a00ac015011d00168f1800511ed009e0148055004e4b4c04f4029804e011c0208053139a00a4a06898c8053014c4e68047008200a45068a1d008a28843308027013e4d14403806300d20aeca08834f12ce055c03a82d70061018e04f8027008e010416192d280a7011c0208029141a28740228a210cc2027c0d088311cd620240708a19094a4a3c5024047808a28840148a0d143a009c04f88a1225a263402389cd083a3cac4b38343067a01a40d5853102a5011e0148a0d143a027c0228a21225a263415f8661004e395c4ef838907723acc66d828d197d011602380451319011e0148a0d008e010404f8053139a1bdc0068a19146a12041c3865f266a277a029c09f071628d40314047813e2874013800d143201144c68047139a0e2c0708df120a236bc4ef81810e420ed41b482ef056a32fa023c09f0052003450c8045131a011c4ef92930d6e0402023c3bb004e027c1c380fb15ce259c0ab85311f3e10ac2768052808b025404f402980520104022800d1432027c1ed8683131a011c4e6929301150116014804109320114013809f143201c44c6906b01ad01c64e683111441011651080290082009c04f8587131a0e3c3778499143233741d689df11a647b47168a128053287404f82bf005228640388a21008a021403d8966810b009c2c3898d013e022c1c783ad03ba333203dc09f00e228840138a1d057e00a450c80450b0e263407188a101fe009c295848b140a055c04f89df158e1f544698f111c7e284c09184cd00b501165108027013e22844e6807b131a41ac4ef8a77008a0dbc2878069035603344b3407b813e27341c680e3004e22847808ff723ae4abc06187d90f46259c03483cb0a5e1244245833d006206ac0908a3f2556284c01080d9108203bc12880b9014d01c60148063801a286202dc491006100a650e802900b6027c15f8027198e0f1466e827d25ae079c2bc405b806247143fb87a90a32164404f82bf01c60f2c0388a2100c6016c076898d03262732038c09f019e263429e8387139a0ec44ef40298912103450e809f057e2284502802912ce01c4510807b068a0d3c1a589cd00d206ac37b852d27ee188c62a8e830d761b2450988010cee048c0b39029112a3754539407ba6861fdc3d4809f057e0f2c03d89cd07160f6c4c6407b92ce1644071809f0dee064c973898d01f6277a038c9670a36164450e809f057e038c05189cd00e2016c0c9898c80e30d3ca0980688053287450293430fee1ea43f687c50ad2164404f82bf01c6009c0148a21198e018c1e28cdd05160a24550843d23d1018e013809f0796016c1c18389131a38c44ef40298fee1ea43f58df1013e0cbc341898d00520f2c1c183871b9e277a014c40d0d0622c4013809f11424ea4014808500f601a401083491d0a))) (q (q (ReplayFast.packedGroup 6 0x72011c023083602d4133826d16d5008e0ec85b51855007600991a9003a00640098b61094212b48db401d803a12bc011801d0032004c25291b7007a08a2011c10d000100760118019002600040b88b611f9e007402c4023806200642ef8013161600cc6f0802d0632106c011403d806237ec8db805c805f07dc0d1402d86463602011cbbf04da2dd200cc01900461b4c0d44023804a2aaa00cc02f002600ac432882504060004012873b01ee002401e8047003200c401180630bb220f430881ec8047106c086804a8033004c0158865004a1cec07b80090e2e1c646e688250406008c00c81a88047176430d81ec8033004c000802b10ca3b5c012873b0e2a03dc004852d04062094017803d0aa61ca4785840f107a07947858509104a010c24a8023095a023c2fc8653005a0062021c521024900f638b8719002617942008df7107a186c0419328805f004c0158865104a0004012802f0e76373438a8d410286128400e84a51bc2135c0b8402f8266004c412802508e6128403a402b820e0006009800101e20004015802f00260582017c001005e00ac05781c70002004c078402f8056004c0588001015e00f40178112807b00040098025178e0b346e681a8805f448413b4007821613140c782b105c50006015810301e600ac0178007007a39ec31680010bba00c400986570ba6012201ec46b005500be03881fe800f00ac009802f007a193c05d803b000d00f6021803d0056455c167921a808700bc0158013017600ec605402f80262ff401580af005e026404b809d004a455c2ef810b236a17b47008e4700f100be01580010bba014c01840018086000431681448003010c015801300021c6438b8bfd03ae186c90d40018086174c0158025005e075c90d91570002184c11c4043805611ac25688f1002604e402f8043193a20f2021c02b08d6009401780018002010a02fc46b002639ec0564049970e01241338b7f0836325a024cc9904ce330a017c013181500ae009818b1c8e004c01781a7005605f2019c07f242100be00988b4805700cc2ef8013004a012438d805f012202dc14c81f7005e01a41f4847702ee0474015402f809200cc00980250e36017c05b862d0bbe0a1c12586a30056116c0058869005e211a02fc2510bbe0a1c01a921102b601b442a884105c60e548db849b0149012631680330bbe004c143802527a6073c01fc7170e5e2182019c01301a900be7f986b8805336845e8841b1b39004e02a80290066004c084801f097100a60178029027d00ce0178029006605cc01f823f007a02e4424403f805e00a409f803302e600bc0148c6f025600f424e823d0e6a2d2c97e80db25ad00ce017802902120444a13402f806600fc250803f005e00a4019803d19d205cc11f852d08c61924038938b0db63b0a01fc03f0586017c0478049006200a4019803d00d2486c302913680bf01240148033007a2a0c2bc4049822200fe019802f00e2004c42784b8805f00a4019803d005e06a422d8b1d007e04440498188807f00a4019803d19d249840bb803e806700a401288f124ba00cc67485df107a01249e081a91f6a4c8c02f92fd00d6089c0cf406b8066009492e88f10bbe20f40178043005215e202fc0490026024c25840498066177c369925d11e220f40128736808700ec8ab810b25b100ce0148e07234d00a6021803302e600a4316827b0502076c009801f097212dc3288869245e076c316865110d2200c3da4043806605cc009801f0c4612e201bc33f157500ce0878033058601a413d822280670b0c034808f005218ec13d82ab004a00bc8db85df22fe073c085845b022212842528ff30062181434b880d1d42478c8e28ed9139100a60198029021235ba014c03304fa09ec0248173005206dc07a873502ea002403b817b078a3e440aa4029806601240b9823f047a00bc0098029097212dc0ed802508e635048a7855108860bcc39d402980920a040198173047a08fc01b8013097209ec0218135085a01dc5a581b301b600a201bcd37006d012601982c304fa09ec140802508e21ce407a85a50e6a0c5438d8331037500ce1ff80250136077a014c02904f22e346348cc919a204a46544029822a2fd2009c01302120122009c049058601a40478029002600cc47884951d62012404782c300d2004c24a80310c0a017c1308111196900ce24a80310c0a01aa009c049058601a40478033001200a413d849500621814009807b00be46dc01a82791a8a363c10b8bcc80f700a4019800900920b0c24a8013011e01a4018860504f6043c03e40138026388c03d407d82222e2a024c033005205cc05c801f0976103403e808500920a0413d827d04fe2a849c3855f023e06b47118248810b05cc03e8043047e2af2024c0290172469a019c049005200cc042801f09750216018808f058601a4302808511e23ac4703919101910216084806b9092022c1ee4049892a00cc01480b9234e00a402480b9081a00cc2ef84910bda195c9c380df0129012601480b902e600cc42481d7046208f411f849100d604d40248c870d02309a035c8490da64482019c02900d600ca03bc315224100ce13f82810052121c27b85090066499c40c85d30df900ce0148c6f04fe0a0401981970052487c08b873480670a0413f8487081a104c27b8029004a37ec3eb8125003e) (ReplayFast.packedGroup 6 0x6a00bc3b3003500360b1813d12020552003c01d000e008c006802d01590036011801d0bbe006c0128463000e00341438021089a039c5b080a7052218b40e580168047009400e8007001a008c2ef808104660a1c5b080a70c5a1a6c0e84023801a001c8d4401d801a001c0de400d800e0084235800d0136020c01d8064801b11ac1d28007800e000c235802308ca008403b823f1ace08c402a808f00021134013863f03f1001e02a8023000e014413f8d67011e000401080270c7e07ba003c055011e0004010802700360dfc0068007003a00f49a987f1101202a4518400d804201dc011802503ca0004013837f00aa023c31f801b047e075c006803d0ad64d4c3f6882315a204f43858096801b008403b802501220004013837f02aa006c02a808f0916058c006813b0766089c9ef818d119a1c2409e8539028100360008027018232140064023805211ac01191a68053008c4248003286d008e0108077004611ac00d803700aa008403b80230c5a00ac018845b08ce09f413f8029007e1f047f7403f80fa16247f98c53014900a60108077004611ac8d0402380aa023c00080270c7e09f413f83ff004a3664001803f0122006c1bf9151035d00860008073011e0104038802300420aac04940218042008e01380290092008c007402980de01cc047804108ca11ac026863f00510086034802300de0082011c05f00a6019c037804100ba209467e846300450176033807300be014c037804100c606f4231805100b9018e114805100c501be301807100de01cc0208001011e009c00d863f007a0dfc8e387f110121a44054c65f2582068a049c001004e01a4049803c805b174c351802d17f9029e0168b60814b0c740d540a39cae006a050c627270d027e09e8151087e058a04ec1710069026621084df08490036006813c81234a1c00d40598d2a006a025c04b005f421400d4005800a006a001c02f00b201dc00080c5004e006c012837f0e9605e4048807b000600f413591db27be06349e581550e8e19b409e876b06d10246000802706fe05e402c8077004a1d2c085801b018a00bc294846b16aa0e8c3a381c080733df400d402f804a09ec02c807701224e64124809b00720c842ea8055006202641408001018a006c013848b06fe00bc0bf409984fe016400d807b27e2000a048c1d500b100e601c82c480a3177c016403d86fe057a01ac0350042081c028803d242e02445c2826d16d102460288207004200d401e92170122328c1368be68123085c1098cbc807b082401e820d0426324a01ec0350d86328a01ac021006a48540108207006a00f490b8090807b081c148803c80a300d490a8020806b00d4103803c806b008413b862d0d4600aa010c207103e00d40288cc3197a08bc5c28021013a02062ef921080a3081c04c881f00a208ac90d826d17e50146103881f0132486c1368bec806b00d41088ccf042a329201accc31e6e32f2010c81f006a081c02880812422177c01a8051040607340c5803d03d20a3c04d82df0041027604c8cc3197a08bc5c2804d031502661378cd10456339204bce510e59025606080eb20224e4a02bc057011d024e2b58eb6802300446df408d80aa023a045c001010f0dfc013408581c620aa041c0e301650206071808680ff038c25b407d81c6062203dc0e301b501e6071816c80ef038c0b94041818e010200cc019008101d6040804080e7129c0204071894a0102037c48f008101b624c804080d703e40204067820e010202fc11100810166082804080af12bc0204053821a0102027c10f00810136081804080970344020404985860102023c0d30081010e2b88810807f0a0402b403d809e05f2019c32d08fd00c60008066805b0004107402b80023a9a012c0010099006e000801a803f000432c401d891200c200cc4950061004e01884ab0081004603f804080171c2c004c001004d001e24e80308003004c00080250e721c6c0038ba70749001e0008013037900060098025003e0a1c000802d0c5a095c00483032352177c0f6803f028d0006009801f050e0064012871b003a00d4000801104a2144403b8ec68003006400e815b006a1c6c009801f050e177c0f6806f005a0bac000804102da001c8db802b1905001e01980130002006400e815b006a1c6c00f82870bbe07b4037802d05d605b40d3810b004a193c231845b0016001c7f9831f20624662019c019003a45040ad402d8026007c5b0402b8c8a193c00c801d02b6177c01a81ed0e36004c00f8287004a01cc00382510926112a00ec01f0059006600e8019002600940158739178e026c07b402b803a007e00083c2803b00b400cc001003a35bc00e80f3000201040098025003e46dc39c801901ed007e00e802b012600740158025003e37dc6a885df2282073a015c0f30002010400980250016039c39b80a101ed007e0f281e3003a03cc00080410026039c0508299036e116407b889d250e0bac14a8187179235d41e281ae803b004c5b0800100260f0c1d240198142039a000c0f30056004c5b0802b002646a400c801d0ba618b432b801f002600ac14380011db6073c24785c70c2e3cec2fa80fd054e12941ac800b0eb5001e12880070041007e015801316c20074019801300560a1c00c862d236e007c0058795108d00ce015802d802646a200ec001020e)) (q (ReplayFast.packedGroup 5 0x1aec8844005804e05e44108ff70009002e01080030282057c9a187eb001a002c016802a801b01f400740038042006c0b2800300f6057c0b8851b22ea1fac3e58017003a008400d800302ca01ec0af851b22ea1fac735801500d215a439f81551bb2002c00c800c802b012400a4017804202fc023805302c5000e010800302c61cfc018801f0016005a00fc01b001f017c033800e802f015c403804c8007008400d816500661674036805b00f2018406f8017090e4e1c2ae8003003e01a401b80ca803f1bb430882248007008402d806d02f204bc0018027003e19b401786cb17a1005e00d816500f2037c00d816500f2142c00b8022800b00140aa40338042197c294867b02f201b402d8483090a147400580030cda12f401987b90f7639ac6eb903f10c61f8c35d910902a900ce010866d00c205940198a750faa39ac81f4003804205740018026806700840bc866d07ce133404c81990c0602240d5401b8042006c39f804102aa06bc01a8027005e15c43859063105a20bc73587c510461dec39680210d7615c40178033003604ec0a5836511ce150422b845107ca2b8433685170992010c0b580e5002501060bc8035004e00160028381035500d67238033803604ec0bc873f02be00fc00480210a3645d4017870b000a4d1c0d5402b80ae058a00dc04b004202ac01080a302aa1b9c000800b0036009c0b1802f0ae20102008cdbf002201a40278034803f02846cf802a800700bc00f8033123236140018cea801f007c0de400d801a003a003c007013e003a01ec007007a003a01dc00f000e00ea02ec095001d007e003801f001d00c6018800e80af4f340074055800e1b7a029c94d001d014640d800e809b4bcc0074045a3d2003a020c7c9001d00de15e800e80670adc007402f8c7a003a015c0071c26003a010c0070002021c0a8400f811a003c00ac0010041003e0468015000e03140074021800e4d348d481bd054a2d8200ac08b006e0054025813a802b015c015802102f200540ca803e8057015c0af802102aa05e40468141005604ec04e8dbd00d200cc09e402b805600dc035802e805700dc046800e8043001c01b8057008a009c0af8151011a028c32180211f3e01d473c81231fb219b478980248043001c0228027005604f4385813b02a2057c0a0809d24024d1c010403780ce01040298007011a000401b82a500ce2d8201bc08d006e02b2020c08d037900fe09e813b02be0c440aa403d8d0e021201dc68700fd00de351808e803f1a1c00f401ba0d6006a019c033011d00c634381a2805b1cf400d402ba4fe023a014cebf0035008e7f7801a8043064400d401d9e36) (q (ReplayFast.packedGroup 2 0x3fdc2a08042800f00840008005000600a409d873f0062058c003866d00b201440aa81af00ba004a002c001000600a439f8af7007e055c37780050021000e0018140800b00f40e2803a8003000401080030282002c2cd814d004e15c4002800d02aa0d947fb85410f860112006c021004e00bc2b8870b0e5a) (ReplayFast.packedGroup 1 0x116000401c813c800300240008003000a001c02a8024800f00840008003005204ec002800700b619b402c815506ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30011 : (runProg 6 (evenMask 217) (s30011,get4 s30011 0) p30011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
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
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h64 h78 h87 h92 h104 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30011 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z979 87),(R (R Z5166 u14 14) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1780,Z6935,Z1780,Z1780⟩,Z2626⟩,⟨⟨Z185,(R (R Z4146 u14 14) u78 78),Z185,Z185⟩,⟨(R u87 Z1178 87),Z5716,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2022,(R (R Z7237 u64 64) u128 128),Z2022,Z2022⟩,(R u87 Z2832 87)⟩,⟨⟨Z391,Z4604,Z391,Z391⟩,⟨(R u30 Z1314 30),Z6304,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u107 Z2234 107),Z7415,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩,⟨⟨Z618,(R (R Z5060 u14 14) u78 78),Z618,Z618⟩,⟨(R u30 (R u22 Z1537 22) 30),(R Z6765 u16 16),(R u30 (R u22 Z1537 22) 30),(R u30 (R u22 Z1537 22) 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7681 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1002,(R (R Z5192 u14 14) u78 78),Z1002,Z1002⟩,⟨(R Z1860 u40 40),Z6967,(R Z1860 u40 40),(R Z1860 u40 40)⟩,Z2673⟩,⟨⟨(R u65 Z232 65),(R (R Z4182 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1196 87),(R Z6040 u16 16),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u104 Z2088 104),(R Z7307 u16 16),(R u104 Z2088 104),(R u104 Z2088 104)⟩,(R u104 Z2876 104)⟩,⟨⟨Z455,Z4741,Z455,Z455⟩,⟨(R (R Z1359 u92 92) u94 94),Z6420,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2270 107),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z752,(R (R Z5084 u14 14) u78 78),Z752,Z752⟩,⟨(R u87 Z1603 87),Z6793,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R Z2484 u128 128),(R (R Z7845 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3980 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,Z5340,Z1031,Z1031⟩,⟨(R u109 Z1918 109),Z7018,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u22 Z2750 22)⟩,⟨⟨Z309,Z4240,Z309,Z309⟩,⟨(R u87 Z1232 87),(R Z6108 u16 16),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7336 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2971⟩,⟨⟨(R Z507 u78 78),Z4789,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1416,Z6518,Z1416,Z1416⟩,⟨(R u45 Z2310 45),(R Z7526 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z822,(R (R Z5129 u14 14) u78 78),Z822,Z822⟩,⟨Z1621,(R Z6843 u92 92),Z1621,Z1621⟩,(R u113 Z2520 113),Z3660⟩⟩,⟨⟨⟨Z159,Z4080,Z159,Z159⟩,⟨(R u30 (R u22 Z1103 22) 30),Z5618,(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z1979,(R (R Z7117 u64 64) u128 128),Z1979,Z1979⟩,Z2795⟩,⟨⟨Z348,Z4484,Z348,Z348⟩,⟨Z1284,(R Z6248 u16 16),Z1284,Z1284⟩,⟨(R u43 Z2213 43),(R Z7380 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2997⟩,⟨⟨(R u107 Z558 107),(R (R Z4915 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1510,(R (R Z6700 u64 64) u128 128),Z1510,Z1510⟩,⟨(R u109 Z2327 109),(R (R Z7626 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3351⟩,⟨⟨(R u22 Z894 22),(R (R Z5147 u14 14) u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6913,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2556 113),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,(R (R Z5173 u14 14) u78 78),Z990,Z990⟩,⟨(R u43 Z1789 43),Z6941,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2651⟩,⟨⟨Z189,(R (R Z4154 u14 14) u78 78),Z189,Z189⟩,⟨(R u87 Z1182 87),(R Z5966 u16 16),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u104 Z2076 104),(R Z7253 u92 92),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z2841⟩,⟨⟨(R u104 Z395 104),Z4636,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u30 Z1320 30),Z6336,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u107 Z2238 107),(R Z7424 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3105⟩,⟨⟨(R u109 Z657 109),(R (R Z5067 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1576,(R Z6772 u16 16),Z1576,Z1576⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7729 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1006,Z5235,Z1006,Z1006⟩,⟨(R u104 Z1869 104),Z6974,(R u104 Z1869 104),(R u104 Z1869 104)⟩,(R u113 Z2712 113)⟩,⟨⟨Z247,(R (R Z4188 u14 14) u78 78),Z247,Z247⟩,⟨(R u87 Z1200 87),Z6054,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u104 Z2092 104),(R Z7316 u16 16),(R u104 Z2092 104),(R u104 Z2092 104)⟩,(R u104 Z2885 104)⟩,⟨⟨(R Z480 u14 14),(R (R Z4756 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1365,Z6450,Z1365,Z1365⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7479,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3158⟩,⟨⟨Z773,(R (R Z5116 u14 14) u78 78),Z773,Z773⟩,⟨(R u87 Z1607 87),Z6802,(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2507 113),Z3619⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4004,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1039 u92 92),Z5353,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1931 109),Z7031,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2768⟩,⟨⟨Z328,Z4268,Z328,Z328⟩,⟨(R u87 Z1236 87),Z6160,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2175,(R Z7349 u16 16),Z2175,Z2175⟩,(R u124 Z2976 124)⟩,⟨⟨Z512,Z4849,Z512,Z512⟩,⟨Z1424,(R Z6560 u92 92),Z1424,Z1424⟩,⟨(R u109 Z2314 109),(R Z7568 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3237⟩,⟨⟨(R Z826 u78 78),(R (R Z5133 u14 14) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u30 Z1636 30),(R (R Z6862 u64 64) u128 128),(R u30 Z1636 30),(R u30 Z1636 30)⟩,(R u49 Z2525 49),Z3677⟩⟩,⟨⟨⟨Z165,Z4100,Z165,Z165⟩,⟨(R u22 Z1107 22),Z5653,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u104 Z1984 104),(R Z7184 u16 16),(R u104 Z1984 104),(R u104 Z1984 104)⟩,Z2815⟩,⟨⟨Z359,Z4512,Z359,Z359⟩,⟨Z1293,(R Z6264 u16 16),Z1293,Z1293⟩,⟨(R u43 Z2221 43),(R Z7392 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R Z586 u16 16),(R (R Z4920 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1516 u94 94),(R Z6715 u16 16),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2331 45),Z7639,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3375⟩,⟨⟨(R Z930 u86 86),(R (R Z5151 u14 14) u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1743,(R Z6919 u16 16),Z1743,Z1743⟩,(R u49 Z2576 49),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z994,(R (R Z5179 u14 14) u78 78),Z994,Z994⟩,⟨(R u107 Z1819 107),Z6955,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u124 Z2663 124)⟩,⟨⟨Z193,(R (R Z4165 u14 14) u78 78),Z193,Z193⟩,⟨(R u87 Z1186 87),Z5984,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u104 Z2080 104),(R Z7294 u16 16),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u104 Z399 104),Z4692,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u30 Z1326 30),Z6352,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2242,Z7430,Z2242,Z2242⟩,(R u45 Z3119 45)⟩,⟨⟨(R u109 Z664 109),(R (R Z5076 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1584,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1584,Z1584⟩,⟨Z2435,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2435,Z2435⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1016,Z5251,Z1016,Z1016⟩,⟨(R u104 Z1876 104),Z6979,(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R u113 Z2719 113)⟩,⟨⟨Z286,Z4208,Z286,Z286⟩,⟨(R u22 Z1214 22),Z6072,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u104 Z2096 104),(R (R Z7322 u16 16) u92 92),(R u104 Z2096 104),(R u104 Z2096 104)⟩,(R u113 Z2924 113)⟩,⟨⟨Z488,(R (R Z4761 u14 14) u78 78),Z488,Z488⟩,⟨(R Z1407 u92 92),Z6464,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z7488 u64 64) u128 128),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3201⟩,⟨⟨Z808,(R (R Z5120 u14 14) u78 78),Z808,Z808⟩,⟨Z1611,Z6810,Z1611,Z1611⟩,(R u113 Z2511 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1082 87),Z5372,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1964 u40 40),(R (R Z7036 u64 64) u128 128),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2777⟩,⟨⟨(R u87 Z334 87),Z4300,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1247,(R Z6194 u92 92),Z1247,Z1247⟩,⟨Z2201,(R (R Z7358 u16 16) u92 92),Z2201,Z2201⟩,(R u124 Z2984 124)⟩,⟨⟨(R u107 Z542 107),(R (R Z4904 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1466,Z6638,Z1466,Z1466⟩,⟨(R u109 Z2319 109),Z7576,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5138 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R Z6880 u64 64) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,(R u49 Z2530 49),Z3684⟩⟩,⟨⟨⟨Z176,Z4120,Z176,Z176⟩,⟨(R u22 Z1111 22),Z5665,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1989,(R Z7192 u92 92),Z1989,Z1989⟩,Z2821⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4560,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1305,(R Z6280 u16 16),Z1305,Z1305⟩,⟨(R u43 Z2225 43),Z7399,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z591 u16 16),Z4989,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 (R u22 Z1521 22) 30),(R Z6721 u92 92),(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u45 Z2337 45),(R Z7648 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3412⟩,⟨⟨(R Z934 u86 86),(R (R Z5156 u14 14) u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1768,(R Z6925 u16 16),Z1768,Z1768⟩,(R u113 Z2603 113),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,(R (R Z5185 u14 14) u78 78),Z998,Z998⟩,⟨Z1837,(R Z6961 u92 92),Z1837,Z1837⟩,(R u124 Z2669 124)⟩,⟨⟨(R u65 Z225 65),(R (R Z4172 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1190 87),(R (R Z6028 u64 64) u128 128),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u104 Z2084 104),(R Z7302 u16 16),(R u104 Z2084 104),(R u104 Z2084 104)⟩,Z2867⟩,⟨⟨(R u65 Z437 65),Z4716,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1353,Z6392,Z1353,Z1353⟩,⟨(R u43 Z2247 43),(R (R Z7443 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z747 u16 16),(R (R Z5080 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1599,(R Z6783 u92 92),Z1599,Z1599⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7814 u64 64) u128 128),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3910,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1022,Z5267,Z1022,Z1022⟩,⟨(R u104 Z1882 104),(R Z6997 u92 92),(R u104 Z1882 104),(R u104 Z1882 104)⟩,Z2731⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4220,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1218,Z6094,Z1218,Z1218⟩,⟨(R u104 Z2100 104),(R Z7330 u16 16),(R u104 Z2100 104),(R u104 Z2100 104)⟩,Z2942⟩,⟨⟨Z500,(R (R Z4766 u14 14) u78 78),Z500,Z500⟩,⟨(R Z1411 u92 92),Z6480,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2306 45),Z7504,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z812,(R (R Z5125 u14 14) u78 78),Z812,Z812⟩,⟨(R u87 Z1615 87),(R Z6819 u92 92),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2515 113),Z3652⟩⟩,⟨⟨⟨Z139,(R (R Z4050 u14 14) u78 78),Z139,Z139⟩,⟨(R u30 (R u22 Z1097 22) 30),Z5388,(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨(R Z1969 u40 40),Z7070,(R Z1969 u40 40),(R Z1969 u40 40)⟩,(R Z2784 u86 86)⟩,⟨⟨(R u87 Z342 87),Z4432,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1278,(R Z6236 u16 16),Z1278,Z1278⟩,⟨Z2205,(R Z7373 u16 16),Z2205,Z2205⟩,(R u124 Z2988 124)⟩,⟨⟨(R u107 Z551 107),(R (R Z4910 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1503,Z6680,Z1503,Z1503⟩,⟨(R u109 Z2323 109),Z7605,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3319⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5142 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R Z6900 u64 64) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,(R u113 Z2552 113),Z3710⟩⟩,⟨⟨⟨Z181,(R (R Z4138 u14 14) u78 78),Z181,Z181⟩,⟨(R u30 (R u22 Z1115 22) 30),Z5678,(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨(R Z2017 u40 40),(R (R Z7226 u64 64) u128 128),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R u87 Z2828 87)⟩,⟨⟨(R u104 Z383 104),Z4584,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1309,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1309,Z1309⟩,⟨(R u107 Z2229 107),(R (R Z7410 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z614 u92 92),Z5032,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u30 (R u22 Z1528 22) 30),Z6745,(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,⟨(R u109 Z2360 109),(R (R Z7666 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3433⟩,⟨⟨(R u87 Z967 87),(R (R Z5160 u14 14) u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1774,(R Z6930 u16 16),Z1774,Z1774⟩,(R u113 Z2613 113),Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z980 87),(R (R Z5168 u14 14) u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1781,(R Z6936 u92 92),Z1781,Z1781⟩,Z2628⟩,⟨⟨Z186,(R (R Z4148 u14 14) u78 78),Z186,Z186⟩,⟨(R u87 Z1179 87),Z5737,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u104 Z2025 104),(R Z7238 u92 92),(R u104 Z2025 104),(R u104 Z2025 104)⟩,(R u87 Z2833 87)⟩,⟨⟨(R u104 Z392 104),Z4608,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1317,(R Z6312 u92 92),Z1317,Z1317⟩,⟨(R u107 Z2235 107),Z7418,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨(R u45 Z631 45),(R (R Z5062 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1572,(R Z6766 u16 16),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7683,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3460⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z1003,Z5195,Z1003,Z1003⟩,⟨(R Z1862 u40 40),Z6969,(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R u124 Z2674 124)⟩,⟨⟨(R u65 Z237 65),(R (R Z4183 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1197 87),Z6042,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u104 Z2089 104),(R Z7308 u16 16),(R u104 Z2089 104),(R u104 Z2089 104)⟩,(R u104 Z2878 104)⟩,⟨⟨Z459,(R (R Z4751 u14 14) u78 78),Z459,Z459⟩,⟨Z1360,Z6432,Z1360,Z1360⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7464,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u109 Z3150 109)⟩,⟨⟨Z753,(R (R Z5086 u14 14) u78 78),Z753,Z753⟩,⟨Z1604,Z6794,Z1604,Z1604⟩,⟨(R u49 Z2496 49),(R (R Z7847 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3984,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1036 u92 92),Z5345,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u109 Z1924 109),(R (R Z7021 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u22 Z2754 22)⟩,⟨⟨Z315,Z4246,Z315,Z315⟩,⟨(R u87 Z1233 87),Z6112,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7338 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z508 u78 78),Z4836,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1418,(R Z6540 u92 92),Z1418,Z1418⟩,⟨(R u45 Z2311 45),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z823,(R (R Z5130 u14 14) u78 78),Z823,Z823⟩,⟨Z1625,(R Z6844 u92 92),Z1625,Z1625⟩,(R u113 Z2521 113),Z3671⟩⟩,⟨⟨⟨Z160,Z4084,Z160,Z160⟩,⟨(R u30 (R u22 Z1104 22) 30),Z5621,(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨(R u104 Z1981 104),(R Z7129 u92 92),(R u104 Z1981 104),(R u104 Z1981 104)⟩,Z2801⟩,⟨⟨Z353,Z4492,Z353,Z353⟩,⟨Z1286,(R (R Z6254 u16 16) u92 92),Z1286,Z1286⟩,⟨(R u43 Z2214 43),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2999⟩,⟨⟨Z559,(R (R Z4916 u14 14) u78 78),Z559,Z559⟩,⟨(R Z1513 u94 94),(R (R Z6706 u64 64) u128 128),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2328 109),(R (R Z7629 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3352⟩,⟨⟨Z923,(R (R Z5148 u14 14) u78 78),Z923,Z923⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6916 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2557 113),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z991,(R (R Z5174 u14 14) u78 78),Z991,Z991⟩,⟨(R u43 Z1802 43),Z6942,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R Z2652 u60 60)⟩,⟨⟨Z190,(R (R Z4156 u14 14) u78 78),Z190,Z190⟩,⟨(R u87 Z1183 87),Z5972,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u104 Z2077 104),(R Z7255 u92 92),(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z2844⟩,⟨⟨Z396,Z4644,Z396,Z396⟩,⟨Z1323,Z6340,Z1323,Z1323⟩,⟨(R u107 Z2239 107),Z7426,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u109 Z659 109),(R (R Z5069 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1578,(R Z6774 u16 16),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7732 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1007,Z5245,Z1007,Z1007⟩,⟨(R u104 Z1870 104),Z6975,(R u104 Z1870 104),(R u104 Z1870 104)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u22 Z263 22),Z4192,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1201,Z6056,Z1201,Z1201⟩,⟨(R u104 Z2093 104),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u104 Z2093 104),(R u104 Z2093 104)⟩,(R Z2888 u128 128)⟩,⟨⟨Z483,(R (R Z4757 u14 14) u78 78),Z483,Z483⟩,⟨Z1383,(R Z6454 u92 92),Z1383,Z1383⟩,⟨(R u107 Z2275 107),(R (R Z7482 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u30 Z3176 30)⟩,⟨⟨Z774,(R (R Z5117 u14 14) u78 78),Z774,Z774⟩,⟨Z1608,(R (R Z6805 u64 64) u128 128),Z1608,Z1608⟩,(R u113 Z2508 113),Z3620⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4008,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1040 u92 92),Z5356,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1939,Z7032,Z1939,Z1939⟩,Z2771⟩,⟨⟨(R u87 Z329 87),Z4276,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1237 87),(R (R Z6168 u64 64) u128 128),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2176,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2176,Z2176⟩,Z2978⟩,⟨⟨(R u43 Z519 43),Z4857,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1425,(R (R (R Z6568 u64 64) u92 92) u128 128),Z1425,Z1425⟩,⟨(R u109 Z2315 109),Z7571,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3252⟩,⟨⟨(R Z827 u78 78),(R (R Z5134 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6868 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2526 49),Z3680⟩⟩,⟨⟨⟨Z172,Z4104,Z172,Z172⟩,⟨(R u22 Z1108 22),Z5656,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u104 Z1985 104),(R Z7185 u16 16),(R u104 Z1985 104),(R u104 Z1985 104)⟩,(R u87 Z2817 87)⟩,⟨⟨Z365,Z4524,Z365,Z365⟩,⟨Z1301,(R Z6266 u16 16),Z1301,Z1301⟩,⟨(R u43 Z2222 43),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R Z587 u16 16),Z4927,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1517 u94 94),Z6716,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2332 45),(R (R Z7642 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3384⟩,⟨⟨(R Z931 u86 86),(R (R Z5152 u14 14) u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1754,(R Z6920 u16 16),Z1754,Z1754⟩,(R u49 Z2579 49),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3843,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z995,(R (R Z5181 u14 14) u78 78),Z995,Z995⟩,⟨(R u107 Z1827 107),(R (R Z6958 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2664⟩,⟨⟨(R u1 Z195 1),(R (R Z4166 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1187 87),(R Z5992 u92 92),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u104 Z2081 104),(R Z7295 u16 16),(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨Z400,Z4696,Z400,Z400⟩,⟨Z1341,(R Z6364 u92 92),Z1341,Z1341⟩,⟨(R u43 Z2243 43),(R (R Z7433 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z665 u78 78),(R (R Z5077 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1585,Z6779,Z1585,Z1585⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R (R Z7765 u64 64) u92 92) u128 128),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1018,Z5254,Z1018,Z1018⟩,⟨Z1877,Z6980,Z1877,Z1877⟩,(R u113 Z2720 113)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4212,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u22 Z1215 22),Z6074,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u104 Z2097 104),(R Z7325 u16 16),(R u104 Z2097 104),(R u104 Z2097 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z489,(R (R Z4762 u14 14) u78 78),Z489,Z489⟩,⟨(R Z1408 u92 92),Z6466,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2299 45),Z7496,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3205 u128 128)⟩,⟨⟨Z809,(R (R Z5121 u14 14) u78 78),Z809,Z809⟩,⟨(R u87 Z1612 87),Z6813,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2512 113),Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1083 87),Z5373,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1965 u40 40),(R Z7056 u16 16),(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2781⟩,⟨⟨Z335,Z4308,Z335,Z335⟩,⟨(R Z1253 u86 86),Z6218,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2202,(R (R Z7360 u16 16) u92 92),Z2202,Z2202⟩,(R u124 Z2985 124)⟩,⟨⟨(R u107 Z545 107),(R (R Z4905 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1468 30),Z6646,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u109 Z2320 109),(R (R Z7577 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5139 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z6882 u64 64) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,(R u113 Z2549 113),Z3688⟩⟩,⟨⟨⟨Z177,(R (R Z4124 u14 14) u78 78),Z177,Z177⟩,⟨(R u30 (R u22 Z1112 22) 30),Z5668,(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z1994,Z7200,Z1994,Z1994⟩,(R u87 Z2822 87)⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4568,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1306,(R Z6284 u16 16),Z1306,Z1306⟩,⟨(R u107 Z2226 107),(R Z7401 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z592,Z5003,Z592,Z592⟩,⟨(R u30 Z1523 30),Z6727,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u109 Z2356 109),(R Z7649 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3417⟩,⟨⟨Z936,(R (R Z5157 u14 14) u78 78),Z936,Z936⟩,⟨Z1769,(R Z6927 u16 16),Z1769,Z1769⟩,(R u113 Z2604 113),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,(R (R Z5186 u14 14) u78 78),Z999,Z999⟩,⟨Z1853,Z6963,Z1853,Z1853⟩,Z2670⟩,⟨⟨(R u65 Z226 65),(R (R Z4174 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1192 87),Z6032,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u104 Z2085 104),(R Z7303 u16 16),(R u104 Z2085 104),(R u104 Z2085 104)⟩,(R u104 Z2869 104)⟩,⟨⟨(R u65 Z440 65),Z4720,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z6400 u64 64) u128 128),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2249 43),(R Z7448 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z748 u16 16),(R (R Z5081 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1600 87),Z6788,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7816 u64 64) u128 128),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3966,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,Z5270,Z1025,Z1025⟩,⟨Z1887,(R (R (R Z7000 u64 64) u92 92) u128 128),Z1887,Z1887⟩,Z2734⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4224,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1219,(R (R Z6098 u64 64) u128 128),Z1219,Z1219⟩,⟨(R u104 Z2101 104),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u104 Z2101 104),(R u104 Z2101 104)⟩,Z2946⟩,⟨⟨Z501,(R (R Z4767 u14 14) u78 78),Z501,Z501⟩,⟨Z1412,Z6486,Z1412,Z1412⟩,⟨(R u45 Z2307 45),Z7507,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3209 u94 94)⟩,⟨⟨Z813,(R (R Z5126 u14 14) u78 78),Z813,Z813⟩,⟨(R u87 Z1616 87),Z6824,(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u113 Z2516 113),Z3653⟩⟩,⟨⟨⟨Z141,(R (R Z4052 u14 14) u78 78),Z141,Z141⟩,⟨(R u22 Z1098 22),Z5587,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u104 Z1972 104),(R (R Z7081 u64 64) u128 128),(R u104 Z1972 104),(R u104 Z1972 104)⟩,(R Z2785 u86 86)⟩,⟨⟨(R u87 Z343 87),Z4468,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1279,(R Z6240 u16 16),Z1279,Z1279⟩,⟨Z2206,(R Z7374 u16 16),Z2206,Z2206⟩,Z2990⟩,⟨⟨(R u107 Z554 107),(R (R Z4911 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1506,(R (R Z6688 u64 64) u128 128),Z1506,Z1506⟩,⟨(R u109 Z2324 109),Z7607,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5143 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1678,(R Z6901 u16 16),Z1678,Z1678⟩,(R u113 Z2553 113),Z3712⟩⟩,⟨⟨⟨Z182,(R (R Z4140 u14 14) u78 78),Z182,Z182⟩,⟨(R u87 Z1175 87),Z5685,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2018 u40 40),Z7227,(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R u87 Z2829 87)⟩,⟨⟨(R u104 Z386 104),Z4588,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1310,Z6296,Z1310,Z1310⟩,⟨(R u107 Z2230 107),Z7411,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z3080 124)⟩,⟨⟨(R Z615 u92 92),Z5034,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u30 (R u22 Z1530 22) 30),(R (R Z6747 u64 64) u128 128),(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u109 Z2361 109),Z7669,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3434⟩,⟨⟨(R u87 Z968 87),(R (R Z5161 u14 14) u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1775,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1775,Z1775⟩,(R u113 Z2614 113),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z986,(R (R Z5170 u14 14) u78 78),Z986,Z986⟩,⟨Z1782,Z6938,Z1782,Z1782⟩,Z2647⟩,⟨⟨Z187,(R (R Z4150 u14 14) u78 78),Z187,Z187⟩,⟨(R u87 Z1180 87),Z5954,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u104 Z2032 104),Z7246,(R u104 Z2032 104),(R u104 Z2032 104)⟩,Z2834⟩,⟨⟨Z393,Z4616,Z393,Z393⟩,⟨(R u30 Z1318 30),Z6332,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u107 Z2236 107),Z7419,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩,⟨⟨(R u45 Z633 45),(R (R Z5063 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1573,(R Z6767 u16 16),Z1573,Z1573⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7684 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,Z5196,Z1004,Z1004⟩,⟨(R Z1863 u40 40),(R (R Z6970 u64 64) u128 128),(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z2677⟩,⟨⟨(R u65 Z239 65),(R (R Z4184 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1198 87),Z6044,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u104 Z2090 104),(R (R Z7310 u16 16) u92 92),(R u104 Z2090 104),(R u104 Z2090 104)⟩,Z2879⟩,⟨⟨Z463,(R (R Z4752 u14 14) u78 78),Z463,Z463⟩,⟨Z1361,(R (R Z6446 u64 64) u128 128),Z1361,Z1361⟩,⟨(R u107 Z2272 107),(R (R Z7467 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z758,(R (R Z5087 u14 14) u78 78),Z758,Z758⟩,⟨Z1605,(R Z6796 u92 92),Z1605,Z1605⟩,⟨(R u49 Z2505 49),(R (R Z7850 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3616⟩⟩,⟨⟨⟨Z87,Z3988,Z87,Z87⟩,⟨(R Z1037 u92 92),Z5347,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u109 Z1925 109),Z7027,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2762⟩,⟨⟨Z318,Z4248,Z318,Z318⟩,⟨(R u87 Z1234 87),Z6122,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7339 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u124 Z2973 124)⟩,⟨⟨(R Z510 u78 78),Z4839,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1419,(R Z6552 u92 92),Z1419,Z1419⟩,⟨(R u45 Z2312 45),Z7557,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z824 u78 78),(R (R Z5131 u14 14) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u30 Z1626 30),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u49 Z2523 49),Z3672⟩⟩,⟨⟨⟨Z161,Z4088,Z161,Z161⟩,⟨(R u22 Z1105 22),Z5636,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u104 Z1982 104),(R (R Z7169 u64 64) u128 128),(R u104 Z1982 104),(R u104 Z1982 104)⟩,Z2804⟩,⟨⟨Z354,Z4496,Z354,Z354⟩,⟨Z1287,(R (R Z6256 u16 16) u92 92),Z1287,Z1287⟩,⟨(R u43 Z2216 43),(R Z7388 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u43 Z3011 43)⟩,⟨⟨Z565,(R (R Z4917 u14 14) u78 78),Z565,Z565⟩,⟨(R Z1514 u94 94),(R (R Z6708 u64 64) u128 128),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2329,(R Z7633 u92 92),Z2329,Z2329⟩,Z3357⟩,⟨⟨Z924,(R (R Z5149 u14 14) u78 78),Z924,Z924⟩,⟨Z1731,(R Z6917 u16 16),Z1731,Z1731⟩,(R u113 Z2558 113),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,(R (R Z5176 u14 14) u78 78),Z992,Z992⟩,⟨(R u107 Z1815 107),(R (R Z6945 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u124 Z2659 124)⟩,⟨⟨Z191,(R (R Z4160 u14 14) u78 78),Z191,Z191⟩,⟨(R u87 Z1184 87),Z5980,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u104 Z2078 104),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z2847⟩,⟨⟨(R u104 Z397 104),Z4648,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u30 Z1324 30),(R (R Z6346 u64 64) u128 128),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2240 107),Z7427,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u109 Z660 109),(R (R Z5071 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1579,(R Z6775 u16 16),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1008,Z5247,Z1008,Z1008⟩,⟨(R u104 Z1874 104),Z6977,(R u104 Z1874 104),(R u104 Z1874 104)⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z269 u14 14),Z4204,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u22 Z1212 22),Z6058,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u104 Z2094 104),(R Z7320 u16 16),(R u104 Z2094 104),(R u104 Z2094 104)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z484 u14 14),(R (R Z4758 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1384,(R Z6456 u92 92),Z1384,Z1384⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z7485 u64 64) u128 128),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R Z3179 u64 64)⟩,⟨⟨Z775,(R (R Z5118 u14 14) u78 78),Z775,Z775⟩,⟨(R u87 Z1609 87),Z6806,(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u113 Z2509 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4012,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1041 u92 92),Z5362,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1943,(R (R Z7033 u64 64) u128 128),Z1943,Z1943⟩,Z2772⟩,⟨⟨Z331,Z4280,Z331,Z331⟩,⟨Z1244,(R Z6170 u16 16),Z1244,Z1244⟩,⟨Z2177,(R (R Z7354 u16 16) u92 92),Z2177,Z2177⟩,Z2979⟩,⟨⟨(R u43 Z522 43),Z4859,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1427,Z6616,Z1427,Z1427⟩,⟨(R u109 Z2316 109),Z7573,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z828,(R (R Z5136 u14 14) u78 78),Z828,Z828⟩,⟨Z1659,Z6874,Z1659,Z1659⟩,(R u49 Z2527 49),Z3682⟩⟩,⟨⟨⟨Z173,Z4108,Z173,Z173⟩,⟨(R u30 (R u22 Z1109 22) 30),Z5659,(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z1986,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1986,Z1986⟩,Z2818⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4548,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1302,(R Z6274 u16 16),Z1302,Z1302⟩,⟨(R u43 Z2223 43),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R Z588 u16 16),Z4939,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1518,Z6718,Z1518,Z1518⟩,⟨(R u45 Z2334 45),(R Z7644 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3392⟩,⟨⟨(R Z932 u86 86),(R (R Z5153 u14 14) u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1755,(R (R Z6922 u16 16) u92 92),Z1755,Z1755⟩,(R u49 Z2588 49),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z996,(R (R Z5182 u14 14) u78 78),Z996,Z996⟩,⟨(R u107 Z1828 107),Z6959,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u124 Z2665 124)⟩,⟨⟨(R u1 Z200 1),(R (R Z4167 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1188 87),Z6014,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u104 Z2082 104),(R (R Z7297 u16 16) u92 92),(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4704,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1342,Z6384,Z1342,Z1342⟩,⟨(R u43 Z2244 43),(R Z7434 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3134 109)⟩,⟨⟨Z724,(R (R Z5078 u14 14) u78 78),Z724,Z724⟩,⟨Z1588,Z6780,Z1588,Z1588⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7802 u64 64) u128 128),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1019,Z5257,Z1019,Z1019⟩,⟨Z1879,(R (R Z6981 u64 64) u128 128),Z1879,Z1879⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z295 u78 78),Z4214,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u22 Z1216 22),Z6086,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u104 Z2098 104),(R Z7327 u16 16),(R u104 Z2098 104),(R u104 Z2098 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z495,(R (R Z4763 u14 14) u78 78),Z495,Z495⟩,⟨(R Z1409 u92 92),Z6476,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2300 45),(R (R Z7500 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z810,(R (R Z5122 u14 14) u78 78),Z810,Z810⟩,⟨(R u87 Z1613 87),Z6814,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2513 113),Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1084 87),Z5380,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R Z1966 u40 40),(R Z7065 u16 16),(R Z1966 u40 40),(R Z1966 u40 40)⟩,(R Z2782 u86 86)⟩,⟨⟨(R u87 Z336 87),Z4312,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1254,(R (R Z6230 u64 64) u128 128),Z1254,Z1254⟩,⟨Z2203,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2203,Z2203⟩,(R u124 Z2986 124)⟩,⟨⟨(R u107 Z547 107),(R (R Z4908 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1471 30),(R (R Z6650 u64 64) u128 128),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2321 109),(R Z7593 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3263⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5140 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z6885 u16 16),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,(R u113 Z2550 113),Z3707⟩⟩,⟨⟨⟨Z178,(R (R Z4126 u14 14) u78 78),Z178,Z178⟩,⟨(R u30 (R u22 Z1113 22) 30),Z5670,(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z2012,(R (R Z7201 u64 64) u128 128),Z2012,Z2012⟩,(R u87 Z2823 87)⟩,⟨⟨Z381,Z4572,Z381,Z381⟩,⟨Z1307,(R Z6286 u16 16),Z1307,Z1307⟩,⟨(R u107 Z2227 107),Z7406,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z602,Z5012,Z602,Z602⟩,⟨(R u30 (R u22 Z1524 22) 30),(R (R Z6730 u64 64) u128 128),(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u109 Z2357 109),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3418⟩,⟨⟨(R Z959 u23 23),(R (R Z5158 u14 14) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1770,(R Z6928 u16 16),Z1770,Z1770⟩,(R u113 Z2605 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1000,(R (R Z5188 u14 14) u78 78),Z1000,Z1000⟩,⟨(R Z1858 u40 40),Z6964,(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R u124 Z2671 124)⟩,⟨⟨(R u65 Z227 65),(R (R Z4176 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1193 87),Z6034,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u104 Z2086 104),(R Z7305 u16 16),(R u104 Z2086 104),(R u104 Z2086 104)⟩,Z2870⟩,⟨⟨(R u65 Z443 65),Z4732,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1355 u92 92) u94 94),Z6404,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2251 43),(R Z7449 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z749 u16 16),(R (R Z5082 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1601,Z6789,Z1601,Z1601⟩,⟨(R u104 Z2476 104),(R (R Z7829 u64 64) u128 128),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3976,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,Z5273,Z1027,Z1027⟩,⟨Z1890,Z7012,Z1890,Z1890⟩,Z2748⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4232,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1220,(R (R Z6100 u64 64) u128 128),Z1220,Z1220⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7333 u16 16) u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2965⟩,⟨⟨Z505,Z4782,Z505,Z505⟩,⟨Z1414,(R (R Z6490 u64 64) u128 128),Z1414,Z1414⟩,⟨(R u45 Z2308 45),(R (R Z7511 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨Z820,(R (R Z5127 u14 14) u78 78),Z820,Z820⟩,⟨Z1617,Z6825,Z1617,Z1617⟩,(R u113 Z2517 113),Z3654⟩⟩,⟨⟨⟨Z156,Z4060,Z156,Z156⟩,⟨(R u22 Z1099 22),Z5596,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u104 Z1973 104),Z7087,(R u104 Z1973 104),(R u104 Z1973 104)⟩,(R Z2786 u86 86)⟩,⟨⟨(R u87 Z345 87),Z4476,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1281,(R Z6244 u16 16),Z1281,Z1281⟩,⟨(R u43 Z2210 43),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2991⟩,⟨⟨(R u107 Z556 107),(R (R Z4912 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1507,Z6694,Z1507,Z1507⟩,⟨(R u109 Z2325 109),(R (R Z7617 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3326⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5144 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6904,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2554 113),Z3713⟩⟩,⟨⟨⟨Z183,(R (R Z4142 u14 14) u78 78),Z183,Z183⟩,⟨(R u87 Z1176 87),Z5710,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2020 u40 40),(R Z7228 u92 92),(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z2830⟩,⟨⟨(R u104 Z388 104),Z4592,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u30 Z1312 30),Z6300,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u107 Z2232 107),Z7412,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R Z616 u92 92),Z5052,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u30 Z1532 30),(R Z6754 u92 92),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 Z2363 109),(R (R Z7672 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3436⟩,⟨⟨(R u87 Z969 87),(R (R Z5163 u14 14) u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1778,Z6933,Z1778,Z1778⟩,(R u113 Z2616 113),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,(R (R Z5172 u14 14) u78 78),Z989,Z989⟩,⟨Z1784,Z6939,Z1784,Z1784⟩,(R Z2650 u60 60)⟩,⟨⟨Z188,(R (R Z4152 u14 14) u78 78),Z188,Z188⟩,⟨(R u87 Z1181 87),Z5956,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2048,(R (R Z7247 u64 64) u128 128),Z2048,Z2048⟩,Z2840⟩,⟨⟨(R u104 Z394 104),Z4620,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u30 Z1319 30),Z6334,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2237 107),(R (R Z7422 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩,⟨⟨(R u45 Z634 45),(R (R Z5064 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1575,(R (R Z6769 u16 16) u92 92),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7686 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1005,Z5198,Z1005,Z1005⟩,⟨Z1866,(R Z6972 u92 92),Z1866,Z1866⟩,(R u113 Z2708 113)⟩,⟨⟨Z244,(R (R Z4186 u14 14) u78 78),Z244,Z244⟩,⟨(R u87 Z1199 87),Z6046,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u104 Z2091 104),(R Z7315 u16 16),(R u104 Z2091 104),(R u104 Z2091 104)⟩,(R u104 Z2882 104)⟩,⟨⟨Z475,(R (R Z4755 u14 14) u78 78),Z475,Z475⟩,⟨Z1362,(R (R Z6448 u64 64) u128 128),Z1362,Z1362⟩,⟨(R u107 Z2273 107),(R (R Z7473 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3153⟩,⟨⟨Z772,(R (R Z5115 u14 14) u78 78),Z772,Z772⟩,⟨(R u87 Z1606 87),Z6801,(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2506 113),Z3618⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4000,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1038,Z5351,Z1038,Z1038⟩,⟨(R u109 Z1930 109),(R (R Z7030 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2763⟩,⟨⟨(R Z323 u23 23),Z4252,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1235 87),Z6156,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2155,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2155,Z2155⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z511 u78 78),Z4847,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1421,(R Z6554 u92 92),Z1421,Z1421⟩,⟨(R u109 Z2313 109),(R (R Z7563 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z825 u78 78),(R (R Z5132 u14 14) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u30 Z1627 30),Z6856,(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R u49 Z2524 49),Z3675⟩⟩,⟨⟨⟨Z164,Z4092,Z164,Z164⟩,⟨(R u30 (R u22 Z1106 22) 30),Z5652,(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨(R u104 Z1983 104),(R Z7175 u16 16),(R u104 Z1983 104),(R u104 Z1983 104)⟩,(R Z2810 u23 23)⟩,⟨⟨Z356,Z4508,Z356,Z356⟩,⟨Z1292,(R Z6262 u16 16),Z1292,Z1292⟩,⟨(R u43 Z2217 43),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u43 Z3018 43)⟩,⟨⟨Z579,(R (R Z4919 u14 14) u78 78),Z579,Z579⟩,⟨(R Z1515 u94 94),(R (R Z6710 u64 64) u128 128),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2330 45),Z7635,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3359⟩,⟨⟨Z929,(R (R Z5150 u14 14) u78 78),Z929,Z929⟩,⟨Z1742,(R Z6918 u16 16),Z1742,Z1742⟩,Z2574,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z993,(R (R Z5178 u14 14) u78 78),Z993,Z993⟩,⟨(R u107 Z1818 107),Z6946,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u124 Z2662 124)⟩,⟨⟨Z192,(R (R Z4164 u14 14) u78 78),Z192,Z192⟩,⟨(R u87 Z1185 87),Z5982,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u104 Z2079 104),(R Z7293 u16 16),(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z2853⟩,⟨⟨(R u104 Z398 104),Z4680,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u30 Z1325 30),(R (R Z6348 u64 64) u128 128),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u107 Z2241 107),Z7429,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u109 Z663 109),(R (R Z5075 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1582,(R Z6776 u16 16),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7759 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1009,Z5248,Z1009,Z1009⟩,⟨(R u104 Z1875 104),Z6978,(R u104 Z1875 104),(R u104 Z1875 104)⟩,(R u113 Z2718 113)⟩,⟨⟨Z277,Z4206,Z277,Z277⟩,⟨(R u22 Z1213 22),(R Z6062 u92 92),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u104 Z2095 104),(R Z7321 u16 16),(R u104 Z2095 104),(R u104 Z2095 104)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z485 u14 14),(R (R Z4759 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1385,Z6462,Z1385,Z1385⟩,⟨(R u107 Z2277 107),(R (R Z7487 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3189⟩,⟨⟨Z776,(R (R Z5119 u14 14) u78 78),Z776,Z776⟩,⟨Z1610,(R Z6808 u92 92),Z1610,Z1610⟩,(R u113 Z2510 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4016,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,Z5363,Z1042,Z1042⟩,⟨Z1962,(R (R Z7035 u64 64) u128 128),Z1962,Z1962⟩,Z2774⟩,⟨⟨(R u87 Z332 87),Z4284,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1245,Z6186,Z1245,Z1245⟩,⟨Z2178,(R (R Z7357 u16 16) u92 92),Z2178,Z2178⟩,(R u124 Z2983 124)⟩,⟨⟨(R u43 Z531 43),Z4903,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1430,(R (R Z6628 u64 64) u128 128),Z1430,Z1430⟩,⟨(R u109 Z2317 109),Z7574,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z829 u78 78),(R (R Z5137 u14 14) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R Z6877 u64 64) u128 128),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,(R u49 Z2528 49),Z3683⟩⟩,⟨⟨⟨Z175,Z4116,Z175,Z175⟩,⟨(R u30 (R u22 Z1110 22) 30),Z5662,(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z1988,Z7191,Z1988,Z1988⟩,(R u87 Z2820 87)⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4556,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1304,(R Z6278 u16 16),Z1304,Z1304⟩,⟨(R u43 Z2224 43),Z7398,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R Z590 u16 16),Z4942,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1520 30),Z6719,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2335 45),(R Z7647 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3399⟩,⟨⟨Z933,(R (R Z5155 u14 14) u78 78),Z933,Z933⟩,⟨Z1756,(R Z6924 u16 16),Z1756,Z1756⟩,(R u113 Z2602 113),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3848,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z997,(R (R Z5183 u14 14) u78 78),Z997,Z997⟩,⟨Z1833,Z6960,Z1833,Z1833⟩,(R u124 Z2668 124)⟩,⟨⟨(R u65 Z221 65),(R (R Z4168 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1189 87),Z6020,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u104 Z2083 104),(R Z7300 u16 16),(R u104 Z2083 104),(R u104 Z2083 104)⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4708,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z6386,Z1343,Z1343⟩,⟨(R u43 Z2246 43),Z7442,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z746 u16 16),(R (R Z5079 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1591,Z6781,Z1591,Z1591⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7811 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3902 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1021,Z5258,Z1021,Z1021⟩,⟨(R u104 Z1880 104),(R (R Z6991 u64 64) u128 128),(R u104 Z1880 104),(R u104 Z1880 104)⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z296 u86 86),Z4216,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u22 Z1217 22),Z6088,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u104 Z2099 104),(R Z7328 u16 16),(R u104 Z2099 104),(R u104 Z2099 104)⟩,(R u113 Z2937 113)⟩,⟨⟨Z499,(R (R Z4764 u14 14) u78 78),Z499,Z499⟩,⟨(R Z1410 u92 92),Z6478,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2301 45),(R Z7502 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨Z811,(R (R Z5123 u14 14) u78 78),Z811,Z811⟩,⟨Z1614,(R (R Z6817 u64 64) u128 128),Z1614,Z1614⟩,(R u113 Z2514 113),Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1093 u86 86),Z5381,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R Z1967 u40 40),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R Z2783 u86 86)⟩,⟨⟨(R u87 Z340 87),Z4424,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1255,(R Z6234 u16 16),Z1255,Z1255⟩,⟨Z2204,(R Z7372 u16 16),Z2204,Z2204⟩,(R u124 Z2987 124)⟩,⟨⟨(R u107 Z548 107),(R (R Z4909 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1492,Z6674,Z1492,Z1492⟩,⟨(R u109 Z2322 109),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3317⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5141 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1676 u92 92) u128 128),Z6897,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,(R u113 Z2551 113),Z3708⟩⟩,⟨⟨⟨Z179,(R (R Z4128 u14 14) u78 78),Z179,Z179⟩,⟨(R u22 Z1114 22),Z5671,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2015,Z7215,Z2015,Z2015⟩,Z2827⟩,⟨⟨Z382,Z4576,Z382,Z382⟩,⟨(R u30 Z1308 30),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u107 Z2228 107),Z7407,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z612 u92 92),Z5023,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u30 Z1526 30),(R Z6732 u16 16),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u109 Z2358 109),Z7663,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3432⟩,⟨⟨Z960,(R (R Z5159 u14 14) u78 78),Z960,Z960⟩,⟨Z1771,(R Z6929 u16 16),Z1771,Z1771⟩,(R u113 Z2612 113),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1001,(R (R Z5189 u14 14) u78 78),Z1001,Z1001⟩,⟨(R Z1859 u40 40),Z6966,(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R u124 Z2672 124)⟩,⟨⟨(R u65 Z231 65),(R (R Z4181 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1195 87),(R Z6038 u16 16),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u104 Z2087 104),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u104 Z2087 104),(R u104 Z2087 104)⟩,(R u104 Z2872 104)⟩,⟨⟨(R u65 Z449 65),(R (R Z4733 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z6412 u92 92),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2269 107),(R Z7451 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z750,(R (R Z5083 u14 14) u78 78),Z750,Z750⟩,⟨Z1602,(R (R Z6792 u64 64) u128 128),Z1602,Z1602⟩,⟨(R u104 Z2479 104),(R (R Z7831 u64 64) u128 128),(R u104 Z2479 104),(R u104 Z2479 104)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3978 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1028,Z5276,Z1028,Z1028⟩,⟨(R u45 Z1892 45),(R (R Z7015 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u22 Z2749 22)⟩,⟨⟨Z300,Z4236,Z300,Z300⟩,⟨Z1221,(R Z6106 u16 16),Z1221,Z1221⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7335 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2968 u60 60)⟩,⟨⟨(R Z506 u78 78),Z4787,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1415,(R (R Z6492 u64 64) u128 128),Z1415,Z1415⟩,⟨(R u45 Z2309 45),(R Z7512 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3211⟩,⟨⟨Z821,(R (R Z5128 u14 14) u78 78),Z821,Z821⟩,⟨(R u87 Z1618 87),(R (R Z6828 u64 64) u128 128),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2518 113),Z3656⟩⟩,⟨⟨⟨Z158,Z4076,Z158,Z158⟩,⟨(R u30 (R u22 Z1100 22) 30),Z5597,(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1975,(R (R Z7106 u64 64) u128 128),Z1975,Z1975⟩,Z2787⟩,⟨⟨(R u87 Z346 87),Z4480,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1283,(R Z6246 u16 16),Z1283,Z1283⟩,⟨(R u43 Z2212 43),(R Z7379 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2992⟩,⟨⟨(R u107 Z557 107),(R (R Z4913 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1509,(R (R Z6698 u64 64) u128 128),Z1509,Z1509⟩,⟨(R u109 Z2326 109),Z7623,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3339⟩,⟨⟨Z883,(R (R Z5146 u14 14) u78 78),Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6905,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2555 113),Z3716⟩⟩,⟨⟨⟨Z184,(R (R Z4144 u14 14) u78 78),Z184,Z184⟩,⟨(R u87 Z1177 87),Z5713,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2021 u40 40),Z7234,(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u87 Z2831 87)⟩,⟨⟨Z390,Z4600,Z390,Z390⟩,⟨(R u30 Z1313 30),Z6302,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u107 Z2233 107),(R Z7413 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩,⟨⟨(R Z617 u92 92),(R (R Z5057 u14 14) u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u30 (R u22 Z1534 22) 30),(R Z6764 u16 16),(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,⟨(R Z2381 u78 78),Z7678,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3437⟩,⟨⟨Z971,(R (R Z5164 u14 14) u78 78),Z971,Z971⟩,⟨Z1779,Z6934,Z1779,Z1779⟩,(R u113 Z2617 113),Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30011 ok30011)
