import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s35301 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 8707691956389057855526) (lf 57349)) (node (lf 15503646887) (lf 1144026468625399884) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 9150512902146787754038) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 6789149491433807593480) (lf 15638241477) (lf 15638241477))) (node (node (lf 40134926082057) (lf 3457359) (lf 8560226095687728234544) (lf 40134926082057)) (node (lf 16040583335) (lf 927847081589604368) (lf 16040583335) (lf 16040583335)) (node (lf 61028197523471) (lf 8265096220299510841420) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722712141) (lf 738667308729532428) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 8855337958876459368472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762089264516544363790356) (lf 116008409333780) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8892402629997261095088) (lf 8707655914397899292686) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7969822190145161576596) (lf 927848736225869854) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35738356260913) (lf 864791188308672552) (lf 35738356260913) (lf 35738356260913)) (node (lf 614427) (lf 1004417077924724784) (lf 614427) (lf 614427)) (node (lf 17114816755) (lf 104464342564924) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1597587) (lf 3260709) (lf 8560081977201117233194) (lf 1597587)) (node (lf 31338833158153) (lf 1117024662070427760) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560226109437932765320) (lf 9150485886046581620800) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 7674638242969750470664) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 3440993) (lf 8707718987882426777656) (lf 11476770955)) (node (lf 35737416572945) (lf 1080976068271767568) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712209) (lf 9372062995410194464846) (lf 1712209) (lf 1712209)) (node (lf 69826438291535) (lf 8781415867995595816972) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14295441557) (lf 13086556176) (lf 14295441557) (lf 14295441557)) (node (lf 11511308765289750265880) (lf 9150593950447406153752) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 581655) (lf 129757338665068) (lf 581655) (lf 581655)) (node (lf 16712114419) (lf 765693304540315668) (lf 16712114419) (lf 16712114419))) (node (node (lf 10805747853) (lf 131954482479144) (lf 10805747853) (lf 10805747853)) (node (lf 12953460897) (lf 1144019866924613672) (lf 12953460897) (lf 12953460897)) (node (lf 794719) (lf 127558314950716) (lf 794719) (lf 794719)) (node (lf 17114783935) (lf 1071984265401319528) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 13221568645) (lf 3506487) (lf 7674728333653995716650) (lf 13221568645)) (node (lf 7315218469) (lf 1143997876691730448) (lf 7315218469) (lf 7315218469)) (node (lf 1679437) (lf 9371900858127027437632) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820872) (lf 8707718961494147710984) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 17043571204103) (lf 3457387) (lf 1098992666072973372) (lf 17043571204103)) (node (lf 16443138213) (lf 1144046255204073488) (lf 16443138213) (lf 16443138213)) (node (lf 62127843418129) (lf 1004407179635572744) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718415) (lf 8707691942095406694412) (lf 17114718415) (lf 17114718415))) (node (node (lf 84022336846697872777953286) (lf 123158389325840) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8254890035) (lf 7600878300367170224158) (lf 8254890035) (lf 8254890035)) (node (lf 2023575) (lf 1062965521542905892) (lf 2023575) (lf 2023575)) (node (lf 16712130791) (lf 90170691387428) (lf 16712130791) (lf 16712130791))) (node (node (lf 8191210140627843104918) (lf 900825489529700416) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 1080977167783411752) (lf 117111747322053) (lf 117111747322053)) (node (lf 1013431976446263456) (lf 1062965524495695952) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 16712081633) (lf 6789194542823244169252) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 8560118009296671146032) (lf 11208302727)) (node (lf 12819243179) (lf 116553870016528) (lf 12819243179) (lf 12819243179)) (node (lf 130305886871749) (lf 9150512912042392404040) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 6493920523659648335884) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898509) (lf 3309941) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508519) (lf 7379517368183718068248) (lf 65424767508519) (lf 65424767508519)) (node (lf 1008921229322191048) (lf 1004399483322499084) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192107241) (lf 666610814203101198) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84628054252196339615170568) (lf 927848735823216664) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823350956087) (lf 9371846796239801221150) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564368537) (lf 1004407181917274154) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543863466033208) (lf 93469226270762) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 417827) (lf 918844288233209928) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 8265006136212335362102) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 738678308946083848) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 8707718976887310499876) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3375385) (lf 1044926379994873894) (lf 1106053)) (node (lf 31338833174565) (lf 1117005970372755534) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485861384) (lf 9150539923744552026166) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 8707610875103090622472) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370119) (lf 3375445) (lf 936846584397135922) (lf 110511187370119)) (node (lf 1071961176731369638) (lf 1116998268757737488) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644900102929432590) (lf 8855446073854818779212) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177963) (lf 8707601870102859120652) (lf 16175177963) (lf 16175177963))) (node (node (lf 46730922074131) (lf 10939293712) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953558569) (lf 7822338305145354944536) (lf 35737953558569) (lf 35737953558569)) (node (lf 972894631594852500) (lf 122606687879206) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986896947) (lf 1044913185855340558) (lf 7986896947) (lf 7986896947))) (node (node (lf 1269787) (lf 1080971123556745246) (lf 1269787) (lf 1269787)) (node (lf 11806208975238779568176) (lf 954863182198259752) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 2056415) (lf 1062965522482430002) (lf 2056415) (lf 2056415)) (node (lf 2007277) (lf 129753110380604) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 828755793951522858) (lf 1409359877)) (node (lf 57728186064937) (lf 1144050657881211000) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663051) (lf 8265060184905422045248) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 828737102253850632) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 3539297) (lf 882809985133166652) (lf 13624270987)) (node (lf 11216124835161333628944) (lf 1008919572671741968) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 44535523155985) (lf 9150666041026793046100) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194347) (lf 792710504258076684) (lf 16175194347) (lf 16175194347))) (node (node (lf 1220741) (lf 105564055535632) (lf 1220741) (lf 1220741)) (node (lf 106115288719513) (lf 9372062965723380514840) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827033) (lf 950352990869733412) (lf 1827033) (lf 1827033)) (node (lf 16712114389) (lf 8707655917696434176020) (lf 16712114389) (lf 16712114389))) (node (node (lf 10335977612) (lf 864791194952532022) (lf 10335977612) (lf 10335977612)) (node (lf 581699) (lf 1008916274136809512) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 129757338239036) (lf 1843423) (lf 1843423)) (node (lf 2089201) (lf 6789149506826970382372) (lf 2089201) (lf 2089201)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 8707800044979138199594) (lf 11074183301)) (node (lf 4094042149) (lf 900806791724777488) (lf 4094042149) (lf 4094042149)) (node (lf 59928820162629) (lf 9150666030031676768320) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205487591464) (lf 8781587002582412951560) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9961376916589078724614) (lf 3342703) (lf 1071986461069115452) (lf 9961376916589078724614)) (node (lf 16443187349) (lf 7822131139562495524888) (lf 16443187349) (lf 16443187349)) (node (lf 62128917192721) (lf 1004417075240370184) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 1044912086343712780) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282175639) (lf 136350381572112) (lf 12282175639) (lf 12282175639)) (node (lf 3422904347) (lf 7379562407478526738462) (lf 3422904347) (lf 3422904347)) (node (lf 5973385289) (lf 1004403883113906214) (lf 5973385289) (lf 5973385289)) (node (lf 17114783975) (lf 1044925284241702948) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805829785) (lf 927848738507571264) (lf 10805829785) (lf 10805829785)) (node (lf 125908377247941) (lf 1117009263874179112) (lf 125908377247941) (lf 125908377247941)) (node (lf 942187) (lf 5239505895649074839560) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 8560081973902582349860) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 936845484885508144) (lf 13355835527)) (node (lf 11879637135) (lf 139646432772112) (lf 11879637135) (lf 11879637135)) (node (lf 114912724033677) (lf 9150539933640156676168) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133265261412394) (lf 747685508469276684) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 26939175837705) (lf 3408249) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107957927) (lf 9150404799263056248856) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080987069898653896) (lf 1062965519932293132) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192074417) (lf 87970460172302) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88520954929289) (lf 1080953530968047640) (lf 88520954929289) (lf 88520954929289)) (node (lf 8523341855) (lf 8855355976573503766558) (lf 8523341855) (lf 8523341855)) (node (lf 16711885001) (lf 1044951123436044330) (lf 16711885001) (lf 16711885001)) (node (lf 16712130805) (lf 1062942981286101034) (lf 16712130805) (lf 16712130805))) (node (node (lf 1466531) (lf 1008916274136809539) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 7600959378354602573878) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 87970057519112) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 8707800041680603316260) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 8707908129171172032550) (lf 1597573)) (node (lf 26940786663433) (lf 1080980471888609364) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035269) (lf 9150666024534118629430) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 765686707470549000) (lf 1892455) (lf 1892455))) (node (node (lf 109960357789828) (lf 3424599) (lf 882806686598266936) (lf 109960357789828)) (node (lf 1071961176328683662) (lf 954873077803057168) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131405666967695) (lf 8265096221399022469198) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177933) (lf 6494019602851450667020) (lf 16175177933) (lf 16175177933))) (node (node (lf 1243039678052057092) (lf 89620398407696) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524279136297) (lf 8855364980474223640600) (lf 66524279136297) (lf 66524279136297)) (node (lf 729159) (lf 122607358967856) (lf 729159) (lf 729159)) (node (lf 9224480056519836713138) (lf 8560226076996030562318) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302683) (lf 107214597963816) (lf 1302683) (lf 1302683)) (node (lf 1441187618913452080) (lf 1144014369366392872) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1728667) (lf 1044957721445335096) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529118) (lf 936853186835775550) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483134469) (lf 3375405) (lf 855777391849996330) (lf 2483134469)) (node (lf 352267) (lf 864774695634010128) (lf 352267) (lf 352267)) (node (lf 7181295691) (lf 7822347334334842257472) (lf 7181295691) (lf 7181295691)) (node (lf 1908841) (lf 8707691939896383438856) (lf 1908841) (lf 1908841))) (node (node (lf 5167521805) (lf 3342691) (lf 1098982770468175932) (lf 5167521805)) (node (lf 11289920813158002606098) (lf 1008922871206674448) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62128917192783) (lf 9372026976508780085344) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114734831) (lf 8560081960708442816524) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237015) (lf 109964249595920) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 918821190502776862) (lf 16711622809) (lf 16711622809)) (node (lf 1728711) (lf 1004403882979688484) (lf 1728711) (lf 1728711)) (node (lf 2007253) (lf 936830091722719252) (lf 2007253) (lf 2007253))) (node (node (lf 10551960982613777399830) (lf 918841538581725238) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 927853678659469352) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 1004417078864248894) (lf 1843297) (lf 1843297)) (node (lf 17114800321) (lf 8781397866791225835556) (lf 17114800321) (lf 17114800321)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 9003074050948594499626) (lf 1006706695)) (node (lf 7315365937) (lf 1080950779503951888) (lf 7315365937) (lf 7315365937)) (node (lf 59928551661581) (lf 7822338331533634011208) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388489) (lf 8781713103371979554824) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13892706443) (lf 3457393) (lf 8707800055974254477374) (lf 13892706443)) (node (lf 134152768077972) (lf 864774695634141208) (lf 134152768077972) (lf 134152768077972)) (node (lf 132505178595533) (lf 122606285062156) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856716849) (lf 8707718963693170966540) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282224791) (lf 139648916504592) (lf 12282224791) (lf 12282224791)) (node (lf 11585104751533024952346) (lf 8855301933377975222302) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 8120967257) (lf 950356289807319082) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 765703206855852070) (lf 2039929) (lf 2039929))) (node (node (lf 123705863954585) (lf 1008913531800387648) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412634141899923931268) (lf 1144037459110920232) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 6493884492663606050824) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 7010591500505180471332) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13745036271623) (lf 3424585) (lf 1098975073886765104) (lf 13745036271623)) (node (lf 16040468623) (lf 927841584031383568) (lf 16040468623) (lf 16040468623)) (node (lf 936861435992506508) (lf 9150666034429723279432) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906726059) (lf 87970325954572) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035244958226898321416) (lf 3506553) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 135802102669479) (lf 7822284261949826400280) (lf 135802102669479) (lf 135802102669479)) (node (lf 679955) (lf 1004396184921784334) (lf 679955) (lf 679955)) (node (lf 132507057856721) (lf 1062937482520002574) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715631349909) (lf 1144021517937393688) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953575583) (lf 9371873817837565493278) (lf 12953575583) (lf 12953575583)) (node (lf 761939) (lf 1071979318270083114) (lf 761939) (lf 761939)) (node (lf 9187586568371679461560) (lf 855780696961564720) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 125355399856260) (lf 1117002671837872200) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259987013) (lf 9150485880549023481910) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 6493992579054663139336) (lf 7047258149) (lf 7047258149)) (node (lf 3293455) (lf 765703200144965670) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 792726996932493354) (lf 1597575)) (node (lf 57727112241161) (lf 1080987066810892384) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013001) (lf 7600959383852160712768) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 6789194527430081380360) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3490139) (lf 1071957873766400056) (lf 1006739467)) (node (lf 7583703081) (lf 1144024264971190288) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 8855446074954330406990) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574827) (lf 7231889365801174908940) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1220755) (lf 86865915133968) (lf 1220755) (lf 1220755)) (node (lf 66524816023577) (lf 8855392002071987912728) (lf 66524816023577) (lf 66524816023577)) (node (lf 679959) (lf 122608298491966) (lf 679959) (lf 679959)) (node (lf 1675405039932162148) (lf 87970862825492) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10671579275) (lf 113262784528424) (lf 10671579275) (lf 10671579275)) (node (lf 12953575585) (lf 954868679756480552) (lf 12953575585) (lf 12953575585)) (node (lf 1126021966727823514) (lf 116011630624828) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 115457101795695841518534718) (lf 1062957274937262148) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630814725) (lf 3195187) (lf 1062942977796046890) (lf 4630814725)) (node (lf 3288686605) (lf 954846689523597328) (lf 3288686605) (lf 3288686605)) (node (lf 13758980235) (lf 9371873836529263165504) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 1044909887320457224) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13758472325) (lf 3260777) (lf 1071964470836232252) (lf 13758472325)) (node (lf 12416606373) (lf 1080987063388209168) (lf 12416606373) (lf 12416606373)) (node (lf 62127843418185) (lf 1004393985495842824) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943823) (lf 801717703512834060) (lf 16040943823) (lf 16040943823))) (node (node (lf 3691192343) (lf 113262784528400) (lf 3691192343) (lf 3691192343)) (node (lf 4228358187) (lf 1116979577059868702) (lf 4228358187) (lf 4228358187)) (node (lf 2023647) (lf 1004407181514620964) (lf 2023647) (lf 2023647)) (node (lf 8523800691) (lf 747687708834709540) (lf 8523800691) (lf 8523800691))) (node (node (lf 88521357615247) (lf 1080963977066709046) (lf 88521357615247) (lf 88521357615247)) (node (lf 46734412128261) (lf 1117004865827602472) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348688) (lf 1071979319612260414) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2040001) (lf 7010528450110397169700) (lf 2040001) (lf 2040001)))) (node (node (node (lf 4764852231) (lf 3522881) (lf 828759092486406192) (lf 4764852231)) (node (lf 7315169293) (lf 105557411561488) (lf 7315169293) (lf 7315169293)) (node (lf 100344827939109294114947084) (lf 9371864833728054919240) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110461640) (lf 639588116927201292) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13892837519) (lf 3359091) (lf 8707800059272789360708) (lf 13892837519)) (node (lf 34638441930803) (lf 1080947480969150488) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085556937) (lf 1004396184787566604) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992464) (lf 8707800028486463782924) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 31337759285257) (lf 107212584583192) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592311) (lf 7822320294045380313118) (lf 4362592311) (lf 4362592311)) (node (lf 8120901657) (lf 1004403883382341674) (lf 8120901657) (lf 8120901657)) (node (lf 66528306077753) (lf 1062940782262845478) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1008911880453079192) (lf 1080971125838446656) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5302198343) (lf 7379562420672666271798) (lf 5302198343) (lf 5302198343)) (node (lf 1990887) (lf 720654014831771656) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 936838887815741476) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40133852209157) (lf 3490125) (lf 8707718983484380266544) (lf 40133852209157)) (node (lf 12819193999) (lf 1116992771199516688) (lf 12819193999) (lf 12819193999)) (node (lf 1695823) (lf 8265069198701746569292) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 6125057699778824273932) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389090457605734408) (lf 3416479) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 135801968418983) (lf 9371810764144247308312) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728659) (lf 1004417075643023374) (lf 1728659) (lf 1728659)) (node (lf 132507057660081) (lf 765690006005432334) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 119309428072601) (lf 864780749256523806) (lf 119309428072601) (lf 119309428072601)) (node (lf 17114325151) (lf 8855446048566051340318) (lf 17114325151) (lf 17114325151)) (node (lf 680011) (lf 116010288382000) (lf 680011) (lf 680011)) (node (lf 1007723) (lf 101165807665208) (lf 1007723) (lf 1007723))) (node (node (lf 10847144904496058220550) (lf 954875284275494988) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120437257) (lf 9150503894947532996662) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 8560027915313891016712) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 8560081975002093977638) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155653) (lf 3293461) (lf 855775192826740774) (lf 155653)) (node (lf 127005875298439) (lf 954876383787122766) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877828) (lf 9371873831031705026614) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 747672308961034248) (lf 15638241445) (lf 15638241445))) (node (node (lf 79790579942186610048679940) (lf 3490127) (lf 8707800048277673082928) (lf 79790579942186610048679940)) (node (lf 16040386703) (lf 954868679756480528) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465414) (lf 8855392030659290234956) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722662989) (lf 7010501415318493364236) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 9150485864056349065240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 1062965520469164052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 828740400788733966) (lf 1990771) (lf 1990771))) (node (node (lf 7969822186296669536392) (lf 954870333990141982) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356228145) (lf 900819985864507432) (lf 35738356228145) (lf 35738356228145)) (node (lf 1007643) (lf 1062965522348212272) (lf 1007643) (lf 1007643)) (node (lf 17114816747) (lf 107762877497404) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 8707655929791062081578) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 1144046259834699888) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262138234951729288) (lf 9371846814931498893376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 8560081958509419560968) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 3473761) (lf 7674728341350577111096) (lf 13624254603)) (node (lf 62126769446953) (lf 1117004865827602448) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535523156041) (lf 8855446078252865290324) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503584177088541573222) (lf 9002776796880513089548) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10268876933) (lf 100060054863888) (lf 10268876933) (lf 10268876933)) (node (lf 12953526455) (lf 9371954879332323426328) (lf 12953526455) (lf 12953526455)) (node (lf 974871) (lf 130856044986478) (lf 974871) (lf 974871)) (node (lf 16443662549) (lf 8707628896098669903892) (lf 16443662549) (lf 16443662549))) (node (node (lf 87971266199692) (lf 136352529055784) (lf 87971266199692) (lf 87971266199692)) (node (lf 869299194036617376) (lf 918844280247222312) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 778319) (lf 129749620514876) (lf 778319) (lf 778319)) (node (lf 17114718399) (lf 1071986464424575084) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 10000375941) (lf 3178809) (lf 8707746001783609655338) (lf 10000375941)) (node (lf 4093992973) (lf 86864103194640) (lf 4093992973) (lf 4093992973)) (node (lf 44535388921925) (lf 8855446067257749012544) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205487820840) (lf 7674728314962298044424) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 43432789811215) (lf 3195245) (lf 1062977062656868412) (lf 43432789811215)) (node (lf 16443138197) (lf 1144050653250650128) (lf 16443138197) (lf 16443138197)) (node (lf 62128917192777) (lf 936823494854443016) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017742) (lf 855760899175579660) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268893331) (lf 131952334995472) (lf 10268893331) (lf 10268893331)) (node (lf 4228276267) (lf 8855256897381701435422) (lf 4228276267) (lf 4228276267)) (node (lf 9076798002143725928598) (lf 1062972118612672548) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130743) (lf 855774099891798052) (lf 16712130743) (lf 16712130743))) (node (node (lf 8191210140627843104910) (lf 900827140743299136) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840344261) (lf 1117005965339246632) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 1071979320820219984) (lf 843877) (lf 843877)) (node (lf 16712081601) (lf 792723698397610020) (lf 16712081601) (lf 16712081601)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 8707691961886615994416) (lf 13355786375)) (node (lf 11879669903) (lf 123151745089552) (lf 11879669903) (lf 11879669903)) (node (lf 112713566560397) (lf 9371873840927309676616) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 666609714691473420) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854089) (lf 3342709) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407855638) (lf 7527091320773662916632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080978823360118984) (lf 116007872462860) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175194349) (lf 738678309348737038) (lf 16175194349) (lf 16175194349))) (node (node (lf 10330573028832560988168) (lf 954870333587488792) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823350956063) (lf 7600977379558972555294) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272265) (lf 950367284923760682) (lf 15101272265) (lf 15101272265)) (node (lf 113643491687329514818043960) (lf 882798996190953514) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1351843) (lf 927851487487967304) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 8855301946572114755638) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 765699906710355976) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 7674728330355460833316) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 1062940778772791334) (lf 1138821)) (node (lf 22542605918217) (lf 1144027563506122787) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 9371900852629469298742) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 8781397851398063046664) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187370117) (lf 3391829) (lf 1062947375842558002) (lf 110511187370117)) (node (lf 1071953479747289230) (lf 1144019866924613648) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100949364644899552838074382) (lf 9150593979034708475980) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726093) (lf 9002749775282748817420) (lf 15906726093) (lf 15906726093))) (node (node (lf 46730922074117) (lf 107214597963811) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737953558553) (lf 8855355973274968883224) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098997070630109332) (lf 116009886548010) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 111830139851395719213236274) (lf 1062927584633257998) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 253979) (lf 1116999920575774750) (lf 253979) (lf 253979)) (node (lf 1441187619047702584) (lf 1008906378532012072) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826971) (lf 116010825252920) (lf 1826971) (lf 1826971)) (node (lf 16779215084) (lf 130852622024764) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 7010591503803715354666) (lf 2483101701)) (node (lf 57727649128457) (lf 711652306021711888) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302231115) (lf 8855355995265201438784) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 7010591485112017682440) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 3162467) (lf 936853181466918972) (lf 11476885643)) (node (lf 16174817457) (lf 1080977167783411728) (lf 16174817457) (lf 16174817457)) (node (lf 53331750412361) (lf 9372026969911710318676) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192058063) (lf 7010555458514021908492) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295408773) (lf 105557613084688) (lf 14295408773) (lf 14295408773)) (node (lf 136901614297241) (lf 819741997224230942) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777863) (lf 1004396186398179364) (lf 1777863) (lf 1777863)) (node (lf 2040053) (lf 828743699323617300) (lf 2040053) (lf 2040053))) (node (node (lf 10738630796) (lf 878307492667850806) (lf 10738630796) (lf 10738630796)) (node (lf 614467) (lf 1080973869248479272) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 130856849883196) (lf 1827023) (lf 1827023)) (node (lf 2089185) (lf 747687702123823140) (lf 2089185) (lf 2089185)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 8781587021274110623786) (lf 13221666949)) (node (lf 3288637453) (lf 918821190502694928) (lf 3288637453) (lf 3288637453)) (node (lf 44535388872717) (lf 9372026958916594040896) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205353373736) (lf 9002947931467330224136) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9961593089371192508422) (lf 3375473) (lf 1099008059235991612) (lf 9961593089371192508422)) (node (lf 16443023509) (lf 8855148807692109463576) (lf 16443023509) (lf 16443023509)) (node (lf 101553901283135817486237712) (lf 1044957718224109576) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856946225) (lf 1062926485121630220) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546515) (lf 136347495456784) (lf 10671546515) (lf 10671546515)) (node (lf 11584834534455200006170) (lf 7527136360068471586846) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8120901717) (lf 122606687060006) (lf 8120901717) (lf 8120901717)) (node (lf 17114783927) (lf 1062939682751217700) (lf 17114783927) (lf 17114783927))) (node (node (lf 12953329823) (lf 954868685058244672) (lf 12953329823) (lf 12953329823)) (node (lf 117111747289221) (lf 1144030862041055272) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 720652915320127496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 8707655926492527198244) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 1044931877553012784) (lf 13356032135)) (node (lf 16040468647) (lf 864791188308672528) (lf 16040468647) (lf 16040468647)) (node (lf 130306155323533) (lf 8855446071655795523656) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 765699906978791436) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 3424633) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015777091751) (lf 9371765728147973521432) (lf 105015777091751) (lf 105015777091751)) (node (lf 696403) (lf 122606285078542) (lf 696403) (lf 696403)) (node (lf 16175194321) (lf 855771899660582926) (lf 16175194321) (lf 16175194321))) (node (node (lf 101715631349911) (lf 1080947480969371672) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823216672799) (lf 9371864810638310735902) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564270233) (lf 1062965521945559082) (lf 14564270233) (lf 14564270233)) (node (lf 16712114409) (lf 1098971778305130538) (lf 16712114409) (lf 16712114409))) (node (node (lf 1351717) (lf 1008916280780783688) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 7822320307239519846454) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 936836692550746120) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 8707908128071660404772) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 8781695105466144456742) (lf 1138823)) (node (lf 57727649128487) (lf 1117009268907638868) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455598217) (lf 9372026953419035902006) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 7674611221371986198536) (lf 7449944167) (lf 7449944167))) (node (node (lf 109961364447366) (lf 3490135) (lf 936849882932019256) (lf 109961364447366)) (node (lf 1450033) (lf 1008916274136809488) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 8855392031758801862734) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676941) (lf 6789167508031340363788) (lf 15906676941) (lf 15906676941))) (node (node (lf 1243039678253408260) (lf 83567380201488) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 66524279136281) (lf 9150512885654113337368) (lf 66524279136281) (lf 66524279136281)) (node (lf 974937) (lf 122607895838776) (lf 974937) (lf 974937)) (node (lf 2007157) (lf 8707800029585975410702) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 107215269134376) (lf 1269907) (lf 1269907)) (node (lf 12953575609) (lf 900825483422728232) (lf 12953575609) (lf 12953575609)) (node (lf 2056395) (lf 1062972119954849848) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902398014) (lf 1062953976402378814) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630618117) (lf 3178801) (lf 882798990016872490) (lf 4630618117)) (node (lf 128654337392778) (lf 900803493189845008) (lf 128654337392778) (lf 128654337392778)) (node (lf 5302214667) (lf 8265069192104676802624) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642343) (lf 855758700152324104) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5167489029) (lf 3178857) (lf 936856480001851452) (lf 5167489029)) (node (lf 12282388627) (lf 1080980466318344208) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412305) (lf 9372063005305799114848) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194319) (lf 8707655913298387664908) (lf 16175194319) (lf 16175194319))) (node (node (lf 1677910035) (lf 112155286855696) (lf 1677910035) (lf 1677910035)) (node (lf 136902151184537) (lf 954849988058611742) (lf 136902151184537) (lf 136902151184537)) (node (lf 2023635) (lf 116009483075620) (lf 2023635) (lf 2023635)) (node (lf 2023543) (lf 1044916484390223892) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399822) (lf 927848737836482614) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 954875276826345512) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 1044957721847988286) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114734817) (lf 6494019616045590200356) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 9003083058147849257002) (lf 2617319431)) (node (lf 7315267597) (lf 1116979577059786768) (lf 7315267597) (lf 7315267597)) (node (lf 100344827939109294114947140) (lf 8265060189303468556360) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 720654015100207116) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10671480967) (lf 3482023) (lf 8781587032269226901566) (lf 10671480967)) (node (lf 134152365310100) (lf 918817891967893528) (lf 134152365310100) (lf 134152365310100)) (node (lf 123709085573321) (lf 950349690724188172) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 7674728317161321299980) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159239) (lf 139646432993296) (lf 12282159239) (lf 12282159239)) (node (lf 11585104751532353863706) (lf 9150449838557864919070) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 6510288921) (lf 1004399485335765034) (lf 6510288921) (lf 6510288921)) (node (lf 66528440393833) (lf 828753601639153702) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12953329817) (lf 1080969471201902627) (lf 12953329817) (lf 12953329817)) (node (lf 8412670170696942895236) (lf 1117024657037197352) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 630578718649188360) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 8560118002699601379364) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133315338247) (lf 3457353) (lf 7231979457584931782704) (lf 40133315338247)) (node (lf 12819194023) (lf 954863182198259728) (lf 12819194023) (lf 12819194023)) (node (lf 1062963875027697804) (lf 9372026963314640552008) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16846282987) (lf 855771899526365196) (lf 16846282987) (lf 16846282987))) (node (node (lf 10035389073414974177288) (lf 3539321) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015642841255) (lf 8265006119719660945432) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745107) (lf 116008006680590) (lf 1745107) (lf 1745107)) (node (lf 132507057856689) (lf 738668408241160206) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 101715094446217) (lf 107212987236382) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819292319) (lf 8265096195010743402526) (lf 12819292319) (lf 12819292319)) (node (lf 761931) (lf 1098994318964588586) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 936845490254381104) (lf 2056315) (lf 2056315))) (node (node (lf 1368103) (lf 1144024269602144328) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 9371846809433940754486) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 738665109706276872) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 6567833615037838524454) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 7010555475006696325162) (lf 1204363)) (node (lf 31339370061861) (lf 1080987068958376032) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035209) (lf 7822320312737077985344) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 792708305234821128) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885804043) (lf 3318163) (lf 1098979471933276216) (lf 2885804043)) (node (lf 4362477585) (lf 927853678659469328) (lf 4362477585) (lf 4362477585)) (node (lf 8781650092566125297806) (lf 9150593980134220103758) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856929871) (lf 7674611223571009454092) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14295408787) (lf 107212987154448) (lf 14295408787) (lf 14295408787)) (node (lf 66524279021593) (lf 9150539907251877609496) (lf 66524279021593) (lf 66524279021593)) (node (lf 778311) (lf 116012436684880) (lf 778311) (lf 778311)) (node (lf 13724918087124272316500) (lf 855771900063236116) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10805797013) (lf 116561319460904) (lf 10805797013) (lf 10805797013)) (node (lf 106115288670369) (lf 1008911876090232872) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321749) (lf 116012436029500) (lf 6510321749) (lf 6510321749)) (node (lf 17114816759) (lf 1044949473497514064) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 1071950177185005610) (lf 9463472261)) (node (lf 7315267627) (lf 1008889885857349648) (lf 7315267627) (lf 7315267627)) (node (lf 15772278987) (lf 8265096213702441074752) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642281) (lf 1062924286098374664) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112159649513604) (lf 3309929) (lf 1044949469739221052) (lf 112159649513604)) (node (lf 12416606357) (lf 1117015860944044048) (lf 12416606357) (lf 12416606357)) (node (lf 44535388905489) (lf 950352988990685192) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773452495) (lf 8707664920497642422284) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080563219) (lf 116559171977232) (lf 2080563219) (lf 2080563219)) (node (lf 4228358171) (lf 1144001175226744862) (lf 4228358171) (lf 4228358171)) (node (lf 1826967) (lf 950373881590972452) (lf 1826967) (lf 1826967)) (node (lf 8523800631) (lf 765702107344224292) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014166282395) (lf 1080971125167358006) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681079912863791333380) (lf 1144026463994478632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 950373883738456132) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1974497) (lf 7674611236765148987428) (lf 1974497) (lf 1974497)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 7010591507102250238000) (lf 4765048839)) (node (lf 7315365901) (lf 109955994943504) (lf 7315365901) (lf 7315365901)) (node (lf 100344827939109294114897932) (lf 7822347338732888768584) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117020816129425608) (lf 7674485122781442850828) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 927828394254614662) (lf 3178869) (lf 8707908152260916215888) (lf 927828394254614662)) (node (lf 31339772796967) (lf 1116976278524985368) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178579145) (lf 792710505801580556) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510795824) (lf 8707908114877520871436) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10330428896601853558792) (lf 878301993096364056) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592287) (lf 8265042151815214858270) (lf 4362592287) (lf 4362592287)) (node (lf 15101272277) (lf 116009885728810) (lf 15101272277) (lf 15101272277)) (node (lf 66527500640313) (lf 792727003643379754) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 303139) (lf 1116999922857476160) (lf 303139) (lf 303139)) (node (lf 6912860231) (lf 7527136373262611120182) (lf 6912860231) (lf 6912860231)) (node (lf 1892547) (lf 6493893499862860808200) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1044925280483246116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 3359055) (lf 7674728336952530599984) (lf 22541666230281)) (node (lf 16040583339) (lf 1144014369366392848) (lf 16040583339) (lf 16040583339)) (node (lf 44535523106831) (lf 8855365009061525962828) (lf 44535523106831) (lf 44535523106831)) (node (lf 15772246187) (lf 6272631652368769122316) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 7600959361861928157208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 1062965520066510862) (lf 1744981) (lf 1744981)) (node (lf 16175145169) (lf 792711603769704462) (lf 16175145169) (lf 16175145169))) (node (node (lf 119309428007049) (lf 878307491057238046) (lf 119309428007049) (lf 119309428007049)) (node (lf 1144019871287656606) (lf 9150593953745941037086) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1007699) (lf 122607358148656) (lf 1007699) (lf 1007699)) (node (lf 2089211) (lf 855785095008075832) (lf 2089211) (lf 2089211))) (node (node (lf 88859811120682653817520134) (lf 1008918479804039244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745221) (lf 9371864823832450269238) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 8707601867903835865096) (lf 6778560549) (lf 6778560549)) (node (lf 3358995) (lf 8707655927592038826022) (lf 3358995) (lf 3358995)))))) (node (node (node (node (node (lf 155655) (lf 3326229) (lf 882796790993616934) (lf 155655)) (node (lf 1035927981061849222) (lf 1008919579315667022) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 8265096208204882935862) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 7674593206973476683784) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760605864921497911300) (lf 3539279) (lf 8707908134668730171440) (lf 79791760605864921497911300)) (node (lf 16040583311) (lf 1008911876090232848) (lf 16040583311) (lf 16040583311)) (node (lf 100948774286038799349235726) (lf 9150539935839179931724) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194637) (lf 7674584201973245181964) (lf 7584194637) (lf 7584194637))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 9371846792941266337816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 116009483894820) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255348851) (lf 882783596854083598) (lf 8255348851) (lf 8255348851))) (node (node (lf 7969822190145161576584) (lf 1008913529518686238) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738222010417) (lf 918834384642424872) (lf 35738222010417) (lf 35738222010417)) (node (lf 104576584825608356753915930) (lf 1062972119417978928) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056437) (lf 114359947362364) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1089541) (lf 3326245) (lf 9002803834970951778346) (lf 1089541)) (node (lf 57727112224777) (lf 1144050653250650147) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 7600977398250670227520) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 8707655911099364409352) (lf 16577847527) (lf 16577847527))) (node (node (lf 10403045515) (lf 3490145) (lf 8707800052675719594040) (lf 10403045515)) (node (lf 62125695639569) (lf 1144026463994478608) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750412365) (lf 9150593983432754987092) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503521126143666995278) (lf 6567833600744187363340) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 117108257235077) (lf 107214597963792) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639129) (lf 9150666008041444212760) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038938879508502) (lf 130856850292846) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007283) (lf 8781415872393642328084) (lf 2007283) (lf 2007283))) (node (node (lf 10738679956) (lf 139646432772131) (lf 10738679956) (lf 10738679956)) (node (lf 1597507) (lf 927851479636181032) (lf 1597507) (lf 1597507)) (node (lf 1040479) (lf 129756532932668) (lf 1040479) (lf 1040479)) (node (lf 9408965512754617893054) (lf 6272640672762163413028) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074117765) (lf 3211577) (lf 8781532978078582079530) (lf 11074117765)) (node (lf 7315365931) (lf 819741997224149008) (lf 7315365931) (lf 7315365931)) (node (lf 59928551710789) (lf 9150593972437638709312) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807456308923179341512744) (lf 8560226073697495678984) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43432789794827) (lf 3162479) (lf 1071984262045827132) (lf 43432789794827)) (node (lf 12416491669) (lf 7084261376612771282968) (lf 12416491669) (lf 12416491669)) (node (lf 53331750363153) (lf 950373879711924232) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 882782497342455820) (lf 1974385) (lf 1974385))) (node (node (lf 10671562903) (lf 131948912074768) (lf 10671562903) (lf 10671562903)) (node (lf 4228276251) (lf 9150404802561591132190) (lf 4228276251) (lf 4228276251)) (node (lf 1777753) (lf 1071979317867429924) (lf 1777753) (lf 1777753)) (node (lf 17114783987) (lf 882795697656070180) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191210140627843072142) (lf 918839888039215168) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377215173) (lf 1144027563506122792) (lf 125908377215173) (lf 125908377215173)) (node (lf 942181) (lf 1062977069569114216) (lf 942181) (lf 942181)) (node (lf 16711950529) (lf 7010555471708161441828) (lf 16711950529) (lf 16711950529)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 855780690384879664) (lf 10134610055)) (node (lf 16040468651) (lf 131948911853584) (lf 16040468651) (lf 16040468651)) (node (lf 130305886871693) (lf 8265096218100487585864) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742763) (lf 8707529812508821061644) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361898505) (lf 3252619) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104703966975552176150) (lf 8264961083723387158552) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1080987069898670284) (lf 122604942229516) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192107185) (lf 792721504877281294) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10330573028832560971784) (lf 1008913529116033048) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228309023) (lf 7822338308443889827870) (lf 4228309023) (lf 4228309023)) (node (lf 16711950553) (lf 950373881993625642) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543862660726840) (lf 936842191719497770) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1368227) (lf 954873085252239432) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 9150449851752004452406) (lf 13490512007) (lf 13490512007)) (node (lf 1597603) (lf 792721504474628104) (lf 1597603) (lf 1597603)) (node (lf 3211529) (lf 8560172045895129923620) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3473689) (lf 8707718977986822127654) (lf 1204357)) (node (lf 57727112241189) (lf 1144027568137027662) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 8855446061760190873654) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 6494019600652427411464) (lf 16443547813) (lf 16443547813))) (node (node (lf 83572078723204) (lf 3473749) (lf 8707718984583891894322) (lf 83572078723204)) (node (lf 1071961176731369614) (lf 918844280247222288) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131405666967755) (lf 9371954907919625748556) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175177957) (lf 6789149493632830849036) (lf 16175177957) (lf 16175177957))) (node (node (lf 1243006692703223812) (lf 107215269134371) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524816023607) (lf 9371864807339775852568) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098995421161226388) (lf 122606956314666) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662515) (lf 1098956382189092878) (lf 16443662515) (lf 16443662515))) (node (node (lf 221203) (lf 1144021518340046878) (lf 221203) (lf 221203)) (node (lf 1441187619047702576) (lf 1080963973643681832) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1728715) (lf 122607895019576) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 134151156957244) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 8707691958588081111082) (lf 4630585349)) (node (lf 57728185999369) (lf 83565568262160) (lf 57728185999369) (lf 57728185999369)) (node (lf 7181279307) (lf 9150503900445091135552) (lf 7181279307) (lf 7181279307)) (node (lf 15503777959) (lf 7674674271766769500168) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3195235) (lf 1044939574134423612) (lf 13624500363)) (node (lf 16107700401) (lf 1117005965339246608) (lf 16107700401) (lf 16107700401)) (node (lf 62127843434569) (lf 9372062998708729348180) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194343) (lf 7231916387398939181068) (lf 16175194343) (lf 16175194343))) (node (node (lf 1745045) (lf 107215269134352) (lf 1745045) (lf 1745045)) (node (lf 12953526425) (lf 864777994169024542) (lf 12953526425) (lf 12953526425)) (node (lf 2023641) (lf 950356289404665892) (lf 2023641) (lf 2023641)) (node (lf 16443547861) (lf 7674674278363839266836) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 900819991971561526) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 1117002666804314152) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 134154579509308) (lf 2089183) (lf 2089183)) (node (lf 2089153) (lf 8560036937906308562980) (lf 2089153) (lf 2089153)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 8707908131370195288106) (lf 13221798021)) (node (lf 7315267621) (lf 954849988058529808) (lf 7315267621) (lf 7315267621)) (node (lf 59928820162573) (lf 9372062987713613070400) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789404873) (lf 8707908112678497615880) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671480971) (lf 3408241) (lf 1099009158747635772) (lf 10671480971)) (node (lf 101167016476820) (lf 9371657641756916432920) (lf 101167016476820) (lf 101167016476820)) (node (lf 114912858317001) (lf 1062965519663857672) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 1071933684510588940) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282159251) (lf 136352529055760) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751533025017898) (lf 7600923336363444011038) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 5973385241) (lf 1004407181648838694) (lf 5973385241) (lf 5973385241)) (node (lf 16577781943) (lf 1071946882005975076) (lf 16577781943) (lf 16577781943))) (node (node (lf 15100813471) (lf 954870336271843392) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172896167502018) (lf 1080987063388209192) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 6051162634893771505672) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 9002803831672416895012) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3293511) (lf 1062946276330930224) (lf 7305658333200028598407)) (node (lf 12819243151) (lf 900819985864507408) (lf 12819243151) (lf 12819243151)) (node (lf 130305886822541) (lf 9150593976835685220424) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846266603) (lf 792721504743063564) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398541) (lf 3449251) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015777091735) (lf 7379562404179991855128) (lf 105015777091735) (lf 105015777091735)) (node (lf 680003) (lf 1004392886386851854) (lf 680003) (lf 680003)) (node (lf 16175194289) (lf 936836692953399310) (lf 16175194289) (lf 16175194289))) (node (node (lf 101715094462601) (lf 1080971123154092056) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575607) (lf 8265069173412979130398) (lf 12953575607) (lf 12953575607)) (node (lf 16711884953) (lf 1062972119015325738) (lf 16711884953) (lf 16711884953)) (node (lf 16712114393) (lf 828759099197292592) (lf 16712114393) (lf 16712114393))) (node (node (lf 10773348921001831055364) (lf 1080973874818842696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486430125394151096454) (lf 8265042165009354391606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 1062937482117349384) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 8781695104366632828964) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 6567833617236861780010) (lf 1204359)) (node (lf 31338833174537) (lf 1144030864524427348) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502109321) (lf 9372062982216054931510) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274567) (lf 8707628889501600137224) (lf 7047274567) (lf 7047274567))) (node (node (lf 109961364447364) (lf 3359067) (lf 1044936275599523896) (lf 109961364447364)) (node (lf 4362477609) (lf 1080973869248479248) (lf 4362477609) (lf 4362477609)) (node (lf 131405532717199) (lf 9150539936938691559502) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080994218402152652) (lf 765688906493804556) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10268876947) (lf 107212584452112) (lf 10268876947) (lf 10268876947)) (node (lf 35737953443865) (lf 9371873814539030609944) (lf 35737953443865) (lf 35737953443865)) (node (lf 729111) (lf 14161281084) (lf 729111) (lf 729111)) (node (lf 66528306159701) (lf 8781695092272004923406) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269899) (lf 109964249595944) (lf 1269899) (lf 1269899)) (node (lf 106115691323553) (lf 918839882200645672) (lf 106115691323553) (lf 106115691323553)) (node (lf 1663131) (lf 116011227922492) (lf 1663131) (lf 1663131)) (node (lf 14093884496544365527102) (lf 1071961175657136190) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 936842186350624810) (lf 2483200005)) (node (lf 3288686629) (lf 918817891967762448) (lf 3288686629) (lf 3288686629)) (node (lf 13893214411) (lf 8855365002464456196160) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755017) (lf 882780298319200264) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9887797105876965343236) (lf 3211625) (lf 1044942872669356092) (lf 9887797105876965343236)) (node (lf 16308953267) (lf 1117009263874179088) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434513) (lf 9372063014101892137072) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203773485263) (lf 8781442889593360089100) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2080579607) (lf 112163272884240) (lf 2080579607) (lf 2080579607)) (node (lf 1116998273120780440) (lf 1008893184392364062) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1728663) (lf 122606552842276) (lf 1728663) (lf 1728663)) (node (lf 8523817079) (lf 1062930883168141332) (lf 8523817079) (lf 8523817079))) (node (node (lf 10551960982613777367054) (lf 954870335600754742) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734412161093) (lf 1008918473160097832) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 1062965523287736382) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2040049) (lf 6789167521225479897124) (lf 2040049) (lf 2040049)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 801737494722134064) (lf 4764803079)) (node (lf 4093943821) (lf 1144001175226662928) (lf 4093943821) (lf 4093943821)) (node (lf 100344237589254090412032012) (lf 8855355999663247949896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063176) (lf 6051171644292049518604) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113810124955783) (lf 3506545) (lf 8781713133058793504830) (lf 113810124955783)) (node (lf 134152767963284) (lf 954846689523728408) (lf 134152767963284) (lf 134152767963284)) (node (lf 132505178595529) (lf 1004392886252634124) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695729) (lf 8707745985290935238668) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1253401) (lf 139651063988240) (lf 1253401) (lf 1253401)) (node (lf 532541) (lf 9371810767442782191646) (lf 532541) (lf 532541)) (node (lf 8120901705) (lf 950357389318963242) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393785) (lf 91270203015206) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15100813465) (lf 1080969474624847936) (lf 15100813465) (lf 15100813465)) (node (lf 8412670172895966150788) (lf 1144046255204073512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 7674476113383164837896) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 8707691955289546227748) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13745036271621) (lf 3391821) (lf 7674701315354766327856) (lf 13745036271621)) (node (lf 11476983951) (lf 1008906378532012048) (lf 11476983951) (lf 11476983951)) (node (lf 1062962225558880396) (lf 9372062992111659581512) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943819) (lf 936836692819181580) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605750796) (lf 3187075) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105015642841239) (lf 8855301930079440338968) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 122605076447246) (lf 1728707) (lf 1728707)) (node (lf 16175177937) (lf 8707601871202370748430) (lf 16175177937) (lf 16175177937))) (node (node (lf 101715631349897) (lf 819744752982736926) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114325175) (lf 8855392005370522796062) (lf 17114325175) (lf 17114325175)) (node (lf 1007709) (lf 950360688256548912) (lf 1007709) (lf 1007709)) (node (lf 1040507) (lf 1062946279820984368) (lf 1040507) (lf 1040507))) (node (node (lf 10846928731713944436742) (lf 927853686511222860) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 57729796874311) (lf 7822338321638029361206) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693605) (lf 7231862342004387381256) (lf 7315693605) (lf 7315693605)) (node (lf 3408145) (lf 6789194543922755797030) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335435) (lf 3522847) (lf 7231916403891613597738) (lf 1335435)) (node (lf 26940786647049) (lf 1117015865977405536) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769540) (lf 8265042170506912530496) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 7010555456314998652936) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 3375457) (lf 7231979461982978293816) (lf 9597722763)) (node (lf 7583834161) (lf 954875276826345488) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092566125265038) (lf 9371954909019137376334) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 8560054939110678544396) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10268876933) (lf 10939072528) (lf 10268876933) (lf 10268876933)) (node (lf 11511056563710617518104) (lf 9371900836136794882072) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 778263) (lf 122609506451536) (lf 778263) (lf 778263)) (node (lf 1675403390463279188) (lf 1062937482922655764) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10805797005) (lf 123156241842216) (lf 10805797005) (lf 10805797005)) (node (lf 12953526449) (lf 1080969471201902632) (lf 12953526449) (lf 12953526449)) (node (lf 6510321741) (lf 122609505796156) (lf 6510321741) (lf 6510321741)) (node (lf 17114816751) (lf 1062963872007028816) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 10000343173) (lf 3408183) (lf 1098971775351881770) (lf 10000343173)) (node (lf 4093992997) (lf 1080947480969019408) (lf 4093992997) (lf 4093992997)) (node (lf 13893197963) (lf 8855392024062220468288) (lf 13893197963) (lf 13893197963)) (node (lf 62129453998121) (lf 1071931485487333384) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171471) (lf 3342697) (lf 1062963868517138492) (lf 1171471)) (node (lf 16443187379) (lf 1144037459110920208) (lf 16443187379) (lf 16443187379)) (node (lf 62128917192781) (lf 116007604027400) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 828739301277106188) (lf 17114718439) (lf 17114718439))) (node (node (lf 2080563207) (lf 116561319460880) (lf 2080563207) (lf 2080563207)) (node (lf 4094058539) (lf 7084369466302363254814) (lf 4094058539) (lf 4094058539)) (node (lf 2023623) (lf 1004417077119418404) (lf 2023623) (lf 2023623)) (node (lf 16712130803) (lf 792723705108496420) (lf 16712130803) (lf 16712130803))) (node (node (lf 105014031999119) (lf 1116999922186387510) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115941660810297348) (lf 954876376337989672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101272225) (lf 1062965523690389572) (lf 15101272225) (lf 15101272225)) (node (lf 1974465) (lf 8560054952304818077732) (lf 1974465) (lf 1974465)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 7231952435987167510576) (lf 9597689991)) (node (lf 11068532865973654683660) (lf 112155286634512) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 130306155323595) (lf 8265069196502723313736) (lf 130306155323595) (lf 130306155323595)) (node (lf 1117024664621465800) (lf 8707502790911056789516) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9346855575561) (lf 3195253) (lf 8781713142954398154832) (lf 9346855575561)) (node (lf 34638441930791) (lf 1143997876691861528) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353737) (lf 950356287794053132) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488242360368) (lf 8781713105571002810380) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10330573011789929414664) (lf 878307490654584856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8523358271) (lf 8855337962174994251806) (lf 8523358271) (lf 8523358271)) (node (lf 14564368585) (lf 122606955495466) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543863466164312) (lf 801734202898137130) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 319523) (lf 1144019869408149568) (lf 319523) (lf 319523)) (node (lf 5302181895) (lf 7600923349557583544374) (lf 5302181895) (lf 5302181895)) (node (lf 1990891) (lf 639585917903945736) (lf 1990891) (lf 1990891)) (node (lf 3449251) (lf 1062939679261163556) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133852274697) (lf 3408207) (lf 8560172052492199690288) (lf 40133852274697)) (node (lf 16040419471) (lf 900825483422728208) (lf 16040419471) (lf 16040419471)) (node (lf 61028331806735) (lf 9150512914241415659596) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 6493992581253686394892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 7822320290746845429784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 1062972117136277518) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175145137) (lf 7010555459613533536270) (lf 16175145137) (lf 16175145137))) (node (node (lf 6789122479188201341064) (lf 900809546275553310) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581121) (lf 9150666011339979096094) (lf 1581121) (lf 1581121)) (node (lf 679963) (lf 1004407182319927344) (lf 679963) (lf 679963)) (node (lf 2056435) (lf 1044936279357980728) (lf 2056435) (lf 2056435))) (node (node (lf 10847144912192639614982) (lf 1080976073842098252) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166948361) (lf 7822347328837284118582) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 8781388844198808289288) (lf 15906709733) (lf 15906709733)) (node (lf 3178773) (lf 828753594928267302) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 936839987327369254) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 1080977173353726030) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 8855392018564662329398) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 8560036922513145774088) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605869319544422404) (lf 3244369) (lf 9003074054247129382960) (lf 79791760605869319544422404)) (node (lf 855780697633505422) (lf 1080969471201902608) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644900102929465358) (lf 9371900864724097204300) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429734148749317144652) (lf 8560027917512914272268) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 7600977376260437671960) (lf 1515577) (lf 1515577)) (node (lf 1098997070630109380) (lf 122606553661476) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7852679219) (lf 936826793187835918) (lf 7852679219) (lf 7852679219))) (node (node (lf 7969822190145161560200) (lf 1080953531370700830) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11806208975238779568176) (lf 927841584031383592) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827019) (lf 116010422599730) (lf 1827019) (lf 1827019)) (node (lf 2056429) (lf 127554087092284) (lf 2056429) (lf 2056429)))) (node (node (node (lf 872488965) (lf 3162407) (lf 8707664936990316838954) (lf 872488965)) (node (lf 31339370061833) (lf 1144050653250650179) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262142083443753096) (lf 7822338327135587500096) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 7674647250169005228040) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3514795) (lf 8707908139066776682552) (lf 11476787339)) (node (lf 62126769446929) (lf 954876376337989648) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434573) (lf 9371954912317672259668) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503584176538450182222) (lf 6789194529629104635916) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14295441557) (lf 105557411520528) (lf 14295441557) (lf 14295441557)) (node (lf 16711622839) (lf 9372026936926361485336) (lf 16711622839) (lf 16711622839)) (node (lf 1777875) (lf 1004393987374891044) (lf 1777875) (lf 1777875)) (node (lf 16712114405) (lf 792714902304587796) (lf 16712114405) (lf 16712114405))) (node (node (lf 10738679948) (lf 139651063988264) (lf 10738679948) (lf 10738679948)) (node (lf 565315) (lf 954873077803057192) (lf 565315) (lf 565315)) (node (lf 778271) (lf 129749620613180) (lf 778271) (lf 778271)) (node (lf 2089209) (lf 6494001601647080685604) (lf 2089209) (lf 2089209)))) (node (node (node (lf 13221601413) (lf 3277113) (lf 8560226092389193351210) (lf 13221601413)) (node (lf 7315218445) (lf 864777994168942608) (lf 7315218445) (lf 7315218445)) (node (lf 51132727140421) (lf 9371954901322555981888) (lf 51132727140421) (lf 51132727140421)) (node (lf 108807751456828358694338600) (lf 8707800026287440527368) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 43432789794823) (lf 3285391) (lf 1099005860212703292) (lf 43432789794823)) (node (lf 16443187365) (lf 7379409281792660979736) (lf 16443187365) (lf 16443187365)) (node (lf 62127843385361) (lf 936823495659749384) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946281) (lf 936825693676208140) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893319) (lf 131954482479120) (lf 10268893319) (lf 10268893319)) (node (lf 8254906419) (lf 9371765731446508404766) (lf 8254906419) (lf 8254906419)) (node (lf 6510288981) (lf 950352991003951142) (lf 6510288981) (lf 6510288981)) (node (lf 16577880247) (lf 936838893184614436) (lf 16577880247) (lf 16577880247))) (node (node (lf 8191210140077751713934) (lf 918841539252813888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 1008922871206674472) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 1099008065611399276) (lf 942183) (lf 942183)) (node (lf 1144050660901912768) (lf 7674638258362913259556) (lf 1144050660901912768) (lf 1144050660901912768)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 882802288551755824) (lf 11208351879)) (node (lf 12819243175) (lf 136347495235600) (lf 12819243175) (lf 12819243175)) (node (lf 130306155323589) (lf 8855392028460266979400) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960491) (lf 738678309214519308) (lf 7449960491) (lf 7449960491))) (node (node (lf 44533509398543) (lf 3375481) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730989123407757334) (lf 8855256894083166552088) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080987069898670280) (lf 1004407179904008204) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175194345) (lf 828750301896310798) (lf 16175194345) (lf 16175194345))) (node (node (lf 88520954929301) (lf 1080947480969109528) (lf 88520954929301) (lf 88520954929301)) (node (lf 8523341879) (lf 8265060166213724373022) (lf 8523341879) (lf 8523341879)) (node (lf 15101272217) (lf 1004417077522071594) (lf 15101272217) (lf 15101272217)) (node (lf 13872496542763149099064) (lf 1044928582776586282) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1400995) (lf 1008916274136809507) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 9371810780636921724982) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 801728703729385480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227913) (lf 8560226089090658467876) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 8707800042780114944038) (lf 1335429)) (node (lf 31339370061863) (lf 1008922877850550356) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595147913) (lf 9371954895824997842998) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 6789167505832317108232) (lf 15369543845) (lf 15369543845))) (node (node (lf 900803497552822404) (lf 3359063) (lf 855785088431390776) (lf 900803497552822404)) (node (lf 1071961176731336846) (lf 927851479636181008) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858300559) (lf 9372026965513663807564) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057823949) (lf 747674507984289804) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10182981044251920580612) (lf 139651063988259) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772715033) (lf 7822347312344609701912) (lf 31339772715033) (lf 31339772715033)) (node (lf 729171) (lf 116010289201200) (lf 729171) (lf 729171)) (node (lf 16846315699) (lf 8707718964792682594318) (lf 16846315699) (lf 16846315699))) (node (node (lf 221195) (lf 100066497314856) (lf 221195) (lf 221195)) (node (lf 1441187619047669808) (lf 1116992771199516712) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056403) (lf 1004407182856798264) (lf 2056403) (lf 2056403)) (node (lf 69826975227967) (lf 882809991307231294) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 8781478934883053535274) (lf 1409392645)) (node (lf 1400875) (lf 819738698689216528) (lf 1400875) (lf 1400875)) (node (lf 5167996939) (lf 9371864829330008408128) (lf 5167996939) (lf 5167996939)) (node (lf 9076870068535266164902) (lf 8560117987306438590472) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 3309923) (lf 1062953972912341052) (lf 1155085)) (node (lf 1466419) (lf 1144027563506122768) (lf 1466419) (lf 1466419)) (node (lf 44535523123217) (lf 9150666047623862812768) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735759) (lf 7674638245168773726220) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295408773) (lf 109955995164688) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 900806791724859422) (lf 16711688377) (lf 16711688377)) (node (lf 1777815) (lf 1004399484933111844) (lf 1777815) (lf 1777815)) (node (lf 2007269) (lf 855765297222090772) (lf 2007269) (lf 2007269))) (node (node (lf 10551960965571011592206) (lf 900827140072210486) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 1144024264971190312) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 950373883335802942) (lf 1826975) (lf 1826975)) (node (lf 17114800369) (lf 8707610890496253411364) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 1105927) (lf 3350935) (lf 8781713122063677227050) (lf 1105927)) (node (lf 4094042125) (lf 1008893184392282128) (lf 4094042125) (lf 4094042125)) (node (lf 59929625468997) (lf 7600977402648716738632) (lf 59929625468997) (lf 59929625468997)) (node (lf 136904835915977) (lf 8781695088973470040072) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113810124955787) (lf 3441009) (lf 8560172060188781084734) (lf 113810124955787)) (node (lf 134152768077988) (lf 819738698689347608) (lf 134152768077988) (lf 134152768077988)) (node (lf 123709085573325) (lf 1004380791624548364) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 1098955282677465100) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546503) (lf 139646432731152) (lf 10671546503) (lf 10671546503)) (node (lf 11585104751533025017882) (lf 7822284265248361283614) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 6510288969) (lf 1044957720237375526) (lf 6510288969) (lf 6510288969)) (node (lf 9372063017957968363702) (lf 1098968479770247204) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 106113677910169) (lf 1008911880586788928) (lf 106113677910169) (lf 106113677910169)) (node (lf 7822338331541218279556) (lf 1117015860944044072) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 6272523563778688778248) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 828752495416639524) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3342663) (lf 1071953475719888944) (lf 1122313)) (node (lf 16040583345) (lf 918834384642424848) (lf 16040583345) (lf 16040583345)) (node (lf 1062963875027697860) (lf 9371954905720602493000) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906726091) (lf 828750301762093068) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398537) (lf 3473785) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107859607) (lf 7600923333064909127704) (lf 101717107859607) (lf 101717107859607)) (node (lf 942163) (lf 950352989393338382) (lf 942163) (lf 942163)) (node (lf 16175177961) (lf 1044923084010487822) (lf 16175177961) (lf 16175177961))) (node (node (lf 88520954912905) (lf 1116999920173121560) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691372703) (lf 8855364983772758523934) (lf 106115691372703) (lf 106115691372703)) (node (lf 9150593986187708924056) (lf 1071972721200316458) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712016057) (lf 96767761154096) (lf 16712016057) (lf 16712016057))) (node (node (lf 15369281669) (lf 1117002669690388552) (lf 15369281669) (lf 15369281669)) (node (lf 1646665) (lf 8855337975369133785142) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 6272631650169745866760) (lf 7047258181) (lf 7047258181)) (node (lf 3162383) (lf 6494019617145101828134) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 6789194546121779052586) (lf 1335431)) (node (lf 57728185999399) (lf 1144030866671910996) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595131529) (lf 7527172407557188288576) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 8781415865796572561416) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 3391835) (lf 1062950674377441336) (lf 1138699)) (node (lf 3288670225) (lf 1117002666804314128) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297862) (lf 9371900865823608832078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 7010528436916257636364) (lf 1957999) (lf 1957999))) (node (node (lf 10268876947) (lf 89620801110032) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023593) (lf 8265096191712208519192) (lf 66524816023593) (lf 66524816023593)) (node (lf 680007) (lf 14966587452) (lf 680007) (lf 680007)) (node (lf 66528306045013) (lf 765699907515662356) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671579283) (lf 112163272884264) (lf 10671579283) (lf 10671579283)) (node (lf 12953575601) (lf 927847081589604392) (lf 12953575601) (lf 12953575601)) (node (lf 2056347) (lf 122608297689148) (lf 2056347) (lf 2056347)) (node (lf 14093884494345342271550) (lf 936856485370658884) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 1044928579018129450) (lf 4630683653)) (node (lf 4094042155) (lf 927825091356721168) (lf 4094042155) (lf 4094042155)) (node (lf 15772262603) (lf 9150512907644345892928) (lf 15772262603) (lf 15772262603)) (node (lf 66527500738601) (lf 936823494652952584) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13758472331) (lf 3228009) (lf 1062957271447273532) (lf 13758472331)) (node (lf 1089971177395601554) (lf 1144030862041055248) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750395977) (lf 1004392885984198664) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718443) (lf 9002803818478277361676) (lf 17114718443) (lf 17114718443))) (node (node (lf 1677910023) (lf 113254932701200) (lf 1677910023) (lf 1677910023)) (node (lf 4228358195) (lf 1080950779504033822) (lf 4228358195) (lf 4228358195)) (node (lf 1827015) (lf 950363985986175012) (lf 1827015) (lf 1827015)) (node (lf 8121147447) (lf 1071938082557100052) (lf 8121147447) (lf 8121147447))) (node (node (lf 86441664369572064459407374) (lf 1008913531129298998) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 55531042086981) (lf 1080976068271767592) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348696) (lf 1062972120357503038) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2040033) (lf 765702100633337892) (lf 2040033) (lf 2040033)))) (node (node (node (lf 2617368583) (lf 3506497) (lf 8707664940288851722288) (lf 2617368583)) (node (lf 7315365925) (lf 100059182333968) (lf 7315365925) (lf 7315365925)) (node (lf 100344827885064449117683724) (lf 9150503904843137646664) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1117024664621465828) (lf 6493893502061884063756) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13892706439) (lf 3539313) (lf 8560226106682844512324) (lf 13892706439)) (node (lf 1499191) (lf 1008889885857480728) (lf 1499191) (lf 1499191)) (node (lf 132506252353743) (lf 950352989259120652) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 8560226075896518934540) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 31337759301653) (lf 878288798956634136) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564735) (lf 7600959365160463040542) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 950360687853895722) (lf 5973286937) (lf 5973286937)) (node (lf 66528440295481) (lf 1044926383753330726) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15101075617) (lf 1080969471201927232) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 1144050653250650152) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 8707493781512778776584) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 855774093315112996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133315338245) (lf 3457357) (lf 8560145030894435418160) (lf 40133315338245)) (node (lf 16040419495) (lf 1080963973643681808) (lf 16040419495) (lf 16040419495)) (node (lf 1062963875027648652) (lf 7822347340931912024140) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16040943787) (lf 1062937482385784844) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605750792) (lf 3219847) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 135802505322675) (lf 9150449835259330035736) (lf 135802505322675) (lf 135802505322675)) (node (lf 1990867) (lf 1004407180038225934) (lf 1990867) (lf 1990867)) (node (lf 16175177905) (lf 6494019603950962294798) (lf 16175177905) (lf 16175177905))) (node (node (lf 119307817394313) (lf 878301993499017246) (lf 119307817394313) (lf 119307817394313)) (node (lf 140200551833759) (lf 9150539910550412492830) (lf 140200551833759) (lf 140200551833759)) (node (lf 761883) (lf 1004403883784994864) (lf 761883) (lf 761883)) (node (lf 1007731) (lf 97867272781874) (lf 1007731) (lf 1007731))) (node (node (lf 10847144912192706764834) (lf 954875282128011340) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729796874309) (lf 8855355989767643299894) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 7674584199774221926408) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 792724797909237798) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597579) (lf 3178789) (lf 7674638261661448142890) (lf 1597579)) (node (lf 57727649128485) (lf 1144037463741677664) (lf 57727649128485) (lf 57727649128485)) (node (lf 7969930299079227113608) (lf 8855337980866691924032) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 7231916385199915925512) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403029131) (lf 3408225) (lf 7674701319752812838968) (lf 10403029131)) (node (lf 7583703057) (lf 1008918473160097808) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092016033906830) (lf 9150666037728258162766) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438324303) (lf 8707628891700623392780) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1253525) (lf 4496621584) (lf 1253525) (lf 1253525)) (node (lf 11511308769138242404392) (lf 8855446045267516456984) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 974919) (lf 129756533358700) (lf 974919) (lf 974919)) (node (lf 1675405039932047444) (lf 6494019607249497178132) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 10403094669) (lf 123158389325864) (lf 10403094669) (lf 10403094669)) (node (lf 12953526433) (lf 1116998268757737512) (lf 12953526433) (lf 12953526433)) (node (lf 6241820749) (lf 127557509644348) (lf 6241820749) (lf 6241820749)) (node (lf 17114783983) (lf 1062977066146562152) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 8707718980185845383210) (lf 11074084997)) (node (lf 2885984269) (lf 1116976278524854288) (lf 2885984269) (lf 2885984269)) (node (lf 8634004080183119200394) (lf 9150539929242110165056) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 7674701293364533772296) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 17043571204107) (lf 3391851) (lf 1071971067906097212) (lf 17043571204107)) (node (lf 12013838485) (lf 1117024657037197328) (lf 12013838485) (lf 12013838485)) (node (lf 53331750395921) (lf 122604673794056) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911055) (lf 7010591487311040937996) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691241495) (lf 123151745310736) (lf 3691241495) (lf 3691241495)) (node (lf 4094058523) (lf 7379517371482252951582) (lf 4094058523) (lf 4094058523)) (node (lf 1630359) (lf 1044957720103157796) (lf 1630359) (lf 1630359)) (node (lf 17114800375) (lf 828752502127525924) (lf 17114800375) (lf 17114800375))) (node (node (lf 8191075032088930599054) (lf 1144021519950659638) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115943859833552900) (lf 1008919572671741992) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101206689) (lf 1044957723055947856) (lf 15101206689) (lf 15101206689)) (node (lf 1843393) (lf 8707628904894762926116) (lf 1843393) (lf 1843393)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 7674674293757002055728) (lf 10134560903)) (node (lf 11879669927) (lf 113254932480016) (lf 11879669927) (lf 11879669927)) (node (lf 114912724082829) (lf 8855365006862502707272) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621449416) (lf 6272559594774731063308) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 26939175854093) (lf 3277173) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772698647) (lf 7084369463003828371480) (lf 31339772698647) (lf 31339772698647)) (node (lf 8855446076609906966728) (lf 792710506606886924) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312604388730732592) (lf 9003074034455920082956) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10330573028832560988180) (lf 900827138058944536) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356211743) (lf 9150485867354883948574) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711885013) (lf 950363986388828202) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164280) (lf 828755800662409258) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 352291) (lf 1144021520621748288) (lf 352291) (lf 352291)) (node (lf 98531217785703672605851654) (lf 7822284278442500816950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 7674512142180183867400) (lf 1925315) (lf 1925315)) (node (lf 3514795) (lf 1098968476816998436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926016521) (lf 3440975) (lf 8707746005082144538672) (lf 40134926016521)) (node (lf 12819161231) (lf 918839882200645648) (lf 12819161231) (lf 12819161231)) (node (lf 61028197556295) (lf 9371873843126332932172) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 6789140486433576091660) (lf 1941613) (lf 1941613))) (node (node (lf 82814444134824463330082835) (lf 3408255) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653869361651925142) (lf 8265042148516679974936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 950352989795991572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16174948529) (lf 7674638246268285353998) (lf 16174948529) (lf 16174948529))) (node (node (lf 7969714099905612644488) (lf 900827138461597726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356260921) (lf 9372026940224896368670) (lf 35738356260921) (lf 35738356260921)) (node (lf 1007691) (lf 950373882396278832) (lf 1007691) (lf 1007691)) (node (lf 2056427) (lf 1062950677867495480) (lf 2056427) (lf 2056427))) (node (node (lf 12282290311) (lf 1117004870861127756) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 8855364996966898057270) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 6494001586253917896712) (lf 16443580645) (lf 16443580645)) (node (lf 3195157) (lf 8560118003799113007142) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p35301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23f444e51538b4a454a1b7c5af06de05440e0517b8b6e227447e9153902623ec8a9514d8ada45321f8c1a907e20b328bcd0ef071645de4529175914e215a8b9c89d22e323f447d516f8b4a1cec1b08792a2db041c0d2516b913a43ba8b4c11f0349459e09081a4a2cb169439d836b0f25458e2a985b6a2c31e4c8afc8fb11fa21441c5515d823a0454011515b87c210928acc5a706b6062c0d8515789d6151c281888b21dd455647c88fea2a706c42918792a2a305140c0514d82920602393c7210e4e179a8a5c8a7103545263b09147914a229c47851458716450e409913991fa2142899c1490e960bfa898c5a92265392e2ae85089c930f042844e47863215640b14e43810a209e41388f50fc518b6316862b0a85238e0f2862d11c5389e478880f914e203a6fbc5fd0cad33162fe86949043079c41041ed998a38fc7028e27066e38da0edc1db03d9331671b8cc51c86384a662c1bb1bee09846628e209087010c0114821814208ca2e1c0ab0b3107de0ed8843108e23d44638827104207dc0fa85c3000207b2722c0650a85390e0dd823d1bed219644d8864903f1a9c40f4e2d88ca1662231c4630b3138160f481bb1bee38dc12a823d04ae37547098e471bbf02848a34cc987ca008a663c3a709fa0ef2662c2491c6d330e2ae854291c701ac10247db8fb6238a45bc8e5116d1fb647b87ec8f931f2400347cd8f9a001a46fc3b10b3123763678642916319e42cc483791ba23dc45a42df85be0aa21eac3ad08da0f521dfc3a70bee13f41df446188c216620ddc1bb1c42078c41b81f1008a37541278e36906f06ec71086091c8e094471b481191ea20da3f0c1630fbb1f8440847d78b2611ca3e9c71d02221f2e3eb88e08e3701a42a1470f875a0f52382c8630e07231c46f46a791ea209a213c5cb0fb622c2170c66d0cde166216fc82711ea20ca101c5e70046080c2f380230e9a054c18141bb8376450c0dd82df067238da16fc25f1c2506ee71b82df1c7e06ec725833705c10b7e71b81bb1c9618340f182de87e301140f842e18582389a0ddce05227238b40f1914505ba38fc71b81bb1c8a180c16fc1f1008a37541309148837744e471682170c2e1d642f684271bbe1c0c32383ef229a1c7c46d87cb104e44e471687590bda109c6ef82170c2e1c0c32383ef229a1c7c46f87d310c6190c17082df05ba1c6c713871303760fec1f88e4287f70eb4026860f07a10fc62138ddf07de453489c8e2d042e17b46638cc3074e00dc1fd83f1077e149444887dd10fe240435386851c8d1a9e46288ab0d8a185c2f681dd198e182434a86610cd619c42e58e491c261c1489887930d4e10ac24241bb884e377c22081bb1c860e9c01b83be837744e471682dd1c7e109c0f18cc519920eb4026860f07a6142c2af855b0ac24544723846122961c3c2cc8deb072e06ec0ec51518d8a1b1c7248397229f1e8c3e3514d89f613f472187cf875a013430783d28e0744e471687590bda0b7471f871b1c4e109c6ef81e3116a1f3c46e871f0e3213ec27e87031c860eb4026860f07aa38dc8a58e47048a0984709514b9c6e0b5c2368dd504860adc709801b228d451670284271bbe44e471691371c8617dc27e91451c8a1d648a5871e900707740fb47d78fae200a8a5c2170c2e077446d87cb104e07da8a2c1e30c0607c40228e37229645146ea514b8c06078c0f880451baa38dc00591472293090c70951478ce208ca8a2c25b1c8d1c6e0ee84271bbe44e471680fd0e0e0b6c15888370f96217446d91371c860e9c2fb803709fa1c6c1de87510eb20fbc72286fd0cb9109e0f18049084e391c30481f0907323dc41c514384ce38fa002c1e1042e0b6c0024427884e37540d08dea884f096c71b4005884e001415851418a5e0c0a89fc43908e544f688881a8a2771574285486191ca218289cc2b91c4e38dc19e83371c26098471f513783c6013430781f0a26b19ec0568232a267156c2e0513183be015c0fc512f8fe644b647e8812a253149440b88ed1121449e8969129224e12e42518aaaa25b44b48938a95094e2a3a896d12d18aa12a462f512d898212d4627512b862e0c3418c8ace95bf0c4418d8adea253131c25d84af18f5449e54d8aa1095a2a32892c0530c2e07e2891c5290a4e06540568598a2431cd43b2911f871e447647588ed10a5446e88d8b2f16be18ec5ae487391a621ca88dd11b167218e459b511b8c7a18fc5be465f8df6197632f85cd0cb944660c881bea22f16ac88251158ce61b0a3d0d0f7038e06660cc8022884f185c0fd4421884e14ac21046758f421f1a339c6750ce61662889c56b030544460c981950045443e2b581849117227c325c8f91115192632585c30c9144362158454a21710f424f48838b5a150c3cd85988fbf1f7c441451d8a4614743c951098b560f8421a84cd0931441e2d484d3220b0f8424e510387c216a42698498a20310d42374dff9bfe386410b8e22a1ff058c87ec81311fa202287dc5a703161dd40d990f98f26061e40d88a7120905f60c3852f02f9199e30986670d4943de0a58197038d43d634586930bcd43ce2ac83130ec143c61af90e8a1df16842a3859b0b6d43b60c881c0a1d716742dc84bd097e2afa874c13f0361439e2ce84bf08a943962d084c90aa616ea871c59d0b4212fc870c5530b65437e04f80a30b31) (ReplayFast.packedGroup 6 0x229c2c24869914e21a23f3c8e50fcd21be47b886e8f9b23dc3e6485f91ee217a3ffc8f70ffd226e47b88c28cd3234c334487791a621da3fbc8d30fed14964768524912723b4475487591f2224a435c8f910d521b647c88748e1723f4385484f91fa21b207fc8fd01fd212647e88488fb3213c3ec4899909e232244bc84f1179219e4278866900f226c40347f191361fc23f4c89b0fd105064638140908f231c4234801918e20022e5c8f50b950f7e47a83de8f9323d43e4489591ea23123f7c8f50fdd1c2e46c870a8cd323043344893917e19a22e5c8ab0b95224645785ca90df22b42e5458591321612436c8950b0921ae44b85848a4b22442924869912614921efc86907bd201e43683de8ff721ac1ef47d990de0f7a0a0c807028103fe3fd80fe800f1f6400347d18fa2001a926c735238b1dd40c591c483f707740fd45b38b4216ca925c13f0363169c0d845b58b4216d28c8c55d232149260c881c9028a07023cbc5a50f2d43ce39b90f2a1e3169c878510589aa44128e7c1d5239d4536195914c9c9713cc72543bf806e0efa88cc5af2231442e2d5910a879b0eb41e643d3875a0f4a388c4f70e21041627c810483e3078c0f8420583ca08122e0c5a90b811436279850c8a1313cc284443f876210fa1e7c3ad079d0f461d683d0893316ac24c43ed875e0fb2119c1e70465126e2d5849a892f16ac24b449d8b56127224fc5ab093d1e962d687a4856f07a415b41c58b5e0712876c5af21d906fe2d781be838316bc0e041c38b5e070a8b1c56322c50dbe0e5836e9bbf079c6ef513583ce44d287bc5af21ed482625d9208a48f02bc07c524582a20dcc0e3c5af038d142e2af84f3025a142a921c3e30a8549060d78581090943862a985a102c6466c870523f8aa643bc3f0c7e1115148f68dd8760a477080431752398076023291bc5d90cad1cb609c82e6878b13cc39683c4a3a313cc09691d0a43b08647d551638b5213642e048a5854a1b7243cc8a710f1202e2d09163114a228445388ed11e2202c2ac831b010218fc90e45b78b4216da91ac3110e6e1d82919c1631c4e1d92918c4cf08dd48be19291d2a45b169c09a81b0a45712ac900511da23a0e22914d139071d204e28a8812a44f44e41c4522590a20e32911c77f0efa179a910c5970f1521c64768870a4371a3490d521f901623b4429838aa43b48140b1521b8d12179a882c6b3220947362d28775239948663b288e711f723f42d288fb0f25485e8a38764a42b238c2a151558eea16941b3873b0f25212e8aa884aa2f745ec909c5150a2643e2908c74b0b5a1a5c1ba87a4a41f15443ba836922f54836188920b8e6e1d92904c63f00fe0ed420451f98ac247e2903c0af08b144162d780d9220914062758500a3eb47d41c851cb8b4e472a409c5a7071e214442988fd11da204c47581b1240b148c3b25203862e0e3a900c3d9080d47fe36f88eb11da233a8f8c55f23e147f618482a3071d47ee0f182cea3c70ed42014dfd859e37f416851d586c61cd418b85a7026a15648f191d48fab001c44d87d4a33f169c8cf51f98e6246228f4c13502bd43a603d81629c17169c1b590e89bfb01240f848ef8a7e05fa42dc7650d3a47a447747f990b61fe243dce4f1bfa0834705416591fa21ea0adc1650a2a056a8fbc4db08ed47d60af91f3a332214a8f8c4f30a15464627991909c9313cc72451ef8c7e155403f83d9095e101a8f6c8a923d721641c851e98dba234646988d08a0f18ec3b243c5878a141a8f3c72f0f1544ee27987312275142e394850aa3cb21441c7518989e646226ffcff9045a37fa8f1c8fd10a2239c404838f0eca08ac0b151e189aa445a8a2c5a7228944ce1929132a3bf0d6c09a838b228645628e2c36921f3169487c42fd8ab20bf28cad1c50ec145862d29160825f04bc8ca51dd886a16628edc2d505d20b4a8ecc4290b31475e05c81a8a3ab204c47d81b10b061e4a1f8c3f105a2183416642fd82be389c3b042fb85f6150417e51a3a3461d7287cd0f90361474e09081490ac206028e8c7310a15473e2b391a182920c948d051cd8e6a0d748b051cb836247268a1838ea38f44e41c651c58c9623a28e1c4f32275470647c884aa37f00ec05d483b91fa20ea8bfc1910b5e05142b390ed22320e4c0d3917f034946f616481a4a37745c4473488f91fa223c29251b98e8a1d242f351b7a2ee0e3a8b2c58322c946d627981210ac2142a42cc85b10b145b6404916d02bd46ce481888191a622028d8c07d02c546be196817ca35b168439b877506ce1e4c8b985b6a35715548d4c6390ec946962d481cd23490dbe0c8836e8b67153c26185b2a34f437c01151a582a20dcc87651a38a3e101a8d0c11f03014616428885711fa229c40988a5230a06c28cfd163026a22a40d8881d90b6207241fc8ed107d46760af919b91424666476880aa32f1d0439e85e6a2a723f48a951958236008a8a2d145036145f6428885711fa229c40988a5036215dc2db515f86c2457c8b75139a27223ea8bad17d10251e063c187810bcd206e40d91750719464e279850aa3230f04283518f9ef60e147b8518d89e6141a8c5c8a711494626090850a998b19ac3708cc4812b04d48ac40938126002404a51878d2e1b728c2c5150b6d460e35b86bd0bcd46062b68180a2ff061404e805d22b945ee2d2917aa2fb)) (q (ReplayFast.packedGroup 6 0xed42cd910d10da49aa9d4c77526b94e9e2c9846ea74b14bc29f8422a6774cec92552c583964e8a928c59b0a8e4b120cbc19724a1052e0a590eca74706440d253a18c8a02149cfc7e911754e7624884e4a58b12fc962539b894a4e662158486a4cf053c933539791261d929cac0d903854e4e037841ea32b0ed48ca84fea723177434a534da69a06da3c1c23304fa1e0c3d2538ba7164e4c9c8901904aa3a429c9c2350496092474a5391847a08fc754538ba7163f0c73e82431f654e2e9c58e7b049e3eda9c7c235049a092481c538d847a0904836538b847208dc7405389a0e23adc1219024a6ab4d540af53838aa24e0a9c3c04b0e1d4e162ba85b6a707152c2ac8b16a703167c281461f8c42187c2a1537ba6f612629bfd37d163615442ac855515fd4df62a3854d0a922bfa58dcb1b0aa632929bdc285092d4de64368458a6ef1a4405d53758e764d769ae85b4a33b1cd439b8a7aa1c7467487153738272057a9b8c3b50a014dbe39a873718154db63b0936ba28e16d29b4c7350e6e2baa9b3c7350e6e303a9b2c559112646643b2852302bd4d8e2bb857521f14d8609c82fca47b43cc772d1bb22a9394e39b923d22a937667298dd901d23b921e3c4c90b7104ae1e3812b1c954d7e3489100a6bb23ec44e535b863601ec0ad53598d2211ba9abc0d922114d568cc88a121dd194e2b4865308394d4e005808ea6a310d406c849ea69f180c0f8534da54e1222874c31b21d14d2e8779349a2ca22729a3c06124714d160378420a687225c003534180fe03da99fc3b308e14cf62cd85b48d5f1abc24b533ba2ea43ba99cc541038d4cde877933586ca062c44e912d2495382e4808e0aa667062c1b4877522f54cc639a87608fb31f64003532f80164cb2407c07b26560c6c478880f02c54cb605b913ca6570c6c31d8766a65302bc0d452d581864b542435327818606ba961c18b25851aee43388248d6b1aec35a85e6a64b181c1e85259827e4962991c87912094c4e44988710a4a1d942038131060e4c4a990c73b0a4a240298fc3b308e94b7e96f81aea63b462c2db531b828e024298cc8930ec14c5e95f81a8a62b14f4212531380de0612988c3e1092d4c3e2bf8458a61b224c438917ea617462c2dc53098856213a983c047079d4c162a08180a607165423953018c160f4a97fc0c303654bf61ec90eaa5f7166c2a384b7076a49b297cc1c725ef03340698022a5eb48840d252f38c7e4832978c0bd25df134421a9272a5db44440d2510189a244028d1c07f0c7e468a975c48901c61b72974c52b0a7e060a973c0bd01c6461c24f528181724a02972c60f0e1d44fe34884db016e44fa971c88111454b860a28184a5bf148424252dd894a43aa96dc7130f154b3e08f92cea5b30d940c5924aa5af1a7424484870a424b562c081aea5a70f8427252d18cd61a52967c33102f907061bb81c0a59b1a4426d846f2597164c3c552c987661152963c0c311594b168ce85b4a5870da491652c19c5a069a95fc04707a14af624191b30f214aee04e80baa57302f4943c4d5250d4ade26e92b58ac61702959c19102a20dcc0e048d387b2030c4698871080d4ac64388404a52304b40d444098aae1c4c28683b308124a4420252af8b2611d2956c74b06ee1e92955c0bd038d49660c59258a553017404752a791022062952d2230b314a8e23580baa54319fc057845aa53f02f4079529d8e8e0ad4388529b8afe1e4294cc5830f254a5e86f80baa2cb44b48b88e0ba2ca382a94ac55b23a14a4e39a87909c4f49f4713920aa4bf00f4047414d829a497a93fc0b724fd234e40b887f11a54a46290875902c54a3e33f86daa51b1dd4945c7350f254a263398495087d482e189920aa50f0f8424c52858aba4742941c77b0f8d4a0605b8022a4ff10e4238527d82720c4c0b1527b8c8649e643788b4a4ef18e48d148d98c1e0b520a9c15311b149d638786070c161e2a939c6b30935222e44584fea4e345cc2db526fa3661e52936c5010c9649ae44f85b4a4d3161448247df89061b643ef88d4a4cf052c01152658aa616ea931c52f22312b7e56f8422a4c301bc202525f8566041292ec60b07a1496e21a8496a4b31dd41b290f8a4af10ac24252558b021212929c5b51116140a928c14b0209493e28683fb05a949061a0884ea41f1f544484e059c0a06ec16751858c020f428bfd1850eb943ee44990fb22fe0ecc389850c8ffb03143e487fca41319dc119517d82c646648be51ada28e16ea8c2c51f080545fe31c8766a2fb22842dd5157a25a449644e85baa1f721c444986390806147c3b250eb8856120a56fc53d0ee123f60b2848291f311742cc48f78052042404287cd0fc923d61f0841c91db00f4020850891d7054c472c0630a8523660a6802291a7168c92048c98b4243aa463c5a122f923162d091848f4316bc3d048c38316483a460c549241122fe2cd9156917b15448d648af83a645fa456c36921f522ae18b8ade914f086489241b38b4e06ca0fac1dd03e916ee2d085ba8563078415841f983ba07e20fec1dd03f90eee1d383ba877b0e9c1de44858b461212281c4eb0a0513fe27584fe8b7316842dc47938b4a1e4a0dbc5a7036d06be2d381ae836b169c0da47958b4a1e523c8c5a50f211e662d287988917168c24544898b461222241c5a30905121e2d184868b0b) (q (ReplayFast.packedGroup 6 0x8cc18085d70bbe0acc32d8d930076504c6c64d938a6e14ec294806d2756107a6c7d45f290e1dac0d082d49afb0df46be8d8f0dfa51426c7cd7d06fa52126becd7d06fa363a6c8c58b0349363e29c85ad0b5214a437b948e9afb14e41c285af0b5a0df4133853704de18bc1bd8d7d056a07a413094870b12161c33e94890e5e51442f386ff003e00441d68d8d88de02ea6acc6090f153526a3182cc9a6307c4304860d2911346668c8d311a7e08246a74d31842e088c6934d199a9236441068d30870b0df429c853b28963634a4f83851a320dfca33830304be0ab46ac86f7048a364a68cc385290e0df429d85291b1e3464a509463055a060c37e86f7007652246d98223291652a630681f0a93f3634a43949f294b52946db8ddf1ac208f469c94a7808a4f92a52c24504ae358469c94a3814208cc02285cf03e1527e6c6837d0b1216b42d4946707020c9ca4f8d110f8e1bdc690878b04ae0b1c683549f86fa527ca3354a18b5216bc0ec4d8da8960df42d485af1b2e519c14a8d7b1b1a0c940ec8d169b1b0df429c853b1b1a0bfc15686fd0dee3684a448223058234d2a4fc5a90b5e0c940ec544b86fa51641aa8d96870b512c1c2549d9a0e344411a8d0ca937180ca4cc04503e1525e8f690eea92b52546708ce504923352a4ad4951a5e093c69a5495849609546bd544d8b5216bca265493831648b2886c555221952463019452a91f1f1c3c48770a90f523ca435453807e07c26bec5390b5a14ec2d79452912b225445943859afa363c1c28d96a91f0df4a32548d8bae1a52a45cd3906fe34c2a44c5890f15521e2c581a6a90b1bcc15654839a0e34241048d12a9030a1c31486c2a8ff106c048547da8565192a3dc6e10dce5142a3cc623040951de2d685af13be0da44bd547386b62952675c0c319d5519e2d685af28ce51cc1b3947586ca2d52a39d4670b5a16bc59e836917cd51c60308204a46704d4919546f8742345aa1bc5390a7650daa36c3a11a3151ae34e83a11a49199e23e8666a4b31cec92c5469903e5112a25d44b1af60dfc6bb5241867e4902a33c35d0b5a16bc1ac835b168d51962c581a928c716a42d79461823e0762a2fcd171a220e14689545d8b364ccaa2cc5ad0b5e5164a2dcb2d06d22e82a2cc5ad0b5e515e1ad835d16755156029943ca8a70dec133830083f7014c0fd54518b1216b42d487c70e561e2aa15c5ab0b5e50aaa27c5a90b5e34646608d8f289b05d40ec544b87020e0c6c654498d9e511e3098644a88b015ca1e544380c2008aa20c05703e92dc62d585ad0b5e51045b88367168151062d585ad06d20d94601543f80ae07e2370c61d0b5616b433586e10d8550f630c81f8a877027406d543980ae185c0fc543786460c0aa1ac4b309922f02a19c2c5035150c608f8182a85f162c0d4542d859606a2a15c09d283d509e2dc85bb0ae6509aa14c18303b1509e2888484a67b151c99e542583f2508e3229421912e20baa0fc05d01b5507652f84a514b901ae03580670931506e3de940aa833021443387eaa82f074c0d55415818612cc8ab81b28e530f6425584848d5727e44fb80228abf157c394918c8d1f1aac1f38496879310d4268868f079211baa09c4170c0201041e94adf8ad22b7aa08c1d5256d45d62a785ba8eef144429085b522ea06c228dc5170a361ddca07c18b109d1d8e39b863f0ec550367548fc304b241b2a05c6712813182434a54078c7618e45d45405824214229e3c551278e16eaa01c8d111454f1e9e388a2a21b12dc88654019f9a095475b53ffa7fe40dc7ed823520d54ffe9ff823704923ef29ffcfc9047a40829fed3fd1fb63b24125906aa7fb4ff475882491d0d4ff612a824f1f914fee9fd8fd9047e3b1a9fdc243047a3a1274dd0351d3609547dd53f985aa040c15b53d9a7f24f6474a82411d014f6612393d8a7f33b2c7ee823f20714fde9fb824304aa3efa9fbce9f047a3a229fac24721794db62a884bd26d94fce10682131f854fc63708df69d2f4fc474b903f04863b4274bc24504b63a5a9f8d0af2062091c76153ef943a18e44f553ed88d613929f5c16f01194fa680d8fc5047a41929f3d3e727d23f841288fd6a7d3092412690aea7cf3f1483c825720c94f9630481f0a7c74f849f189ed097a27829f1c4c3096e27f29f0ca1b13d612b450252538a8e494a9efc7f911514f7618893d6a7b739ac11e8e66a7b309647db536ba6d61d929ebc5510c76485c2db4a35946a12fc2648b0a946b28f425e8a34a7ab072c9d653d38aa216da9e8c5730b694f3e297837121d94f362ce85b4a797167425e85b4a79303540678022a337154c262807d0b76466c93e5279a4f219129b1c049009a14229b0c13f0e6e15441b5936326934d242db51ad8aa2130c8d691a89c9315748c88e490e26041c9b042e583ba078417253c791a21b6a9bcd379113d04464008110a78b0f9420f53c38ab2057a9e0c57f09054efe8b88790a64710ac34e845926461e429b0c73726c14ef687b93bd038e1e842ca83e909314ef629f814f09324eee21e8022a773127424d853f0b2a071a9dbc55d1c914ed6337843ea767157421253b18bae19529d7c043008e14229d6c191034d22c61199135116106660a581c50386053c0cc53ab808e008a448c579085610b4447889100aa201a9a1c5530b6d49ae9a18644a21b) (ReplayFast.packedGroup 6 0xea43fd48078752201a918c5ad24610d36305834ca7db18749f841c182a20702936c5470b3649b22adc55b0a110f162ae83c4a7771dd41ae928a9b0b1a749e08794909b0d3c42691c1229623fc6c253ab903606ca9bcc49d09360fa49dd536d832207240d253598b66130c45188d10dbd330e2798cc2a64712ac1ec8482a51316640549288a2a307248a852ff80c6102c1f64d21897e116c690933ca48f0eb40968508a46313d41d7856d0e7e150a8c7d18f06fe0e047b6519fa092420c11b90bca027287c92c89b69fdb154c2a68a0e9f6302bc0d54f15823e4532772c4a726453a6e1d683b12461365e2ad918c90f7365c43d8219044a3ec2727c3ad1a6136e6096873125e936de08f81aa9b671cd49d44db18b2e06926d5c69d01863c526cbce4f2026082c7f64d938b3a4db26c8d3ef1435363e2cd935c9b1b4fec74d4d85831635c61b48d618f26353629181b09a9707c416a4d4983d64f6412b93f69a8b16b427a83af1a0f1d2c68349f586d24bfa329c4a10ca6350c4fa84a5096e278a4fac9f5095627826a1c3ad07624d6269cc573090d34c62b094049a5f1dec2d68d2b876213d40c885989a4f1674252842b26f24cf2690c877114534661d683b10d2211d2329c3ad075e194a689c56d09ea0ebc3a18d078292150a67cc333230133de0a8830299eb271c1da89cc99e30c649e14ced89aa23d2282d24722790d3628283d286970d342c1834a99cf45cc8aa4cd58aea160c8cf4cc18ab23b949054cb987a611ba65bccb7197235741248d2a997308dc6a44cb79af634bc11e8d5296e3002400980ba8b0f161c5b8824904ae36125b8cd2f04a2350a1eac0470c0e0f521cac2bd072a52545b88d7b1a5e08f412b8d531bbe36125b8c2bd072a52545b88d35046e09446958ddf1a852dc615e8395292a092411a85871bbe35725a0ca8518521be625d8c1c8d531ab435485e687e3344468b82511a410e566988045009250ba15ec2bd072e0af413083950b120fc4a32804503e2182432dc60d0f150fc66868d1704862d021cac2bd04c2196c1ca83f08cb70ab415e82610cb61bdc693465b857a098413782c30cb609b413385ab1a5634d467682450486350c15686f90de634f423e8b97196e3464a268b408cb736ac6b8823d1a890af632d82c319720af42d58b7104c633dc6608cd519ce1be45408db101ca513a673ccb90559335666082bd19722dc41318cf704ca36e423e8db119a31be41564cc1857a365ca528d8c8cb70b0c65c82bd0b5e2dc4660826304be33dc6a6865b165a030c52c4cc1858632e415e85ab16e22e5c12f865b1a9932e615e946c96e3365c6b094a50486339a5a0cd0d048a08f4668465b842e082410a8db31a72524466042bd8586162c2c485390a760d5c65c8b4116e233c466a826328ce5164181830505760ae415e81a91a561e2ca1594850cb5335616185ad168216ac5b88c390b52311c2d78b5519720a4c2948cd519ea2a2c2598d0719f2518ca3280af014203d43fb88a3267a31049d7850908d202ea67ac2c316822dc46c74cd5858632e45a08b7119a933c6134825f19ab363c6784b71968232e416185ab0b5e2dc4135826904be33c46b88cf506d22d3437f847d1acd2dc65a0946716820d5c29c85a90a7616bc1818305064a0aec0ec8d90968332e45b8836906ae344ca1b82ab0b5616bc66a826516812dc665c8b711a27097c66ac3a11a192dc61ab85ad286e33545b88d090742341a684c36514f5341e67582631a1933561ab94370b5a16bc66a8b469683341c66a8b409a0f16bc66a946b168533561ce83a11a260b746844cb9867232e2668cd0719a2529c6904ccf8b5616a49f64cb9a8de0d5c11785390a76519ca2c8ccf06060c1419382b91a960a4466a8cb91a6a50ac11f8ce499ab08f412282431a863354a42942b196d352e11785ad0b52352c11e82451a861b943e34d4b9a9634d4693820d0dc23682667c2c30b5616bc1358269199e0ce46d582ad1b1e0da45a6847d0dfe36726c7c5ab0b5a16bc5aa8c3919fb030c5454cf58b5616bc1b48b4d0d3a2d42667ccf5047a09141218ced19fa529c6674d8d99ce365c12d8db69adb0114a544d4f9a2e348412b8d069a7f1e2416a4d279a4e35741208da89a4f08f412b8d6c914f19f42f341dd83ba229a665c0fd00521c1c3e94cb9997e34d41058d4a903f207c0ed4cb78cb6349c69f8219196d196e32d8cb9041a332a32dc20b044a353a1c2c06101190b0e1be85ad0b5216bc1c2837b05860c940ec865a9afb079c11985df0045196e16194870b16162432d81a5237a0b143c58ddf2939352611a8d348cb70b0c32d858b0b121bdc8de878a8cb716bc2d6837d070a0dec16183270b521f1a1f8cd171a1a08f468342c3a90e35f41f882c31bbe522416083550b0f36a46bd824d1a690fc66be945f0b5e16b41be838506f6521c29c853b060207940d0858b07e10b0e1618d7d28be16bc2d6837d070a0dec2d4853b0a520bcca3181d9030651f414583550b0e35746d4823b1af5161e29c85ad0b5214a4371948e858735f4a2f837d290e526c161878928c60b52161d487293635f41be947b28be16bc2d6838506f61624a2886fb1b1e1e2c2ff87310b0e3524a2f85af0b5a0df41c2837b290e16a429d852905e60b0c145942b2851161e2c385390a76079c050827304f2)))) (q (q (ReplayFast.packedGroup 6 0x4640948151188616744ec89d5150e12fc08092f88a3735946d783391b3503ce0038151018e310c2a8859d15ea06440d480af0b6e2a1c45484bf0ff204040e380bd01e601ec5ce4347808a02ea080c55106ae0ddc6d98c4a818f031c0808b1f18d61564962810706de30340968ca30b3e4dc444491710f5a45546584101868e4b14080812d1632319c8cd8ab282034b14080834786de4b1408392fb16022fbc1a38a94818f031c50c8a1b03964b1409493d506e203fa063c0c7258a146c08047798272438a28dc1070aa204b458c83130272438c559410186de04b460340c78b3a4b1409480c70f5a4f540808737020e15440e58a3d1286251c5608313027203fc1ab877522aa4d7447f89010942192c44991990a021c2c0b083b30c624d12080c1070aa2167425f85b5113a45c40808347862604e49284101a2aa2c9a063c5510b3a0dbc0e589b913761eb49ea8c130e6a03fc1ab877526ba12fc06340ff832243b40e1809d0201031e1b78a76816726e44dd8022800f34846218007068e02cc38980ff1a42310c0038b51018e0d1c05987130aa2167460f84b70b6a22844388441076a4bec083832505aa0fec27494d72166428c0c590410eb20ce43bb8402816715442ce8c1f096e16d4450888b187a02cc69843479a42310c5a88007018e15442ce85b711521fe408f8346884f108c9698420868f15ac0a489d913aa0c940c18a8700de022c04484bf0a0a0a5c5ce40ffa36a30f2063cbe30aa21674a6840b387664c3431f8b9c800f34846218b5115ea53a45f194d5113a0594896889f0b3a230c625877b0e96524c1ab87a50d2e1b0461a842b000e4c8c61e9285183d001e3bd874b225a524c1ab87a50d8230d4252842b031621b409a85510b3a168442d8347018e1c4c38b878b0cfe349c22980b309fa03fc00340c78c9616749c084ff0212042c1db800782ca44b409a859d0b42274c4eb877b0e96062ca4981af06ae1e9434b86c1186a10ac25280c5018e43ac42d851b000e0f6c3bc8426a9d3348457a8b5118864cd4a6a54e7a50a0f5421054e58ad646828d7c1d3023e46baa71c56b29c14e1e3039386a9c300ec18194df80c20242445c4b7076a222c2da54dd8936127c1f084e8881301f4204524fa326157492754db87f61432690d4511a41536625f93cca99b078c16654cb896e2a52a28c44103a6047c8b4832d282e0654a284d21a9962b2c5bc859d299a15642db88a1112646643d68b7f0e6a22a43fc928516ea294425f8b37063601ec3b0815b0e26041c27e8d210b2e06a4057829701f13486528859d0f1619fc0588d20a9af502c3c585970efe20840d454d1a66a16daa65d4cb026a1eb4a6887ad0b3a53544509199118604d456094cfa1d22f52a65c7ad29955336a668acb16f216745ae880b166d53363d694cf026a1eb4a6694d10f5a167440588c317a9533ea678b26a9ab16749a154d3a25a524aa68d24d1961533e39a8b1f160216742a884b727530da49d452db8cfe4b6aa66d24d18e5532e58f8b270b3a230aa64c8ed02fd531e09a91c4a98b4c1c84683cea98718e431d8a5aa9831d641c7515b8ac6134c8ad54bf86c623ec28a91209027062c1ad8813296d47fe8ff8764a97b13045828b15016221e2a5dc35523bd52e606e81aea96f062c1ad91caa61f52c47c448cd919623348b8886d0f2615d498748fb8e6a0d8c1c791cb10a2160c47d4683a516160c91646818d061a0443754b586ba48a49dd54b39ede16fc83454b18b7e42f2a57c35b026a524c87e8e46a95b44b48b881b30b064a2a883c55906321d9243cc6852206441c214869708b221e4a4452338ab248ca796d0a309fa3cb2a55c18b06b60d549d554a5898202c4342845b0dbe21e643c88d4a94310ac1ec9404a93f3f2c9059022a93b1cdc39a8be6a11b04a40d55027a04e40fc846833d215d409ea4e9039066e409aa4ec3430672422aa47d02d0eb24142a45c3af09ea150aa44c6850db5521e6fb85fd291951f613582670f494626698856124ba4622a3dc26104be0c0a75bceb709fa3982a37c143020951b6293853503014c162969304a8d7051c036546783d2079418054658b2e069a858d06720e213f47934f2f9e5e42a427e90b091df14ac477546387ca01b25a3c35b168d517e02e9459807602429d7c11f1a6215848c4860b07a24ebc0d55451a37e05f2a27cb8b054229d2a26c19303d20adc2f1911091fb130425e84a71551216e275859f10d51d9e34e87670dba144447e88ca8ecf1cd442d475f8ebe144c3b3544b8d664c42a1bc735285f1a743cb91b3273150ae16a82cd0e1a0ada4bac97512ee008a950c147011205fa43ad2f5254206aa34cc7350a961d8438a82e505ce0b8c39a85a509d6152c2cf88690eca1d841d4861500b617b43ba85a50c7607e4414886f0d021a642168875069221aa421c1a50232210c0d35429825a0692a02c7350eea1a7495e438986aa0a741c453fb8ac6134c2e053f185360d541c453ef8b4a45c4447857b25154fae2cf93708203053c0808022a7bb0d641ae8a7a968f0d641ae8b468ec70c443b1538d8e6e4f723c1c0a70f0543a62ac90e8a657156499551a98a9e46a2713c5591c4d49f601e93eaa4a7166c929520b846a4e3258dd38316351c2e2ac920a89e3156493e40ff89e203fa277c4ef0e150f7e1d483de8ff7) (ReplayFast.packedGroup 6 0x2bb2ab4c29f0dbd440e39a85a703160da43ba88ad251602f447f91032ac710a4435554d90f24a54578859f0f76553457a51e388221f54ab187ab10f2478c5208a3708564a5451c84eb0b3e559e2d3818b272d559614e9488a3c721e43dd8a3d23c61eac52051e38316169c39a8775277623fc4808871238a22b428a8521017a4a5451c885b0852440c51986390972478aab1c4110faa21e451851c983160d6c8e481b2aac30d541c6555f898250be061942eaabb0d548e653198e6a4eec8e289010a2a4c62aadc1b5254e553a8bfc4ff111a192c43988e922fd556631d875ea23f447c3b0467b8cf610faaabc2a7072155564388402aaa72164aa8c29b0719553e2548484aa931cd44564cc9875e3322903d2070351550e3f980f690f34e6443c553b8c0e17f420e48798f564a5409a95492a9e4934a9d8c410b3e062c43c9543187121e6620859f031621e2aa7c135249a54ec6208c230b3e55361da951aaa971ea45435549826a1eec9268c4aaa8f214c1c755458e960dd43d250fd8632156439a836321f9550e21580c3035e2054aa0c86d2a7f1304058912f8d0a116243cc4c101620a7c43c80bd035e44bc07a551b8c72546aa9ecc23250e30e2a9dd24d15151f463e88801021954be39b830d0ec12bce15391ca95af18ec40947d58faa062c208952f15e60d5456b8ae5228b0c3409f914495af1f542088af32a5e2b5c1aa81ad06ea07647c04b23817a0a1a56bc7d508222bcc5918355239a0c5c56b55398856216aa9bc6e3051554d61b1835f181d1f563ea9399863252ea3efc29507211f5609a84110faa0c4c5f0818b150a4934623877b06ea1ea43a587a5000e1a5c36084c11866030c0d792a727311f5620881350ab21d443ef924d2926311c40b881911264664440815f020e1f545f0833524a11f563d480070ef60dd43a587d50f4a1d9434b86c10a3e30cc25390ea8fbf10444e889cf06ae54c41b287a90ef62f84003874b0f4a1a5c3608c330856129c3ea87df0cfe1e2ca99c72f0e4a460a3eac7a9000e18ec5cd462f8faa20b21f5c3eb0c5d1a0e89691710d054e5e3ba92692775233e0ca85988fbf1b643ef88cf0a3e4e5aa98c35b06d2311aa97c35b15e554b62cb81a8aa13054ca84552b8c5a0812a94c5910a85549e7f590a704124042a92c5db0bc61d3ca4546558ba6176c32a5451a61a4aec1484411a8a21042a91c49f0dd61262a90c57f08a9547e0a4830288231efc208551d95aa01fc51c551b853e5292a82ca9125cb18e48395233a2e21e5a83bc04d25c91a6631d9072882354141be8d2127061044183869915ae18ec83987ad164541ce39a877506d2486234cd50508224e0c1be8d210d3210441be8d2120e618ec3d68307157a01ec1919367246541ce3d68bd08d331cd409a83070eea0da494588ff12022414449883f0eca18ec5e3869906462e2a406c5cf0bae195a208c80d0f5a2c8c208829306fa34843ba83692516240c4688ad7147618ec260905b8d0a1b7a406d0e3026a10441be8d2105261eb455e8bd1098218ec874868510191046a82837d1a42416c58b8a3b0f5a2c8c208925915c910461b487752516240c468890110e2062c2d388ff10b613041b68ad70c760a9446086df20ee41d457f8445082241ca87ec76111ce44b48b892992459416e3d68135249a416c18d8bd0a0b743f409a837d1a420e64926905aaa2f01ec919505b957a0a7ca8b905aaa33106c32e551781620a7ca8390591d4e0ce46ef9016a1fb1eb41d1835706da438c09a8c0f21fa524c0839251102d40be8178237213107860ef81e106a54fe69fc82ceaa2b08cc9c55513808e06a298bc50d2386512c98b50fda1fa303aa88c50d238606aca2592beaa1f17542f08694a49f04b4927550d832a08caa82c12d2a0954261f28cc2a72317449c8445b8ce208ca22bc4570ae6116aa82d5052a120e7c6dc550ba2e24a2aa84d5050882512c39892850a1a4afc1cf81aaaa0f1a1414f8f7f0742418aa82c4411a4d540e296852f0601389e03d863b1c4d540615286dea9ff18ec36f54fd8c762e9a8ddd1bb235546162089184901b1b7c468880ca9f70f9421154f981861212684c3691a1153de02e808ca9eb2c741da8b049e3b3c740ac8deca9e7274c3a58153004607fc18154f187c2127aa77c03b261953b630580470e1d4c9e09a9326a9d72e34a74d25917a90bd617b82f50a85536e16392d2a9a314a42cc548f8582409aa25c6050c0e14329b8c54b0aaa31929a2c77524d24552991c4a5279943f6189813f25b243f49e1530d814202ea97dc35729254b4e8e194da9c17205c705525186261cdc449883f21e60b8c38982af05a1450640b919921d1439e1f4849ea1c71cd4a6350e1814e0a3a6d7c0d70045186e275938109fe223c07e83b900b6186c08687ff0ff5349e398924e9a431ef400349d78a5a45024e9c1930299224625b84bf14d9202ea47904c8ef30da4946434781420d1a063c4d52895001e00380c702030724079c19122d1031e00380c718862bd4079859d183e202c5ce40f3800e031c621855115ea03cc5f183130202041c3bc8a86820304e4189873707de15442ce85a113a6275c0c885b7150e227444f88a1097e1de4436889321c21c2c87985ed0e26470c61e84eb0e2a13f44478615112206a405790e681e7001c063819101e6)) (q (ReplayFast.packedGroup 6 0x2bc4439483d8b0a111440985052206110441e84bb076a1c4c08f83250f520b5427483fb214520f63898441023e0c943d482d509d231ac1fd84c11e59186e09f835f107a210441d886d2296214492581b5071e160406f84548b0b204c2829103118211140aa84410b0a1cdc186835f0c3621dc2aa911f0ec20a9c47388e9225a492c0c4918890ef47e4632461b86be0c3439b854b0b3e465430d4585888a161461d858510262fb488184bb0a0a167c1da917f0c7221ce3d48c0c8b0b204c4608445088205242c28307062e22345e388130b0a141446083172206167c5d484bb076a1ea48bf8639179916162228149102611042c28873115a2f1a409c8c110ee273c4094c058a96167c27f481390ee440c4608813193a2e2a4f3c13f296d23a63d48ca28c3704fc39b85a70a96167c3b088e711d244b441d864b0c3606d2409c8770a0a440c46082a106b60e3c428912d25b2204c3d4863b181921de2228505220623044f38307062e1d2c0a4835b06ea0c0c3bd95450d6221dc1538bcc90ef110443b86b10d8209ac272907493cf141422289e70e2605243a5832528ce15ac6a2811f0ef62f46aa289e9a53a0b543c586092305279e282844510e616146618bc68b0b440c46082a10b0a1454a5b48738a0a440c460854b10e6161415387a9179921ce88188c10a0a21cc4cec77b2a8916161ad858490e70d6c150838f133a214c28a851110e52676150838f223e214c291851f10e7224c705875f0c7621ca43bc4a9098221ce35886c11931141688188c110e61414607830d027e52dc1508bd08a0b14142228441029221dc456c325111921de282887318de440c25d88c1088a1104653859f076a21dc389811f064a0b541fd91c906aa424243bd17f0c7e2f42439c50522062304222887710e61c4c8da9371115a12ec4ce830d0eb2279c60248ada4b22fb2439c8770e6a1044a988505220623042228155088221cc4ce8307111a04c48e24873a6e2496445688731809279e1da87352776471448085212aa921de22084450a0a05244ce8307111a21dc38988c1082254c49b3488d824252fa43bc8c1133a0c5c20895310a0a440c222815526e222b45e3887389761cd42cf83b509fe22244468877225a45c4a56887301ba1e4c20285830a4206c2456d3710e6a279c4f48c65277622b48e2859f11fe030405f813b0c9613fc9c083b90fa1472618b8bd090ef2224446917110ee54843c951899a62462409095128a0b440c4608505139e26746078c9d827e0a6ca5b4505888a15ac282871322062304a27811f064a0b545e882a1062e472440980c30c6218ec89b8c9d19da32c2a27c4450a0a1c4c2089531118226741839367823e0b4415792b9831647fe3ba94a4933b440c9cb88c091af0a84a5a4505a20623042228505139e235c98c854b23fd1416208953122062304222850523fe152c5e882a1062e1616a5b8523223d141622281491182440c2d39319060e0c5c08f91f922262f1c4cf899d00de022c04493bb03161dd4275854b0b3e23fc48189050b0a192c3fb84ff0536110c2825235827e23ea8ffd1f9194d382e061842b2ab530ee8fc8c0491af235c4e7c317061a2e2a46bd53526ce1d8488f88930542513c7058bd09183111446091030822169c0c591f91876273c62395310e6a1dd43c988ff10b610a42158c3324b22f8446b8007257222b24e7c411088a47e461d854b1182440c3bd87a9000e130446b8be1139e1c4c3c5867f17361cdc152863b062247fa4e7c411088a440c460800711ae2f841b291f91876062c1f78155173604fc39b859f0a96169c91a831111ce23a4896883b0c9606dc30dc2e705c6030c30d48d78982047c4e889cf02920c945cd9113054a18ec037808b011214143fc88d720b523062089103088a30748fc8c3b11820ed42cf87a92a36001a460c411183a11148fc8c3b2206311ca9887752516240443888c11735330e08f8cc31a6152fe2b0918911da060a881d10308222a143d48ab914c652f6151863b062e204a661c5ad02921d2c1928cc30816444a1e6c607079945fe2aa917e8903062c25385a707120a744288855225a223c46881b709025222901d3e505a5440e2229103157a47e455884eb0b3e52f41b187352776559c4568907085210ac05e885915524a1c55c8a630546480a913c31706aa0a5491354bda20611148fc8ab10b3e047c55e8a93076a152c1b1818b0eea4eec92c88ff14ea192c19284ff0e260b4415794a586aa2132958d3bb23c744e41c4510388222a12577c29524051f560a483250305111620887d523c61eac22248798e5e1c942f34445a52a2bbc43c844506b61eec9588735277622b448380c310b2440c1539560a207493428c8b0116322c442cf9102a5632c74593859f054e4ac4a555397853652d2958c0bd018652f2227c2a70c7252fa222c4bb0aaa4a5457788790b4e062c3dd92b1294a4eec92688ff1202240c28c85210c9621c446894f516320a9c31c86df080611142279396a9eb15542cf83b509fe1d6420154a587de2c74a7a8b270b3e0a9c31c94a4a56312ec2aa8af1164e2c6439a93bb249a52d41da88ad1202148407192b095e30a9c31c881295df21e457787ab15f12bbe43c954d15de10ac06184a9252a2bc42cf87bb15ea1a74243954110f9553643c929515e213ac2cf954d2206) (q (ReplayFast.packedGroup 6 0x561e42f88b4a5ab12cc96a55818186560282dc6970fb1274e14f905a8fb30a7ca4440758232274a038c8a12332224c44e883b0aa2466c39b870b062613c4447863305ca01c403a83a90fb15616191924ea4ef01f493b5583886a1334abd84730d2e4a3aac0d2d52aff1484244557d80fe101aabdc435099a4c42abcc07d01ed4f4640c912d110222749e88484a5bf12cc2ce85b5113a44b40b292dea40f041c90352df8856030c96f557787824edc0d084708d5f10d426886aeaaeb55c456e557397ee4d8464755718c765442ab7d3a915d555b61ba947d06054d6631c9358aa43548447f556b8046559e0ff946aa34f14d40a391a6aac307cc34b828aaabf0f9c2a14187830e06daaadc325023e05f2aaac63b2419553e96c8be2a5bb1ccc291851f0e6e06c45ed83570f4a1a5c36092dd17b955361d981070a0123663c3846f08e60ecc023850107a6041c46c4f9186ea3e42aa0c6bd289d54d69268c38aa6349346205521a3820d42a8dc6070e1d544e0038c2aaa230a6482d550b84823d82a84c3b513f52b968c387a4869b0c3418c8ae48097012c1a65505a9aa1042a7ed36510a5330e1aa8cc2a9e7215c8c59174a9d723141c654c5898616eaa5fc3551edd433e47390cf11e152b644c882ea4bb05241bd45098a1249748c954a5896e53d2a4ec8a910b20e22a2cc4111769481644e88a1225a224c90281b0a63b4c7442b52198e6a4862a27d29d285f43d43c553ab91ce15d4a85536f8aa24dba9c0d17721dd4dbe4288857219f45c48c590cea6cf09c4aa253458422515297ec29d052a2f32979c37f07063dba964c12f23854b1e05e9108a56f18ec15186dca4af463c7c0524b8e621e2a91dc12d0e6254446dc520380ce08128f9c885103a06ba8f5c0bd0931477e21592c8a397047ca0b51c99202224c3ae51958b2a069a8c4c13521fe06ba722c56f00d239128bfc05d0045440e2aa92f2a19f4e149454f8f86be04fc8e548378e3a20dc3224f2d86aa0e2a31ac635241d3c6e2e980229dfb131407c4e0ba476179a661c29d07193276083936498cb21641c64c3b852a0a6c14e8a6497fb062c4fa4beba3e60e425c3c2a7018652aa579c37529e52bc686f843e9037206c0d84ad789464bf2474d1832a891d9e44e876721f123061e08d30915b14c42cc484187824edc93f8840911b0c648ef4877854e030c9d54875899e1702420c12b2a1204ba41ec737027e0b8c420918b229620f2439d52f11ce23c4896918b107b43c43b3c5770b6d1a668f588f28c371b04aa2450585460e42240c18b06b65052227c31705420e3a222c4a524ad104622291f9089e1204282844503aa10448e78bdf0e6e0d943d587bb188230f48aa869912022e6430d8c1b112615549064699a7f62a0caaf8c30889f1114282856703aa1704220811f089e34c48c993af0256104c0be91bd032a02ec0d5444f888a14140ea91cf023e12042b385c109421eac0d287bb03121d9c269844f062e0c345c4444f889e0d7c09f887315e61a62227c44f180d1d9e9b7883d061a4dbc41e813f06be21cc5798ab7154e1d9c530487399562234559483d907a301a227cc0b17d6113c539483d98162ff45398363285d1a6655b8a910aaa541230dc63929f9120622285050ace075408f869903561204183818102fa051ca2c4481882212042828445239e075430d86990ace17043dd844109f61d44a62811f0cbe20f41b4949d0eea1e4c480889311fe21b42cf854b094241cc3b0871310ea0ed44398c1e907b06b41bd8be71846312c1b283b50c72433a34cc4110902186c2828445239e52740ea811f0b3e152c27585670b4e06b495b93fb254206940c4819501b621dc45683690d320c1c0be808b289a0b340f1911113560c444c94699907a557c34c48ad97c630d4215934490ef06b41bd8be718962a2c5d08c3906ca0a9406182ad1df921ce31d8b928d331a6452c483d8d322e5a409d20325e912062408505088a075408f856710260c1c0be8181028e51640d548139026120430d8505088a473c20881ad03aa0dec08f84fb088253141b18f1b1f1e13f498c48138c36141422291cf10e6186c2828445239e07541ad8481082206b41bd811f09f6159c2e084410ea21eec0d294c50312197c409883d027e2bcc54c94c3076a433a240c4450a0a07548e7811f0c364adc9fd81a50312120439a836310ee0c5c1868b8714ae557c5c6487786c6167c2a584eb10ee22b409f8af32ace41cc215863b14bd1d9e21582a30c761d9a456c59f09d623044568a7091830a9ca5a48778e6a21dc09f888d155622b62159566911b23ec15094ea90ef29dc9638bfe8903111428291cf0c361204439c317061a2e42240c61b0a0a11148e781d506b6047c0d2818927f64adc2a584eb102620f439b813f15e61204557483d94f62e441538ad69027304c5608bd5027e0a84a5b461b8f5614122c2c42b2a9d141622288c10b0a1c4c8da861b0a0a0c5c5e34505888a161438991b51026186c63285052206230457888e88c37111488188c10a0a204c2c2861b060e0c5c5d483b509761d6438984410ea2047c16a87a907f613a432e90d68c3716142cf84450e26204c28291031182110441e835b10e61cdc09f887709760ed430d82e3055e047c16987a907f6535c27490b3067a410243bd4b70f520a9c635487397da) (ReplayFast.packedGroup 6 0x16262d8837d00aa34843d681350b1255cc92681351582304c8cd831318e63924655923f00f62f522c4d0e30b111d5e21a84cd2aed1d4e262807d22f916263d68055158218a4655813521de22848cc94ce8407030c96b42018aa218e4a6284c31142327487d40c590be0eea02cc46b08ca125a02ac7ad03a6154402a8059146a16ec44e912d25b203149b48ae30b3a55ba062c0550402074c3d6805900aa28d42a885bb113a45c4407859b2666074c3d6805900aa28d42a885bb11462344aba8b0c80b304d43d680c521ca2274450912d233243a402c820288131cc49274203a5b21fb2100c7312b0901663d680c521ca22744509199064604d487488a311a222a43fc88711126227c436912d099201542a8820124ee01646938203052616242cd933317762ebc3ec953f01621a5c214842b01ea2f1405e94f08407015419187ad018a439444e88a123321544264912d026a43a410080591a4e21c4449927706da228c468889f0c96169c2c484eb0b36494c27f810b02120e9c9998bbb134a062c96f81af018202fc3e682030f12274c31987fb0a4a1d5ca8342038f5a015419182d529ae080a100c3a100aa1c4cac287ad21ca22741b68323026a22848cc90e91146234489685890b36080416a94d72666080a1efc0d11b5d080e2648bbb031606bc05e905b0519080609a90e511424664874889d225a1c4cac285890b36228c4688551020e47a43ac93330992274c5dd40c5826a01543d68203097a541410080c51139080e9268aa4840304d43d685510b76228444984090f5a04d402a87132b0a080c2cd85510b76228c4688071063618ec9eb87352a222a92062cd0929a50166096875280ab1eb40e9855100aa016406284c90b762274896917125b21de457540c594824d84517405980aa1eb410081d30f5a13242a885bb113a45c402c8731101e166c389889f0c9613fc1d99253020e228c46888a90ff2228443888930f120fcc0d480af053e03d406183df0c76468c3ae86dd0e6a1a5c582957b162901662a884c90b76228c46888a90ff222748b881d300b2203c2cd83a106da0a7c062878b07be19fca7f480f8ef22c721efd33315b908060e98a412666166c3148a3880ab1eb42a8813500aa0f7c872880f113a2284896889321e608043f6d2c3172108063d6805507be0e842a887ad099204d440790e5113a44b410087310ea60c8c45487f9113e192c3c287890b1213242cd925309fe0ecc1f9829f035202bc07c8159072a35d482f875588be1662100c7ad00b2439445487f9113a44b409a8551101e13243a9858907420db42648201053e0312100c78b04021a2c0ca819d04660a7c9c44753820e494c2c4d2c317950f7e09a858907be342439894d322d6080a2c4c1350b12080c314c73100b1162609a90ef1142224c204d32b00e10fce2ca819d08e901c69268a6880ab1eb4389805507be1324872889d114244b4438919900e204b48c8840925864b645f940718f5a1c4c02a83df21ca2274896839f25f61eb438983df21ca2274896807125b24b0c60540718aa21eb438983df0992439444e912d1142466445188d107e60a7c1d087ad07be13242c9859709d61df43bf87730b12163c87288a90ff222748b881350b4e1e1c05a82d103520adc05780b701f603d407c8233017a030c05f807d050e0a3403886970c524a4c88a910917e50fce38981350f160e7c1d0867f053e1b7c3ac81631aea35dc82f845d08d61664753818929710f7e09a8551233a342466a94d3113a16dc87794c50aee080c87c919115310156389805500b304b42868323226e0b5202ac36d00aa1eb402c87730b2e1dfc1ef813521ca22848cc90e911521fe444e917109920a7c1f981a9015e02dc07a8233017a0e84146869725262f2a1f9c551020e47a43aa94c717950f7e87288a90ff21324389829f074203163bf85970b2601d41918787016a0b4416a81a903d202bc05c80b701ea08cc05e828703fe3c6c0f840b5820e068498f926c80b3015487288a311a2132419187130f160e8433f829f0dbe1b6c3ac869720be416405a846b202e090c7534055826a1eb410180590b26165c3bf836d21de2274896889f0c96166c03a83230e2604d42a880550942031408381a1267e140202ad0ef1142466444e912d00ea0c8c38981350882015408380c585a206a40f480b9016e08cc1d0924d12aa008c0c581ff164606ba02ac71709d604d42a885a723d20574936831b0eaa00b444783f300aa50641dd40598f5a04d410187130732016425080c48407493455b40c58aa2166c877889f0c961e2c34580c50f161a2c34983a1253a01d419183df05a20b5410081e90b2a06540ce8471075a013410143df834204a40f8938a84031e2c349832303520b5405c81f0818b079c6ef9135046611c4009800b003e5534996405986461eb42a885bb113a44b41d0805925862ada02cc7130f161a2c2a885bb114623444509199113a44b416b813500b21a5c05a828d017a062c0d740b58f161a2c0f38233003e029ca278201051d0166275867f225a04d422085a72afe1b6c36c8189032a067414c86390c661d4c3ac81af0466223c8f4816300b240bc08580850fc61f9435383df0fda200c23c80c5016a1b0c3148e8caaff19fc36c875923d2041c27e81a908d60f5485152d5aafe4b52ac4c6450776))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbca2748df864a1d2c0a49467023e16b40d480b701722bcc3fec4f511bd1f4609a8319296d140e3d481b180aa1d442d881b10f8d0d3e1539358836301c460581b1064a047c4e58e4902aa154434887d1156e43bc0c5835b113a227c89688490c9645640d9813d0276140c389878b05a21dcc157834e8a07166c4a789530a0613fc1d98037220204343fe8aae8fa31a440388c0b03620c9408f8075139639242a8905b21de2274424835b0fa21c4c3c582d10ee60abc0c5834f86aa0d3a3e8c55100e206c44e58c0b1c9201d4348905b21de227c325835b113a44b42cd81550a0613fc1d383b3006e44040c59159282a06cc09e813b141602fc3e8505b942e28540c5835b282a325c21a84d108e602dc05c802307d20a6c8f594aa939701544e581b11c92302c038869106c61cd42a8811f064a416c389878b05aa1dcc2c98793120a462c2dd84a1226e11ba82dc0750d220d8c39a8551205e16dc87785bb0aee15d425087931a862404482889322961d840d98317017a416c25584c5154e24ec21a952308e60fa4940505b94c202f4061905b25de316a82dd109177940be44e917127753c6e18b95589d1b13242dd4e49a3f2302a6d7ca7d1aef12cc60c4c3198622a0a58acb1514fa132460f4c31896630c26bac6390db1349e23a8477086a139a690d0cb207a08ec8384d09898a12ac5404c9d8ef227725ccc77917412c5626284c3150d2b9631d8a5893531a448fb48d98d22136c23748378ef23102357c779184506c602a8551181620dc0d890ef0b76131441e41b1906e01c4605811f00aa154444e889f1142228c89691710c96224c43888d10ef2236435781b1125a24a441e8a8b0b3606a43bd89a88363130c31c818b0aa22c543a5877b1a12148c28f81b1035e101c1ab80e315c92c5636289cb8ea223ae2d887c68d5f236444e91710ef2227c3258c0b023e01542a891f911d6552c0388c0b064a05242a88055023e227c325889d22e21de446c883723f223ac3a594670d5e166c3d4877b035227644d4cb152a825512475cc4b18821a444e548d9913a45c43bc88a311a222a43fc883700e2302c192811f00aa02bc05b80b911b218e426188eb125a24a45798a8a91d70c940a4811f00ea0a7c07a80f90dba02f4037869725d2060c2969467133a277cab548d9913a45c43bc88a110e2224c44f864b23f223ac0c583250292047c03a89a907de0c942a88c4b13ba277c62086910046166c0ff8b990e261e2c2c9877f11b208cc26886ff0dd60a2461c835728292e66262855123462e824e5c1a907e6165c1d9878b0e2613fa475d54b15151abe45088710aa213144758c3d173218fc03f91ef080e30c41eb86ae91d71d2c2d683ef064a052408f84f30ac234c40c183cb11d60242439c1e9299920de0388c0b064a052408f807500aa154441b90ef0b7620f42648873276e444c61e89cb139a0224045913f004521ce8fc8c1a907b47e4541483780e2302c1928149023e01d402a889d22e21de441e8873035206546908c9d00aa01c4605889d22e21de441e811f02920c940d4859700ea21cc0c5889f0c96154453e91f918365514360859b106e505460c4d21864a05243a594670b5a047c03a8d210ad63324a9481a890e7047c43989dd13be004c997483d864a052408f8075016e02e4439874b28ce34842b591131a8a20f2690c9c315e521ce4398c23193b022c88949a98e961ea4a3389d915e521ce61189dd13be444c41ec089004520de2cb83570e961e944e189c10d7a2c54a274615886a126a2b8c713229216ea038c9a900e20fd61fa8389861a154409f835f118e0e221fac55110e60c341af883d0e0e04fc463838f0e6e169c99a85b721de16ec2bb857121e2205c449883f0a4a1d9417383f50bda1854109883680e326a403880550aa2302c64e91f9266a43bc2dd84c9150534263ae871319971e2c33f9568993b47e461e90ef113a44b4aa74c0b80aa16c40d681d8964743bc66549a9835a16c402a81d900e247e44d48b2314ee0d6c539818b1807330c2cd88c4964701c45914bdd9002218a5eac8a910b22f2e1ad89a489ff166c27f4b238aa247e414d8b23099216ec454885915d52f1627c84f7056d22b621a88ad093d2c8e603835503160d6c2cd94ea93a7216466149a980aa29ac03881ad0b6207648fc8bdf21de166c9998be70ef6228c468889f0c96062c5f184c9135226ac08f8551053e274c0d48b150f1619fc349868b0db64d648dc869717b21e94abd8357282a2f7258ac71309fe0ecc3c483f293a70154535807117c60a7c0d685b103b247e45ef859b26662f9c3bd90ef11521fe426489a913560e54057819d016e02e407a89d30186008c5ee84f923b92bae1ad8cc295c707c416949d397c629ac5ef84c9053e43bc45488a30ff2234407c80f5017a030c5ee843507d24424973863917b1203e26484b317fd01c62a8880f13a604fc186835f118e0e3c3d4829b052a01c24e9c80f00aa16c40d681d90aa247e43d4835b13a629ec60590ef03162274a0a912d18064bc40d949d393a6517453949d386b64dbc4d2c3552aa1203e40780550b6206b40ec813f23f21ea499b9530901f01540d685b103b247e45ef87a90b364ccc5f347fb87ae498497447ed8b5647722c4c435018d01563de858900aa074c3d68b2726c22b9c314945d1631) (ReplayFast.packedGroup 6 0x1ef40ec505b99424b0c5894eff98ea4b0c5814e0b831606cc0d783691c15396e96c8ae925863052724c0c3031627d40d78e0b826a2ca26e0d49b05a91afe6e080f48d731afc35c8727285d370605795829b0b23046304ae5818612cc57285bb0aee15cc28881b3254e53e264ec5151939353609091f09a7343bc8ba8cf5987e23046104cd58aee16e264ec0c323e6121a632c0c31a723012605c5b921de1ada602c0c309662b942dc8357113a1e9489681650d2e4b525edcc6511512f461b19152977b12cc2294ba7898a45d2572c4b30b72114c44e4a6f8df61bbc23b49e987c610724e2d12d22e21e543cb85831a99253e1b1885110ae231c8b8918b270a1472448c2531d01222e530807d174d212687785bb1952132455a4767993e132455646d99cb603a477f46af94ce01f45d6468d8f2a1e5c2c185230a3e4d32341c309071d19463cb851f1b0918d688482712af515fe21a90e688b3462c8a593430aee48b21b5c553026a0dac39d934919aa15dc87c4455a616241203cc07902160572229c165225a030c217c1b50366148492a442d826a06d21c4c4c922ee16ea0f0c551219d04f666a81350aa21cd4341876682770a541c740718d1a1dec22a8055072a01c42d881ad03b2047c09d856b027a01d40a483251a8a21cc88987a90112022c89e802321be0ab461d83551af104f609e83f50f5229dca5e8a56827b0d6c0c5813d0b3a1b6209ec35b031647e41c4859b118a0fd422c413b8ef61544357859d0b6e227444f88a1225a2124436864b10e2062c1ad91590a4204f409d88910ca2253c0f089c5062e18fc90241e1896e16742a883b51116114c38a857f075610b421781e10c6927168fc8a60929f1ea454a94bd14b519462a8859d0b6e2274896835b031606cc8ac8521115221642279415129e19448fc877b0c362ef24a7c77b0c362e92448c5510d5e16742db889d225a45642918521114221c444f864b07ea47e4448894f14e629b43d494f5235a29da4a7c6af0aa216745ea85b6906f22a43ecc859134919461da86508d5f47e41ad87d903161abc54e859b0f5223146618aa08d5f47e42a888370b36314426285bb11522164357483783161544a0a877b118a113c30d8bb08fb30d6c8fc83890b361f641fa8a6e87131ea41c447d983161b6646289a48d1b11540388551181647e4346859d0b6e22a442c933306b626945778a688d1b0d6c346936f28ba1abe54e844f17651a365528c870316166c462844f1775194687788a110e2227c32584c50aa213fc202840301c6530231ac59b0aa213fc280840508061c5c014863488a7301496d845287132fd41c48c8288b3113c5c2445580aa0e5403885510b6211543bd8c0b023e47e4357859d0b6e227c451886d11a2194403a874b02920c94a3387a92a2612f4346856b22263514044808b004644f4888809d0146437c29882ad0d0a1164272849f0d2e1f6457286d88d1b16c4a8984bd0aa216742db889f0c961d442748837075a273432a89c319ea1a3241bc77b17a21deca9995448ff715ac6a246518aa2015403884551816047c357859d0b6e2284449889d02ca44b43bd85b10ff606a40c492dd0f52544c25e88370e261e2c33f86510aa216dc45188d1271a18eca808a6a906f154441b875c8ff701542a8807108aa302c08f86af0b3a16dc44e912d1142224c0b2877b072a16c405787a92a261fec96e88370eca1d74183871305aa0b443c5804527224a5c27c82b6906f18ec32847fb897a15442ce85b7113e21b42c0912e8d5f47e43bd89c7138a309c877889d225a253caa29533064a27a2328d2d917011166057859d097a1a1422c84290b32366c6e08d7f046e377c6b2445580aa01c42a887510b62302c08f91f920be16742db889d22e23274724883709d6440403a8149064a19443b985932a5a11541f7911300760224011809d0ff61abc3e347fb8b4e10aca0746afa66654f2346cc0521461d6486b4455815e47e482f859d22020c942a885b7113a45c441b88a110e2227c43687510b621abc98384b711160ed4886871308aa0b542c080450f8e1a342708b990ff6548a5ccc04525751a363a885b10f8e0ed42ce8551111612dc2db889d22e2392464e88a110e2227c325912d214652943ac852121ae06bca9a86e7017a4de2328d1f920be16748808325029215442db889d22e2392464e889f10da047c328868d22260224045913c8d1b20dc2ce85510ea2416c3574651a3f2417c2ce9101064a052403a85510b6e22748b88e49193a228c468889f10da047c1ca85b117b643ec2b59113173200ec04480230146437c05086512a2612f4ab8465189ee14c48b88e49193a194420e8e0b0d1a479a705c4f70a6214cc8b88e49193a1bac37a867d1c151946328864d0bce1a24373867ca20315442db889d225a4ccc50550fb808e49d25edc8370aa21d44357930717b5417e617945d184d416e4458bdb0e260f343c54e498ef2277a5edc59d0b6212dc44583b50e261e2c3e3867f0dee1bd422b907b049e42ca579c6890dee5452505d2d917cd272e2b593a50305253e96c8bda91bf0c5c150859b118a0e3a35bc4b1154d140ea278725129d01c62818071036201542d881ad03b20ad6192874b0292519c3bd83752a8a1adc36088df22661af42ca819d056a253c1d68d4508e215ac273494f8bce)) (q (ReplayFast.packedGroup 6 0x2ad42b883f5149915c649d893d0f5a2a0c3bd954514e61eac55887a7156a1cdc18685510f522acc0c883790f4a1ad43a2874901b243d4553878b096215c235ad3390f49035629a84f90b1a071c2378473008e4bda067c1910ef61fb421a853109f213dc24b84990d6a03540678693004602e423951a38f522adc541919386325572476d2591499142647685088ecf12949e687671139463e92b918f25e63de28bdd44b0a1a464c236855d257d229e27a84f70b1a163c453488b8bee45ea300c6011116020403d8a908c03547457e43d38c020f4a8cdc44907f20eea8bec6f308da521a8bdc4fd198e1c16382871e89971b2423e84ca8fa71c1c07e87d2a2d73e2411e8f68a2af091c7b0515384ae3dd20edd46903b51be637c8a84a29330742578c32a27f004c0058090a267004c005808c9cf74f649fb825b048a39ea897d4f700ba492406d51298e0e0ac2892c5f9006a076a886c00b03e107ee16d81faa1a708240ed4f95a1a616fc7ca510181b24ee287cc30b26e543862ab91b0a19f0dc49ca50a382a2036482fc191038d416e0c0931b02f940be23481aa9fa70dcc92447cb8de61972087c0fd09fa1c1c08787cb0e39043607e810c9cb7396c77fc42709d13a2600f8011017539f630592be9cb715a42b284e89b0b10ec24f44a7894e50da69cc55126d534ae25f80b11a4f27742e3d3df01e907ee353881103f6171c15845b38aa218e42d991470eb904962b08125299103fe0d080fe804f014401380dd010934762f781dd0776217c4144d1b82ea0232505cf41046a3d82448ca0b1121101e28a8521080d33d6870823299ab0644a1446798cf208ca665cd1b1a3a1662650c5af1a55325e8178c938aa216ea620c16522e2160261cc55906321d82618c1d30652474a1e5cd310ac204840e993af065a472c0d283cb03022f462cb8193234d289e7e08fd304263ea20e1c1910385282e5058a270492092c7654a2794163acc12a940c9417095c12c824d1d51224650588911cfa096ca06489184a22242505cfcb1d12093c7ee49f58e760b9a47ac4cd11e91afe88480bd054e1afa4eec59d097e16e2456c8cb11aa05948c585b90b7615cc28884828ecf168c2ce93088a2f1314abc447f8a2e11fc43545838e961e922c0c489090e147c94d457d8b021e4c48089050a4a452c2be81b68b03160c2bd9129036d122e2598bd1113a33543b341b3836a06cc29085230b02160c24591b30f311c8601385eb08a2114e1ff83ba87e72c5460e84c718850ad61ad818b0aa252bc91687d1225a03bc89240b583160d6c0d9407980e20ad405a807907e6074c5d390ef08a649646a68bdf183605243a1832b0d71114e61188c118810fce0e98ba721de33d205ac4530f4e02d206bc0d70afd02d644e912d13ea114c0e988a311a222a43fc88a110e2227c32582b50b5635c450589df13ba05243a1832b0d72308c26287211896353462080b503a6153c262856d0ee218c41f9858f0a860f5cabe8ba08e431ae4611843509a21acc24d80bd144e2e8235cd1092af60a0c142830287e718c42648cca816b15b421a85ab0b621c4c39087850f1213fc35c80b50766060c69383f300de02bc94f88ac88a727d40e9889d225a0ad403892d917ca114c512c6c11339114e0388d7118990ad661890ef056a289422984b3099235343da8c929863114c15a8a25096613142648bd503a6306461a88c1186245ac3d78c3898cb0d6c64f4453856a1e9c51281d3056a114c61b8c65267a32746a68c96993b062c3ba92130b75319651281d308a630dc44e88a910b2269461ccd71187130de1b4835b1871114e51281d3056a114c99e8c3688a7030c15a8a250ada074c44e88a9225a114c3fc818b25b22ff41ad81af17ce04c41958ba10f6a312c15280f700de50c261bcae506d20d6c2858c4097a30594896958096270a849a04a25856a1e9c03c47678b7216ec2b98c9c856b01c451282b509661ea43b342b593ea01c458982b5267a3254460917518c10ad64fa8071144a16c444e912d25b230043d482b4962728943bd89f5193e074c038836506b62f943a595450d2e31949718d38944f01fc14b80f6944b27d451284b3144d289603889f503a628940c58c3719421dd48bd8bd10b36227464a8ba71b09289e03881d3144a289c5894e4986c6382e2598c9f88a62c4e44e8ae4944b0da45124a27a25a2ff42298a2586b631324fac5b1035a07643d680789093455ca4947638aaa1d8a27fc54709fd1f362a893708a9315249f547778ad64a823abc55526251a3625a92ea8c53024c0f6415d86d2062c06184b313ea1ddc9e84109878204ac9db855d24fe041c08d8cc927260572060c4370cf901e60d685b103b21ee403c40bf8782157a03cc1ad0b620764038862900f222748778b1b0f7a212203cc629035a16c40ec837d00e244b482f80791c924b1c7054079a25a16c49bf8eff1092131445088a9114646643fc88d11ae2382c96c8b29144a289c65a8cad017e030409a807d0ea601e40ae81090f9a211418f82a50c7a024c32e80f90dbe096c71c462980e2417c314889d174e396c3ab8e49103a241c64f8b2916262c941b480c309661a743464c9f8aa643942dd84b3193d396e63890e516053926724905a8c5344b40d685b103b201c43148e5a9ae3062c8b8912d0eea35c282fc1ad0b62) (q (ReplayFast.packedGroup 6 0x2962605c29705322a1a5e8c06705112ade523841114fd2ad673680dd1bc92ace2d6879d21be10fc2cc4ab18b5a341a4bcc19112f625e48884aa7814a064406d448d8286469a21fc673091a10fa54ec63b0636545a548d36f07192a0e541938f24164062541cfc31fba08ec7db4a7382920cb48d091af239614b4a714a6180f6153487f9492830315ac0be818103560694045853b17a1293608f91cb1ada0b3251cc12b2222459a476c73523921de2473c00d056d220e11082151f55213680382091fb11e7e1ec84af01864d3236ec17902d6150a0d8c4bd0b7102a60d88ab101521efc54140ff82520dc407f41b181522a0c0d887ad156d1ae60c881a527aa0cbe09480fe83630cbc55986b914e64554482918b11da02a454181cb03622a749e585510aa62ad449e8a38865f1ae45399155120220fc449873b06ce16c40548a830f3e0c1c196832f14c228e455a8b1b241a04e436e82e7149a0864106821306e2072c1558fc51c3a070c01f94f68f3f02a454182ab0d7229cc476837103960e8a36ecdbf26651ae635c814901522a0c19181d3023e472c8d791a1260a15ac1b694e08d7328e40548a830362468c54e889d29a903ce3ba818b06d22132054c6b911ce02a40798ab6815346c405487a915661dec35c8a731b86239c55885510b6e227c450886d112646641fa952f149a1c4c1bc87a50d822a9c0d88191249212c454e878b147210ac33f920721f102a63bd86b914e6370c4738ab10a5a1504299853d0e7e2ad42a885b71142224ca97871307ea29341bc879f036206443c588830d6a02a433780d9087d1ae635c8ab315221ea455b46b98d72227460586dd156d302e3bd913921460d5c2c1869718162ad435c88a311a2239c55886c1154e12c48d65139981647a455a50a3a93a1ae2605ca910f4e2ada548c6b9113a1b761ae8dc311ce35c436e8a4c8d73370c4738ab10b7216dc2a885530a9e2ad451c8a910e860cac0a487b51566302c25e86b91539370e4738ab11b7f16746df4dc1a63a0e32473c8e7149a16c40d88a9d08221edc55a4dbf83622a72473cdbf11ce2a426dfc7b7156a1eec55981cd22c6158c9fd8a9d0b822a9c25087ab156e4eec34e89031aeb2344ab248e78f6e2ad48d28a730f762acc18687372356239c8b893bb0f562ada4e9c3792491253e2b385c0927b051449dc11f0662460239ecc4111391b7655885b3156a1dd40d880f3153a1ed455984bd0b721cf444e45b38aa249c49dd457190a2253c46291710a264a62079cab103622a742ce8a7301e628e42a9845999ce16da079ca7301e6072447640f383622a742ce933301e629320d8c571156e06c4559845915060a742d98ab50dba28e446ac31929691b762b88ab70b662ad439a81b115661164541829d127a24ec0ea856722c6170454884a1099e18e4553869d11aa1b7249ec35706c646ca49dc4590ae206c42d98ab715662a0c55a8ab106ba4dbc66148d5a466232a2d9c459150616cc51c88d514e60c2c2b88ab706c206c435b8ab291ab16cc3db8a3903622acc22c8a83053a15c455b8ab10aa623545268363026a231c1c7831514c1235622c8571156e06c45598a830eea0d7466188510e7b45c48ee87948dc30dcc85146b7a3c645522d9c72b066215b42b88ab703622acc22c8a830b661e2c3b9859706ba1adc3b887330f26274c48346b7823e37040d445b38f6e15b40d88ab308b22a0c14e8571156e24f449d867f0f0e16cc87a84f70e7a1dc43888631055e1adc0e48a4d06c64ae235bc7b7156215c455b81b11566116454188d5149a0d8c35b81a7031247fa35bc93d127602e435b858b0326067c8d391808d6f119423586e10fda1ada46ac5af03224b022d9cab10ada1d043b886310c9e2a442a784c30dbe23548c594c488b344e42d981b1156615c455b84590f7e2ac40e9893d12761cd408f92c5034a06ac5268597032a064c05c87790f16008c48089030cfe1ddc44988d1152246a426183071aea05f434b869d00ba15fc5534cf986e249222d9c45903a636dc38984590f7e2ac40e981b1156615c455b893d127602e46df858b0b2e06440c9819f2222469c526877706d22a442d98cf9156936fe22c81d322d11d760a38089221d16ce2a887350c7216cc9d5875c8dc31fb42cc8aa71b7e1b8434e8dc288b328e422c8571156e0d9c1b4916088b315c455b8459156a15643ba91a325162024482914b258629341b792c514e6041c0afc1390626057a22cc1b1156615c455b87c51562154c8f58a910eea468c44e85bb09622a9cabd91090d2e1e54482845901b229328f5c1b1156615c455b94c5113a468e8b88d7122aa4586526836f14e544e63dc8ab483c30c2c8af41b183c215c43de87b50f762ad455881b1149a07248d18a38a1fb44e48aa41e18d2215c455b81e10f161dcc2cb87bd0f6a2a0c55a835d06aa0bf48b48a3885fb1cd418c916083c31c4c8f581a5020e1eec5588571156e1ed43de8ab515061cd48b48a39063243f461c82fd149a0784098835721d947ae2b88ab703221ed43de8a4d156a2a0c98c91e9862e29828eec69d06e6428c5534c9d993a474e6b8889ca367492452645718ae21eb454145718ae246c63d38ab48ae315c43d58ab08ae315c43588ab30d822a9c34b84b1115a46b695b8a608ae31dec3d68a832a8a29cc3d587a71562) (ReplayFast.packedGroup 6 0x2dae7cf83ff1f3129865308f6904863e22530c25b22ad282e5058a6115ce093c5a1c2391ec12b9e73882371cd529865058f5b1cda090c7b74a0b94c22b9c851823714152c365ee811295cf29847ad8f3b04923d8253bc6950efe437a530ca61008a02ec4dc8d0b1a1a2712530c045017626e453082371a22343c4e24a619a2a345c4e2c78721bd26e64dc89c51ed208dc7c449c584a208ec7b049b99eb63dd41228f6e91d713f401b87d28d070a8434140f181e22dac552829b0b4e26e43e88b0c8b4f23ac64689bb191e2a9414d80f116d6169c4e280c318fe4fec62c8639098e0d6c0c583550fa2269440d8b0d10a6146429085230ace1d5a4e2caa5053603c4a558b6a91d726ec3a8837d11d526ee552829b01e22dac3dd8c8d0aa20d6c0c594ab134a505405e885718fe462c3598ba723c231624dcc07103aa3232203c07d0632131c31c838f10a621c48cc840721c103c60808b0d154a15641be89b9039a323407885bb21ca2e9c2598c8f18b2441463f49b9a5662fec0808b0d154a06442ac831906b2069408390f92332214c9f847a1a5ee1e82078c9bb17f6227489680f1137126ee4548859185e0d644d249b9937630ba078c8a1233226e40838c2f11521fe40c8815106e6071c05e8bbb054201ec99480f0937330bc18c89b902b526ee04a8b6a937301ec5dd494f86c6271243ec1d5129d160640e890710322204061869d0b01205647f88150eea14748ac442f90fa205421748fba4be023c01d81a2901f04bc8f847c5a4ce150a39ec73d26791df63fc8859071e03dc183806f221d1d4e2cd85b28ceb53cc1c746258b5e4acca92443f8392051406c911887671df494e4181899e11c20a7c56d0662060a067c5c70b7102ce05f80b30f5630340678b4323f2298460340cf817e274c059c0bf0f5602cc05f873f182206045f18c0d019e2d0c0c88ae714ee0c642ac87450e921dec39985410a5a26e44dd91d1180e43bc45088930ec21c4c3c5867521ea071c5fb829b017a34aa067c18117c62b9c53b80b3017e1cfc608831905360d6c1aa83872286025205fcc13017e23ec5a140bf816615044dc89bb032202fc60681cd22320694094811925ed02fe60980b30e6606045f180cf1822053c1d9835d0eea1e4c482918b21de45d460380bf17dd0ece5fb859d0b7222748b88bf714ee064405987330a821dd43c98357038e02f47cb8d2a829f29dc26284bf101e2fbc9ab8bf6819f304c3a880cf0302325c5f140cf819e203c53b40cf8942064405980cf17ee12fc53b40cf8a7a14cc92d87ed0c4a1df43a740b383022f8c53b829b03022f8c73a8c1122c22b9c18c87c5181a15445c68b430322460444e889f114222a40b2864b233221643fc838f06ae468c603859b0ea62fbc87d877b0f4a1a5c05980bd019e03d407b80af00de06a40838cf126ca1404290863107661224210849117fd033e5c68b430f8a30344dc89bb094212fc06740b38ef6301c0c08be31cea30448b08ae706321f146068b8d168606442d781c721ee14bc09885350a7e053c9e1923f020e01bc0d4843f21be02e405950fb83022f8c73a8c1122c22b9c18c94b5182510fe3bd87a50b32437c87d843f083d1d4e3a9851702624aaa8d1d18111521fe43e28c0d22c22b9c5c68b4303224a4494280af17de3bf603e8efca3031f1460690ef174e301c9428beea2c32e340808b42819f203c0678bf6a2bf051487f826d249144e60e4893c9ceb142c60391391152216473a51398f8a43bc6064e7594ee06045f187a71ce93e5e53b818105362f8a73acc131bd70d744d24b8d8f8a303447d8c130f4e30445308c07030229dc5f182b523f22b9a530c18114ee2f8c51ccbd521dd23ee3e281810f1a1f1c3e28c0d0a16517460347c583022f8c3e2872b18221eac609835d2776241c42c89a514ed22be09a831911f51f163d58c130b6206045f187c50b2e06443c58b430f6e30449dd8411120a2fdc8a592c315ce07544a7846b1b6d1f163d58c1303022f8c1ae86b915ce1f140e68a771686062c09a829b06aa206a3e2d295180e1ae4573854d03022f8c4dc89bb034e06943db8043023230449dd8319120a45c48a592c316864bdc88c813122d91ae60ea91688cb34664aa345098b6e554c454440f826a0c5453041818cb2060457383cb168604d43dc924d18210f2e1b881cb137226ec35c4181937226ec1e58bf70302303420788af168506062848c0707962fdc0c08bef076a16c42748a77097e074c7cb9307016239d20c0c11f137226ec0e9832d030114261e58bf714ee074c4dc89bb024215845c6936d1686103c2d884bf0a121ddc51c450994ee2fbc274850900fe37aa1e5c9b913761f141e5913918190f2e46085a9079544e63e2812126da2d0c4608bef14ee26e44dd854f098a16ec44e8d71182616b41e547c5980e33e45a187bf181a43bc44e8d710cb31eb4609440f981a1f142088c10830b150c20781848c3f07a40f282fa88a717bc22945378a6e14ac29f85310c3e103c32c50ff83924462820c1f92842190a3cbc7350f2d384e82083ff1c25428e7ad8f6f047a3cf27e2c071082138761e0846e9bcb0de406c87a50b26165c24f853f038d370e91889de8b8744d433885c30465229631d88a494e7074c5394dbf861a457a683c29b128d30ee2088c48973b30ec6058b9d053e)))) (q (q (ReplayFast.packedGroup 6 0x27ca49ec0550f4e0d6c04a912d103a2274483850b0f6e24f44c08a1f21de285a4c0c7750d3a1e5249ec095225a227428587b71fda24f44b0d0ef0b76194c508493d933e0c54a5d4939943e285c99d89be918b0eb42af8a16900f0eb42af8a0e8e1f062c99d4565875a0ec42374505862a141202ac565141a01543d38a0880ab159450688070e1e258402a93991391159638789610aca260409a88c5249a2822462c7b71189159646285650f6e28222b2c70f12c201544e488c5127226cc18581390aca15640e6819122d924e68d288c48acb231402a89c922e235c44c0877506ba4eec8aa8793141226cc39985650cd1231602a89c90e1e258450288c5141a24f4501859b0b66282499989810eea0d74877889d22e21e4c3999155136619a42b489e30a3a22848cc8939062a266249cc70f12c2438449c493d80aa27244628a0d06ba1dd43878961075a157c50482fd86aa0bf2462cd2f0f4e282450289810e1e258402a89c9056a24e2403cd2f13011c3e38789b3118a2604403925914191c3e38791cf14092316403870f140a159c2d481d1028a522c46289b30e861892462c8070e1e28140e88567028a16a416b893d2a49201e38787ab14091c3e02a89c9075a34c4501859b0e1e28244038a0d0b5a34bc3bd89810ffa06241ad8939118a113c4cc4807875a34c4501859b0202201a437c2c31a251c3e2b683ad1a62280c2cd85470e1e4cf444e912d10de28344fa89810b5e49246508d1306ae1dcc9ba89b293eb15b41d68d3114061c3c99e889d225a21bc6b88a0c90df01544e484f5075e16b46978ab10ef61ff44c089b3031243c202ac0550f7e281202ac86f13661ee450487ad141a4d8445e89810b36280c02a8cd490df21bc4b087b914120dbc4c08135249a1eb4506486f8f7e28148fc87ad140628342cd836f100f4ccc4c0470f8ca6281c26489388d37301c38746818e8619a62d781512915015602a81cb130118ce2a7922a869317b41ff8c7e80b74a3448088930a965554275883f120623fc3ba85a502720c4c879870b13ea0b8c29287170e2a18cc02d81f9105220b44378681100e10c434d86690692216a346c68d2401372e06f8dca867b378c6f3833d1bd13dde3ba928b22e64f4a6fed1fb1bf93dae6f982111f553d9e258869d0e793d8e31c92188aaf04e42ab465986c204e487093ef1011155e03e8557061619640b14f5f854e0d8432891e49ebb0c4ca5a4f5787b212b434e93c125253d4606c92ee9e33082483047258b32117c94b43b38e4a0eca3cbc735063246ec3cb4f17824246d42b081c9032246f48a84e758e9655b2735cd71244934ae25a8d2a8ca345c40b2869d096a1942695c363036516060a290fe83671a742c080c3036506d609a80c306c616040da4d17a38e1e52688c7170e2a49e2686c3710385331e09f8524991f3d5c1118f3888a700b42294c8d9ffe087c7fa4c2f9106380a609c11f10e530467f78ff7067a3fca5ffc04303492f7603794ae91c301ec0c5918891b7041c87c462f8c5e50f245dc5ef07ee1b341dd95870c81222e2349184902316643bd9114800b0564014808680070014001824517fe19fc38791371f051c762a182f12a551c66309864517ba22ca231c04708c64a5a383c1df013601443e4410f8be6043a088c2190221172e01d809d28be09c4608957b0175044630b83ff005a17cc68e81dd0d0a508a002c67f17fe1c3c53080450006091411d8f6f293635b47c38f8d000a3c642e58f7905723ddc07e8f79006e13f42f9839d0e0e31fc08888628e0f0fdc7c286ff0559172e7c684fd0eb21c0c1f783ff0b9637a2381c0371115199645d86408b973e343ac80910126017c030893b236a3d5410b8bc8800b09146b68f8d29363e1c16282bf1ef23ddc00283ef07fe37a408f8092800b1d64122823b1ede17cc00285cb0d8a0ab41cb83431f01172e3248641042e184c7aa826b1f15001638385f3074e19940ef88b30b960d0c3098f8104de3e2a001cbff0cfe3cec60983ef185e3d8c0018f5f14c21c741628f16800719fc5ff8f3b18260fbc6178f630be632347b58a61008a526c0f88f670b9a1d6438e8f17057e3d74383871911b62384353881110ca00147a887030776000c01691291bc60b5ca3847038cfe2ffc79d8c1307de30bc7b185f3191a3dac530949b1ece1d64022871d1e2e0afc7ae87070e321c0c45c84410d0a192411680bb1bc6047c899471da9363d9c01b871c991b18340f8804514c131fe01b8cc6985f2ffc89b8f3a83f703f40fd4c1397fe3cec33f8c131ece526c5304c139826378c5ff8f3b226e3d8c61783ff18fe0b2c7b582c51ebe08b43ac8bad0f721ed41564c7f9826378c5ff8f3b226e3d8c1ff802d0cfe3c5c530871da26e3d8c2f98d6d1ed613f466388630e061c7c38e87590e0e3d7c15c8f5c985f3d6c1288f6098272ffc79d803f0cfe514c306860f1ed63d8c530913f012602ec0aa811f08823c5c586c3bf006e13f4586416d80be05b40464c1184da44ba606c20d0c2e015ca1248678c2e015c82047eb90ce1fac0434a6194c239c473582451ced1c3e79d8f4b048a3d021e8c04707a2470c3874c07a2d62ffe12b950a97df2fbc5fb4bfb889603ac5464bf797ee3cec12a8f6097ef090c11f8f4097df29843048fb117c701240f84bdd8d4e07725c6c12d25a5) (ReplayFast.packedGroup 6 0xf6402d80bf075a004400c84e101220b0c9dd815d124218fc319840301020ed4329891482bb0f64a7c91ef134e25cc0f689d302ba2562161c94d134601fc0f642bb826e02a2144c15120bd056e02a81330956016c05f815b13fe325c3d489ba82b7016c6a18d190d220b0c0ad87a91a32350c2ef801f046600442e980190dd61bfc3c28ca10ffa036c0cf828d05160dec17982eb100d056e2ef801f0466016c05f83ad0022006437586ff0df6056c0d0812d023e023c2b78289067a000c5b542898bc613d401083af056e0aec17a918e82b7177c00f82330022178c01085d302b60adc14482e91a950a2600f801905120a2c1b980da82b700442e98ae2826f04b42864133817e287402a805b128204dc0ad8941017e2874099898506b6113c4cf4133943a04cc1ae8fd3136e0c349f84137943a04dc0adc85310e247bc4cf4137943a259418c93f106ba1ea450f413393a6287a085c08d083d016e346892d017e276c02a873d13a212cc46289df00b6042c202889d22e24a341ab924882171cd43ba8551125a12cc4c9890d075a0e9400883af00322574046831b00f6324c44e88a122e2224c43891990f221d843b291ef21d2056c350869f0c6218dc4e18519026e04cc0f6842309b615744e389cd0ece1c54085818f241d2316697868c8e7b1eac49687bb00b51a364968993017e276c02a897b01861a344e887ab2a92277a346c0c30d1a257427a83af0966327c202836906ca22844ef89ab10e22ac48f7856b13851a362ac831b11c11a062ae9246880b0eb499e8d311399016e02a89d9096a02fc4ed89df0eea1a7494989052316016c64989d080b7276402a80bf13b6277c34e8775252624044388903110223440e789c3120a452c25a84050a42016c0c58369018606da02dc055017e276c4ef869d0eea4a4c48088711206220446881cf1386004400c897b12f2073465092b322c626ac02d89c6880b43ac24489c70186458c0e6897a839f12d42aa863907b21a3202dc3670e6a12d448683ad074a528425380bd037e1e140a28d9712ba016c4e6415d80fa01ec4ca40bf8f4e1ee446281cf017e25742a9840500aa12cc3db873d075a004400c855f0e5627342cd933d02ba22744bd917122aa26ac19386810ad2023c4e1807d139238121e5c36f0795231605f87b70f72274239ec7b913bd10be0c59326880b101421787398f5a2552202c42f017e1012217c0bf125a1f0c217873912360dc40e581c3017a01544a384b10d3a1cf4437c50b01511ce63db8940885f10bc3db894106d2062c2a9922d225a207444e890700aa260439c442f839e2452199cd491cf5073e21783330042178c0e782d7056e00442e9811f100f07c416647dd840a0a423d8c9471436327c4c4442f839e1edc05f8055075a274449684b3085e25ec0a28dc30eea1cec1b38d31139a151c6c7445588aa4552217c9d109660d9464f41cf8ada1edc05f805509ea0ebc00f8019039e274449689ab02922ac468986811b8651dc4bd80db0eea33ac2178079138d143e25984b11529073e3e181ce885f167421584b30b46062c061842f25be143c43541cf8f6e073c40389b6839f0ccc2b680550022008400f80190fba201c0598991124a12d4152886f12ea1ec40e7814525c207144df806f017a1a74620954290df327c1b487b1137d201e1ca8d128fbb0d5c02a80110042007c00c836d0166249425a8c9f06e225d2202c7a713bd02fe3db8405017e259440387dd10de1e9c8094807880a02fc89c87b712c91f7602a8405130a02fc4ab87c11312006400f8011004216a4689897506b20df42ef85db10fa1eac250898d0d860dec34e8f94880b01543ee83ad080a157c4c190ef113a45c43da89890f2a1e9c4c6479586ba2602202c35b00aa1e542028807246204c48ac912d113a2b9487783ad0ca734c4054440586b6015464e93330962194c2cd8404900f062c1ad85b1075a157c43789388f2b02fc3ee895706b61e5464e87a712e11f763d380bf00aa0eb42af913912e2258c1ae8795267a22748b889810f6a25b23cac0550962194c4b64405875a157c50840bf918a0d7449e8055075a157c05f89830f6e2614877889d22e226043da8988817f0eb42af88c506ba01543db8fed017e241c45491551302101439c89b713d615a43404739875a157c4b04405875a157c3db8fed00aa101425585ba880b0fbc3db8055136e26cc2578940817f1f7442c88c506ba02fc40384050a3b2694498440580aa0d7425589b306ba1dd41d6855f0f6e3fb425585bb113a45c43c987390f2a1a7c350851d13024554450887107b21d441d2890b13c618cc0b184050bde0c5493d49e380fa24924d9c7b702aa004400c8373011e278c040807d1241201e46280bf075a157c02a87b71fda0d740aa85a30022006440389eb09d60f644cc89b713660dcc4a0808f095e278e71f89c98f6a139a4d9c7b70102267a4ccc1392642455205fc859075a157c3db8fed06ba15a434080bf136e0c2c79640bf875a157c1ae80550f4e1ed405f8905231643bc2dd84b1142102fe8aa8981017d231649e87a7131a23143db8a1f21de22a442c87f91332288c32989b3134a25524d9c19106ae0d644df81510d0225540e38569017a27cc58989a693331e9c3db8a1f0322330c1ab8359137e05443408955038e15a415380bd0a2e)) (q (ReplayFast.packedGroup 6 0x25b410084b1192d042e09880f700b6015427a83af0266042c0da856b15620eb4698833d01521d4c4aa433d8aa212cc2dd8c971152269c14d8859089e05741ad898c836b015402d8131021606d448a84b3192e319410041b580aa016c07b81310266042c19e81510632154436283ef0b460eb41d283b10f52236465081b50ee6255448789bb096610ac2ce9323113a227c4508165112646641b9905f017a121c24285210a3e0f6c1ee847f19e2391c8748765187206340c780290bda49aa19ec05b02624e64085805b0262015448d84b3192e1ea44c641b5992e16cc252859b250a27e2085c13100b606d407b810b12ca0c643d4955d143d0bb607b82ed0aba283c02d896512822614207899e85db016c4b2894102620c6402a801f0032557450f85ad0e9619a4a45898503b2036c1ad80c31dce0bb477541b5826604c407b805b09ea0ebc2b594111562267c4a08a1f062e235a099c13101ee016c05f8055026606d42b59411136e273c4cf894105420b9c4f3898485cf16bc0a2924906f254920dac10b136e25941a685a3075a0ec446c89fb085604e41ac8737082226146978ca1143e1dcc9dd91cd11fe240441f928505c6283c19f885a826704c407b805b00aa0044010801f003215440da813312b60b9c2dd8c97113a26fc89680951a5e25d2173c4b312490b0e1ac830d0e6e15442d183a50b76325c44e88a1115244b441d88932332216496c952f0eca0e2c2f68201027213c487c82e505ce0b8c014861706820cfc3e98d1109d6166c218884e8403255c6978970839f15748c641338d0204ca0dac13101ee016c02a83ad1a6206d4099c13310ae462c8778c93096602a2099c3590266266c34180a882670c341ac838f0b3604cc2d9829b12aa34bc48d41b5875a34c40088021003e00644da8991124a166c25982a10b7222a442c815d089e0d6c4ba410b875a00441d780190ac61374085415b8ad62ac2098c0bf00b604c450e80f70d02284c87788a910b2056c514835d134a25320adc0bf00b604c450e805501ee06d44b78681142643bc44e912d012a056a0dac681142628742cd85471346253415084b30b6a22a4259815d0902262a0aec191028a49240e481bf06ae02f43be415b9a5e262a099c3590e1d04c605f805500b603dc098896f28221eac4a68a2114520574695898a8263016c05f87bb129a015451084b5054e1eac514835d036a19444c58851039a0e3c959830b137903de02d80bf00aa04cc07b813102b6073c50e89f10a9e393c4b794c5113a44b48b880950f2a262c6978a28839f04c4727805b026603dc0988201039d080e4c2841113f5080602a80bf02b6154425885bb00aa02fc0ad889d114244b48b88893277608044af89710406148c8d4831712b1080e8ac8d2f12ad080618c809504020b0c4bf415b93da288450d85550956393c4b68c970b76288c44e912d012a34bc4c4413181ee04cc10193e309be016c09880bf0caa0eb40ad89ed142227f41da90d70c7e26820adc0f70266080c9f184df00b604c43e680bf0caa01543e3877b067a1a5c1a789eb02b634bc4bf434f875a18e486b834f080a4f2c1da88a11126551420189b4880b0044010801f00321aac99e9545114226c444984038e6e0c348d4433d817e4f8c26f87cd0caa01541d680110042007c00c833d0c72435c1a784030d564cf445188d1256e265a201d3cb25c62b5a1a7d509141d0cf69f189eb13ca278499e8d751145080e09980f7017e1f1c02a805b01ee04cc09887cd040634bc507898306b6062ca0a80a88407016c09980f70262015410189eb13da12c419e815b12fd0cf699e889d22e24eec161cd2f13e5080e07b8133017e073c2cd82c304050ba66978a22858734bc3e3420380b604cc07b813100aa073c25587cd0b6a22a442c83ad0762139c237867f04060d6c66187b0840726241a7891a839f03dc05f81330caa36443e38d2f0b5a1dec4c287fd27c2015400c8941154e139c0618f10826302fc02a8a1d1442284c258933d113a22a48b888590f2a28a46978aeb131503de099805b0f5603dc10181cf039a02fc02a89f114520f6425687950d3a240448191991102122405e9119256625340ae8131137a25bc18590e0839f080c0e680bf00aa4acc0ae82c306ba4eec34e8901120621c444088d105d224540e7895e85d31a7418c8797135e3d7c49842c393e625544df8971054e0d64203415d839a0572101c0bf13da288451187350aaa01541ec81cd2566251c059830d0cb225b40aec56702b903de3d5813300b602fc02a80f71312288451193bb120a452c5fe894681ef1eac02d80bf00aa03dc4f88a2913160f6425687950d3a240c44084890186253207bc7ab00b6015407b897f131a4eec34e8901120621c444088d1039e246a07bc05b0bbe04cc2ed87ab0d8602fc32a80550406155431c82c3063203dc8398954858718e402a801f0032036c16189711b562452161c63903aa3e84777869d01862552101c9f32776240c482888122964b0c4af887d1262128410140f7812a20643fb813503160d6c257807d01861e7ca5788d301ee1b3c51041338f7604ca0aec1450c4904ce02d80bf00aa04cc4f889eb02b625fc69789f306ba4eec48388590a39056e2a8835b0316505449841338266056c02a854f264622740b288a110e245c421584410956) (q (ReplayFast.packedGroup 6 0x11a46b494ed079e185c6b983ef0eb2191a321c4f307aa35ac02386170da6191432183ef0eb24c046b946538ca633fa01ac03509e617ec2fa8d631ad60f5432accd704aa356a01ad0d3006a00c467f8cd70ca7068468541f39ab6357c29983070a6a07cc18184f709f20adc19b8d548c6f00ec27a84f9013a45fa319c6251a820914694462584ae08f46b545db8a4e5342256c0e5089212b22dac619288a16cea5686a48b4f20b43f880ca8ae3112c52e456f8ade15c42d3825104763a522d3ce9f046e3b2a2b8c56f04a608e412790388adf15bc2b88e91048a3aa22b8c25b048e40622b7ceb32046090c836454f93ba2e9c6284523862e0c345954521898a132462a451d89e6166228ccc1d184201c45a444df89be130425e8a9289bf2a342648c5289bb0fe45fd44938b5614c4249859881e3448407844cb8b7e13a2257c013003a007c04e913c895b103c1fc8861110e132a244c7c70ed61e2a240ceb71d590ef61ff83bc88ff0d8c2b8444f805a3472219c35b1939057e2ac815e886317dc475442f852a302a207c5f323350ed600f83b4880b02b433d44039d3601521edc13924a10ed600e932e874b153ca624389825a536a1a7c4bf1a4d0d36153881b071a14541c44341854e3e3c1c7857710ae462c1e3433f82b2021a19ec04707aa11b49d9932485db0bb419e8dff0452089c703433d85da38047fa822b1ffd0bb6176833d0422084c717433d85da386410c906085db083c10b82151c45086e10d82ed144e083c10b8fc884370cf4646821b04463fe219ecfa91f4e08a47d642ed840e083478c42e9894a2aaa173c56b011605fa172c5d1246d0b0e3608de4837b0de436080d91bca1e6c35a41b390fe24047ab413b894a1674289851f0b6a4b8c8754133862a04ea098c229044637c2085c569084503de0598a2322de276205fc89d174d016e27e8f3480ab02fc02d810b0266288402a898b058628744a6813101ee25ba098c7ad1452439444e917122aa0dbc4de4055817e042c02d80550f7e287202ac0bf021604cc5108055096204c4514836903662532085c133037a042c02d82e512da04d492687ad14450b9602a82e50962042c0de805b192622746b882e70f5a25c2173c4b1192622746b8912d085e1ce2172c2c3021606f44b2813500b649343d68a1e85871efc02d41bd80b606f4100c36d14e506f601085e3056e0cb408f8a4d05a1042e099810a82b740d480f82491f7504ce3de805a8217016c3df805b00aa042c4c28989096225cc099895719260c6c31d85511142224c3b287350f5a2632099c4b10aa20eb400884f500420ebc00f80191a62260c99e88a11146224c43888d12aaa25d448d88a523de1a744bf815b131904c63d6805a821703dc697805b075a0dbc05f85af021654942e985db0cae0064008808d274a139c9ea8ca1040a177c36183b1026206f4a28878708dd04c602d81cb1a19042e02d81cb279d03de67c805b8266042c09880f700b6015410082e5058606b41ad80c3016a207448393bb05ce0bb43fd8a1e85cf030c05a881d120e4eec1d683af0ac60b9c0ea82e912da52bc03785bf083d0ba606180b5103a241c9dd82a70fa21eac4b842e7a2c610443d585a685870b94100810b026203dc02d82c30ac60b9c9598989054e1eac4c694b5063246844ab42e785860b94085813100b607340ea898912ae0a9c18c94b506790b0e17282010266042c098805b1436261415392b30392259418c94b505850b961008133026203dc02d82e51282469448d42e5875a0ebc20889410ac624d48b184d903aa107c5ee8914840304cc085813100b6015410082e51282249492c87ab12a90b9606180b5103a241c9dd8b8714361eac51142018266042c09880f700b602fc0088021003e006410080b312ea26dc2b182e7124a256c1538319296a0b92100c133021604c407b805b017e0c341008989143606442b181cd05ce25b42ac813922da45c49dd82e8840302fc02d80f70262042c099820106b20c3402a8f5f02ba214c8cc833f0586158c0e682e7194234bc4b88db10ab2236a19fc985067b1eac4c64201928e246c100885122e24eec6978954858734bc50f420186b2330a0aec2a7071d04ce085813101ee016c05f80550022008400f80190aa2057419f81330ad60b9c2dd889d11522164100833d131225d448d82a7061a0e3a100d12d06b64b645de892482670cfc2a885bb113a44b4099809525b2256a099c5510b7622a442c8c9707de0804099831905ca0d64341838f054e0b0a172c0110042007c00c834c84030fbc44e9171277608043408340840322748b893bb074a0044010801f00320804172834d92ea34bc4df42e58632166c27588a910b222848cc8893113a20ec2a885a30e6e0d64385813909e243e44479179071e0b94171822b07ba490421988f68683260c6978a16867b0044010801f00320d5c1ac924912e90576085813101ee016c02a833d0ad635142a8833f0b76325c4548a2312aa0a9c0ae8c6513190cf6098805b0216015419f8c97067a08046328914867b04c42a8805b00aa042c19f85bb113a44b464b8319012a0cf219fc4b30962251a19ec10b067a0ba61748988867b04c42a8805b00aa12c42dd88a910b20cfc19e891a867f04c42a8805b00aa12c42dd88a910b234bc4aa833d854e06d61aa83908267) (ReplayFast.packedGroup 6 0x320a078c0a90f56321c0788b090f7e309c45282a71eba2fd2078c7ab190e1efc61382b5114a2d945fa81d106c21edc3dd8c8519060c3405482a70ca24fec62885550c7203c2328cc8301520c347af8c7686830a9c5ed41e18152078464382b516ca06444e981bd161231dc1a08c8109661e9c3d48c8519060c64649854f854e47b21a0c8db03c30ad45b2835d0eea02a42a78c7703c22fd44528c810966325c642834103922c242a985bb113a1ed43288c8286831dd40f0834117e9153e3ba82b516ca07843708bf483c30ad45b28dbf03c2321489c8b0886830ad49598b64856b0d0464087b3190e0d8c15a8c8306aa062c1a680a8856b1f045fa834119021ecc64387b5190a0ad40388b09234202a42b58d71113a153a3e0c34119021ecc6439361190a1ed43d98c8722ca21441b18c8323fa2eca3d9c7a7190a1ea464194bd17650d061a08c830f661f0464247b38682320c46287b3190d0d063db8c850682235c58443418f6e32144628c870682473c5fa48db8f56321a1a0c0a90f5632041a087a719090d061af830d06821ea464148c5918a2c2405491cf17ea0a6c186923491af02a4469c2a70fa10ad615a87bb19010ad615a80a8914b229405448c5a3aa2eca452d1a516ca0a6c45248a78f6e3212452c7b7190a22bc8e78b08911745bc1859228910f221c4458fdb04b63a1a445c25704b23b22443cedb1fd6095486145798af24af2440d21d1be521fe1068ffc90e312dc8ba48619cc63cd41238f20837f05440df48238e6e34e240cc819104609241258ece9047500483848199fbe3f341278e8a82b7056c411823d1031208e4118fd890b7014c30b93a0904f386c11e8e0c904b419c75682432039208e0ad82371f8d206681a823520d11ff63fe8807900e08f41248f5a900f3cf411b8f3a8ffb3d043fdcf61046a3dba3f4c3af0762125c02a47d395061f4c3f4823704a23efa3f4cfcb048a3eca3e9ca83271e095ca4f47cd8f9a1f4c75382511d811f4e12d824f20c51f3682c8ebd04a6425a3d8cec31d56092474143d385be0f4a3cfc2df10051aa635980550d51168e2d195388f374e243cd8ecf047240f23cdc24f046e3a8a3ccc7991af633841218d528f331e646ae824f19b11e6611c823719c9066697b81988f2f000c7b447958292060c29682fe8efb19e42cc4767852603bc07186d88e7b3e7c7cc83f71f391ce639c8c8f1ea51ce639c8f7d04123d2239cc20d042e3cfa2e3c4c90b8e4392387d40717991bce166942b034a0054a2646e98dd2299425e8a5c8dd3132425f8bb6830f125c24c8697017a061c3cc43dba3320f6c083815e8da70a6c14a8a668d570c3434c87648d4b19a4895831506122ba2346d289038d1a0634984748cf705441b992f88be717cc01983ba8cd319a4568912b15b519a63348b8106262e7a334c30b22562e3a32cc6ed0f49020e041882728a9195e2e6948c8cab180c32b465380a6077420080291c85191e58d93830a8e153459046439c0640241128faa8c6f05d404946259a06371c27e8dbc8c03094c6d245fb842650e21e6c31f108e20aa020c4f30a62149ca8d83cd00821092227c6130bda08a43ac88dc87a718644014031807e346a015cd5b0062354422783d30056529c694444f84a235aa1e9c0311aa2356c1278cd6806300ac694859100620b2c0f9cd6d035100c61e98d7303e600ac69480491ae632ec29885330a4e44dc16281f11ac6355c3018d690ee2108c3ac822d006107ce0158d290b2207cc6b4949b035107ce67f802b1a5207cc6ab91371ac613f41e98cbb005214c429a85270c620ffc211844f02aa05fc1cd85fb19ae529c6b582b9021e35522fdc4f30b1a02bc2fd8c5108e2334423a45fb816202a2227c5310a4e0f4c3188423197613cc30041f387a633fc29a8527060e060c1e98cbb02b200ac69481e30b1e163427985310a6644dc6b184fd15aa08541168d471ad2180c134862304d651f40f98d6f093e2c7458c869d161d0f4e0158d2903c6163427985330a4e0f4c6ab844f0c6e335c2fd8cff28a6524489b86090c1a35a43b88d6308ea35ac6b9875909fa114464245fb889e017493e8d0a889f00ac694858f089e0b2c2fccd5928a5113e67f8cef07a6355c0158d290b22163427985310a6614d42939453292244dc3068d691ac635cc3b884fd0eb22f2410b8d4704d6127c1338c95038e02a40618b7687a700ac69482c71ae60b1467f91370572358c2188d54879f0104a8d41f38de61ba4453402b805607cc38983d30b1e1e2c37b82ac867f0ffc227402b87a600ac19f8d5683e735cc3c481f2867f0e6c68541f38c4a356a025c591035100ae6ad83cf00560e84685402b9ab600ac6a382671abe0dfc2c8858f0a6a09a40e38cef0a621634135849f1ade14cca3e804b165a2d345aa82230d3a35a437e8b50809730dc1b48cfc806b0144071808480630ffc5d6402b83e60824279803510461fa401585fb0bea17e42f88d631ad635cc6b483d52826335c65d803100a60cfc042808307de05640258cfe805707cc015826d07a70f3c6ad402b9ab600ac1e7c2491aa100ae10480350056358c01c8cef03b635bc13781f2805700ac32a433f81ba03a4677826d1aa100ae412889710461fa410484f3008e0f3c6b286431ad2504c1e98cbb07de00ac029833f0ca50f3e02384f31116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41a2251cc1d094630ca613d57b01b5303e5329435098a18d45d54c0d97ee39c2596c0b722ba4bb255acb2d156a3fda5cac4bf1729302e0d4819103b12b46568906b20b208b470d4c0782ea4d1a562cac51f86386c112906a964318645908e1a95c7106c01f94de93632b8c4d84bfd9e1608ec77c42df85be4d125fdc07d1bd12c865909068944f289c7b74bf5a06a4fd476348e580be2392596cab5165a3f0a2bfc4e70afe13a20f0c5e3076223ac0f04beb8076537a5eec2091ea92136426909297b740a484b82411f9d137e26384de9107220c6178ffc91072f6c10588831f9d2f6e6f982091c5101ae21a806a97832f0485a84011c692f061fb83f91c712e1e5c390c2977f37cc71d82411c212d365a690bc977b40c47eb8241215d2ece162839b03552dce0d089b28c872dcc32142599e16396412c8ef2975b09647614b879fb6090481b4b7396e6083410c8df296e73f6c71c820b20112dae85e8fd904b23b1a4c4c20b13112d966cd86e51f092d3681a82411fb12cb61058e1a936326c47544b2181ca3bea58ec17702d2150a572caeb15c92a0e0f18a82963707644d94b13986e2d323e2c5af0f892c3e933911896133d047748f870be23d5257cd267038d2bc657886e495d703bc0748ec68c33186471b80e71bb9289e5138ee8870b00fc1c2471b82a60c02032c0db00ca1c6a574cd0713b10e261c4907695cb374c07681ba95c72b8c6e980df1bb92b8e07180e91cb1019603280da95bb03bc7c24ad79486298c0388a6695ab36b46cc84fd1a01289e0718de883ff07fc5134ad195a238e4113909495a308ac1148e288e3b018401d871c958b2b146f9822b1fb52b1610f821d1c712ad67b5821d040e380a546cf41049a3e220f0c3af03c100d61ff80348c3303bc0718f068b6718642d994548dcb06742cc453782b2043224cc66b0dca17f430e94850a6e1eb424c86c2916b44dc23b41f99782076e5df84c914bd00e601c81da8003185c32288b3116a1a9c42f81f900020eea541c60d0d51297602e80908d7712fc52d4349a24a1aec1a44035805a17bc01a939f28910bc617885428e3b05b4048840d08321c72526c03b28fd28265048521897e1482174c2e91541289e03a8022942f011c9864a158d8e511a507c03f27c9169e04c85fb00ae169a504ca09097a532a506c17502e606aa504caa109862a32503c607257d281601d81a893e301ec4f84a03a26646fa44ac03b29ed190644a8640897312e454f49ff86ba0d6460749fd832206f24fdc007195d27e65188aed00fe2b424fbc2950536298a4fad459179d1f663ec890693e301f45d449ed88222a7a40dc35b0316206a4f3cc3b185523860c588e093c72924529863914a127864288cc2939f0d6c1ae8a549323273c4f0835d1676295403d899093c3020456249cf86b602041b48af8939327241b4835b189527265a8835d16fd26fe2e78820937b000c7d149bb965a0c4459e49b58f1619e43e949b380063e224abc24b1e8108fe75e8fcf047e40a23abcf8912ae3d020e8cebd1f9e096484b408183a229640408a7c83a301f403d8b9283671cd434e81b307b207420d9c7350b4a18e40d983d90ead1a3682c824b1f9d0ace2d7868c822f045c15981969363386c06e8efa821f00dc08749a78eb241aa0b1c69d02c5268e18682b493433d4c1058f3e933f1cdc186911e8d571cdc31d82a30d551a6615183170d323c6a4cdc737061a1a643b0499780fa01fc56e47838af23e0238cc7e926f11a961be86a4895b00b425644af801612ba1dec5ef0779199e36686668be709e43c1445188a217ca207c02d081d0ed600983b4830b15ac0c2457d8b4a15f229dc2190e31123629d848c83f708540fd45f18be23032203c2a7080d20561b48814932b376455a80e31b95264e664842493230d6c566498988fa16d22c2c0bd0b09141618c863b29fa14124c0c74b05851d362d5874d2abd25e6153895892eb0ebc1d881e092e7102c048496f8d822c42445c36111152586252896127351f7e18a87de92db1d0c193877092c34b8c2dc495f8932015217fc32705fd25661b18e6a92af096473849479b0a138a49ec14505ff0dcc17f8303056607fc3d0493986ba330a498c0d90c29249667390ee870f0a541c3492186162fac87c490f86b23702486c74b06ee33da0e2c379038a052c02a8198838b0de416180d90a820712485c77b2559240e3bd87a491ef0de414648bb8c2622ea475c6c100aa460a1c3c309070d23861af813f10352376185921f21f1155e1b0855691b716fc38048d78eea345a33ec43b0cf9233631d8822918b233436d48a7a9ba13920c3c18b0eea0da40c348a5a12e09347e747c18f823e022bcc3990af11f061cb8f6e8f6735c45b942b58aa20ad2328d3351d1914566b8889d1d1a145428991c486830d041e3457b942e285401145798742419224fc6030c1a1dc20f0c49f00a9058e2588c40827b0e7c7b740f181e2078207fc55322de0c2c4458139120224148cc918b02c603bc2dd40f181e22d940e580f116ca06444fc89f7258a03fc0d340f1827a074c09e857b17ea15e464380f1190202a478a8c850aa235c444e8e8d0f7a320a2bdc57924b2321a09ec579190e0da40788c81161204f43dc8c848af31eb40f0cc2706aa078215ace8d22ee05720e8c57b0af103c645380f10f76) (ReplayFast.packedGroup 6 0x171e02a85ab076213d42648f730f0e1b9228bc92d12ba27642e389d08303177c2e980f70d2a142c3dc83ad0762060423884a10f4e256c2858d130bbe174c07b87b90d2a06041d883ad08e2128402a84cd0f4e2ba428b455795d21fe228bc5570a2e1fe6054891512aa166c2a6835d0db70d546e045178a2e258c4b8859b26fa1b6a28bcfed0a2e288c508859b0db70d741aa85088aaf0d542ab45178cfe015427a83af0b76227445488a3225a1fe446886db0d2e25d49a88787017a1fb428b818912fe27cc1ae922c92b701544e689d113be166c999897b08aa1b844d540f781ee159600885d303e2265a07bc50b0f722ba46898055015e3a242018565099a1e9c07b835512b503de02a8e890aca133420180af15d203dc4adc92d12ba27644e889c319de439207bc011003201547448565099a023c2018021003e35f425080af15d216ac1d683b109ea26cc0ec81a10dca1dcc3c280f71c3642c405489e500fa258a07bc55715d201541d683af0dc24d44137895b01ee02a44aa835d1e5d256e1d6896312b60d6479740f79fda16ec44e88a922e221643fc80f72aae3bf418589ae8aaf004400c808f15d201544b28941143e27ac2ab8bfb136e372e37081d89b93072c8674dc787421a6a6dfc055075e11ac02c827112bd344e02a85ab1a26178c0108dbe932f0ccc4cb8890830301541d683b103012ba6574829f053a24b26e1c1d510e936fe15b8331023e1cac1684db3856e0b426d7d01b048a41e26d5c37b19ce3dc26c8c6b30fd1363e73e81aa9ae706ac3bb8d729023121c21488109b0b010c0e24d7588fe0d8c1c540bf9ae202fa23dc5511b65061e3ba873b030d06de8a5813f031606dc23d8868830f04fc0c59563030d25b616a949112d935ce05c8b2c9adf08248044cf786d233dc946455ba26240bc2ad4d6b90a2215c0b2918b284d35a6128823b206e40f43ac90288817102c20a85429a133c0c78487591e1930b6808820b1c99128e68484a296972d2c0388c2c889b3a047ee844d1fb13596a8187d49ac7358c72a825b1de9358e12b82551cb935866b0825704aa39da6b0ce6704b63d2a6afc2371cbe13f474c4c6b849e090c78f84fd20392a361ce839f151a3036606824922a5303679e82511e952b367368e710492399a546ca8d02792296452905894132fdc9ed8c0c932f09941318974927b265c53444df927a2c9225cc4df14122a4c25c8ab88213128408447c1959a28fc28a8b248a432af451d90e3149d141e2ac8506819f02f46ad80ce89bf148426f462982aa01ec31444df89be31ac25d8c888af315e43e04d559aaa459a1edc77506ce0f6a6aeca2d14d2299c8718a4287b74a2c1ed89008e8315a43a04185830a19726adc59d0b3603c26acc00716d127b64f68a4e9aab04840958d54904712f441147e18aa601ec3f090e49aaf04b40d54d558eee444259dc5510c76485c7464b35a58604d48a04a9d8e6a2a724fac9f516692ca659d807117ad2b36566807116512ede0038bb6927b001c585471784a641a227fc5b7113a35c422c8b4483c3174c0f0403d807e00f416a43b7876e1c5c27f41278f0e170a08bc127066221ca044c08b022e05141b9893d1a8e1e8429e80892acd34266848dae98ef132463b4d53896630d26a8c1e923f506661b881988e831d049214d39898618e469c4d4b8e06421a677d3df1df904f61ce813c93770d7467745238a4626ea2d3c0df0b4d03fe1b080fe9a93257c9de472d86261cb2187c315061d320627c8c80806b08ac01a4a158bd62852503c46d140d24f6192893c8ae303ac2b840d589ea035242dc21910b529de05b8a7692c316744b046538432194a433c21310cd351e06c805525ed35169c5845b11211e0e7bc878305ba3d52045c56b0115350e2a989209a57000c7c944b7896e29f2694c6e115012c8e22c80b288ff0d8c23f44f1a7862c8c2784b5596aa01c46264d27896630920d1c1290345347618c8cd888ff214423f912d22e215dc2ba8d609a3718fc5324d19a1de02a2283c31b0a0d345e1c8938101513446794907f09fa421a0d1c0b9034534361bb92489a17131425f8c1685130ddc144408b864a0524091808b030514de01485369a0f0a744574ce7968e339a46bc35d11ad1c6ea3394430e350d463ba835098a7520414648fb8322314c00c88fa98a7064447d8c530012005c02e8b0e99ff13042638c169333469453548ab8b4a2662187c15511560c3c5f24cfd8b9e4ec255bcab7151133de3ba952099cf339ca3a8be699e32a2c677c369148d2d3e1b48b4e99cf0da46734ceb96ee0da465645558aaa3d8a0ccc14b0331339e1b38b3c8e5b1cdc3964ce586be4512670d2b3016533661ae92b099a30d746684cd7826a206a66ad1a517e133468e393ba9977039c0768dc8993f03ac72b4c9d915619a264ac1cd24c617024cbc997175d323e27e8c1a98ef12f453f42f1978231da177c2ef05e132361748ab8990f11ac27444a39852128c25b84a518310ef601683bc990b1a4494b4c83895212fc6194c818326166263fd0331e4213f481e4c77a17638dc1ff90b298cb024c91c856900c6107262ac19106f5257e1d783b112bd314e009935298a354340d3424b9a6635e41258ce2988302749514c0b981606aa61dce631d8a13f47674c37841e084c84a4ae595ca386c617cea901d6)) (q (ReplayFast.packedGroup 6 0x4092079c5a70a4232cc6578b7b053203cc1b48dae8a43006414b85208b4f35745e68bcf053e00622a7d0970eb2430a2a2c245203513fe27f89ab210913fe11b8251209900d64db856f006a002c176c6790f1500d64db856f03c607c42e782330026245415f89b70ade07c42e782330036004c89a91370d02180c4c58399135e1f343df87bd0f5a1ee491081e324fa00d434b827705f60bb42a784a109d20f149d284270f4215144fa91231ab616e45948773113a13fc39a93be8a9f07c42e785cd0f5a1ef491087b90f7e26dc4d787cd13160e642b79135226e1a0401a86c308f2180c13b82ed0466029c0f18d49084212e40f6854f1e263b6484190db0b4e403a2a7c4b90a9e1d5a01ac56f03e2173c11980a70036004c30185cd226a44dc0f18cf529ba229c10282e9084219ec0f680350eae08b42a7d11b0a9e472c03886af0f81153e387854e806b3c4c86e908321b600d486c49b78742262e91081a68903262c240824f04a23b5476f84fd1cc9269e3cd89a7216230ec11c8f2109fa40ca4d7c2c5073e2632240cd1104b612024d3cc6b1abe120200cc019135e091469089a720b126be81290170eb240824d5c2452041265e05b81fe931b06ac0d294a729321834910498ba16230ec1298f35216e13f48654985a17a3f6412690689307062c67b497f981a3e247a0824d1edd0c0e3a18153060500460088d7292f700446aa43df80220f7a4bcc011285d25de00893c8833300440cc40898022022217fc01105fd1c6e008871a92eb004459641ff802207fa3e2c0110f8925c60088b0e92cb004457c47a180221e824b1c011232d19ee008867a92bf004490d4879802221e24aec01124cd203e008880e92b70044964448d80221232420c011108123a600888e88a0700442814955802254ca197c011065d210e008884282a700440a9494d80224a924a0c01125d924d60089222925b00448ae412f802204ba48dc01123711e060088780922b004489e490f8022444247ec01121e9179e00885e680470044011480b846e202a00cd0850032418a105c257041638c41048e0884170884105900091cf239c7f5823d2099239e12b82451f7921fe10b8e788ff31fe4111887e8ff33eac10b8fce8fd342546b78fda8af715ec5b54757a176096c76b457b8af6095c12d8e848ea708dc6f745e3a0c6178c84247418e82083c61b821304a2429a3a0c741202208a4800474184a21c9e11d8ff08de74214835825b1d611796122901c8bc7085c7fd45df84ae096c73f43f3962a0fcc54245d38ada1dc22e3c01124ce43b22bdcfe904aa3b622b2cd610ead153e6458685195d145e69d8d3d0b3113c66ac8b7c85d313c41748517095212cc6444517991a13c647e84f1096212d454f44f191fa2a6c2648c7885d3326417484bf18f5135e8108e9d049e40da219c0110e821c9a201c54f1d190ebe3a581e503d20ddc0a88304875b06840f381e327150e1e0e682031b0a07860e693a283030d5487e838681ef4fe46fe88e703e1016609c831309e10156a1581f10ba21cbc6d94021865a472c8b491af023e165c01d86f303e2529c8f3401180220eb4398813680331d64843401180aa004400c84d71b21006600c80110b620ebc07b805900aa008451489df12aa288c20882a714021f44267887d12e1008600c80110b620ebc02c80550042276c39a8411298e271c4ae84cf10f9008600c8011004216c402c8055129a1de42088905126a452c267809510fa2452010c019003f35c44288bca80330ebc0f080f700b2262c4bd898d27760d744838859134a246a008c3af03c203dc02c8011131625ec4c1898d0ea62612008c3af01ee0044010801f0032060450f89df0af628e44aa4181875e06044e6945d13a106061d780f700aa0eb428b818126be100c219894109eb0d544bc418183c213d40c0451780b2015425087e90d661f1a27acd5b26650ebe00885d303e20064010801f002235f41d783b19b8e1f4a1d7c0190042007c0088d7d0a2e174c1d78dbf03e20e8450443af8a2e01542d583b109ea0ebc2b2846b26f61e1c3c485990dca067c1d180110bc6008440982b786460ada2b2c01f0022174c0f88d448a2f00442ef801f0ba602ec2b287bd0d29100e02c8a211436325c51141e1994203dc02c80110042007c00c8d7d03c202ec10193ad03961f1c3c3856f0dfe1bb43f44203832207340d341e1994207843c3840283c301540c88dc9075a01549af80590f8e03de3d687ab1a5e1dec3d480590bca2ba407b851703c24d9c05e8203131625ec4c189770aa2166c1aa890e84072ba4a55820281ef17944e8898501ee52aa28bc7a90f5a2ba400c8021003e00446be8d2f0ef601542d584f5076216641d6851712f6260ca5f83550dca066c85885578f1215ba28bc7a90f5a2ba400c8021003e00446be877b040652fc02a85ab09ea0ec42cc8059075a1b940cd80710ade284c3c483552161080e57480190042007c0088d7d00b2276c4ec892d0aa201c432884c9000626ac90893c6830301641018a1c81ef02f40f040598f6a142c3dc8ae91a2601542ef83af0ba603dc34a8181015e11ac02c895f0f6e1a5c05e82710a2e171c4a087a70aad171e68987b915d202bc3db895f017a145c2e3835511ae1e9c50f45c79a261ee457480af0f6e257c05e85170b8e0d5446b87a71445) (q (ReplayFast.packedGroup 6 0x2b2c92c8d710166227405f83cb21de1edc0c24077825202e4605407383322bd43ba835d00e62c2c03b859d147a28d44ee8455113a02cc0b2917102a21e4c28f86e106e62c442c2905e80ef06148d280b30f1a06140b0819915ea0d748aa890710b24fc418687b7164901ce3c6819915ea25a44b58967065a06140b081cd03c2080c8b1832f008602dc58088fb06aa0a6c4b8827904da406470d823100e601fc03b8d4704fe0a1407d8103182218bc837432d8b6206643c6832d04022c62196ca3d03322bd41ae883721dd066619684df0f7214240598b2503324d8456545098f720dbc1e58aca89bf1ee419685b106fa137a0ccc96903310f2e05f83cb15ea517419643cb947a2c943bc83630fb101a60348022817f1e340c48b19079602fc51e43cba52a061205fc78d03120f2c565812d227602fc58043cb8b621e341b782018a161f1a0c4c1890ee208040c443298f72062619481850312312c0808b51150e4ccc2cd859d1ae230f4615889d11822e9c60f43298312312c4ea85b10f6e21f42b3832903aa058462481ad0ab61cd44f38c3d1b8613642a58c35183e030c1ec89c90afa04fc8e780b283130f2c2d881610c7a06b435c91cf0312272405990f1225a214434194e887970d543e3863d030a06b44e48d4d079611fc1c6829b07af517405443cb9a9a32ac2a3859b0a122b02003cc2b000e31220c3c52507ae061a1dcc5c3052105860c287b7065a0614543894315822afc2d2873507964eec48081610ace156c19480a9082213ac2a58aa122c621d48e78a95155602cc1ec8cc682c32a1c56093bb1202224c39a8a3d220e30e42f68a8715824eec482914b147a025452881e1020e0c642ac8901107e466447f864b06ba4a5405486af1542167c2a4850107724694059872d0272216c0b046af950e2b049dd8905229628f404a8a5103c204649d68043128602dc38743cb830a07340ea8a51147a4754532432d8f7e061210dc32f258906160c28c890d5e0df43dc89fa830b1abc3cb832d079628640e9811f235e472c8b4847b0f724c14a36806100be162c0c2803504362f323cbc6af14321e5c0ccc1910396068c0cc4797963e1e5c35743cb8d5e0f2c1edc2010ee10f2e58f83cb0d5e1ee43d6839d195e0f6c65843cb963e1abc1e5879796f22ae43d68cb10f7232bc59a8bcc8ee3074c010475783b23dea387cd4712e11abe62192fd0e1e2de4357835b06aa0ab4311906506ea32c2387c6af1886286455c829b06aa1c3a390c9030f8d1c3e7e981910dc201d433d8129181602e427282e9055a41a2357c0b318860d543878b1f06160d643578b7915720a6c9f8885122e245546588379055a4192387c3290d5f02cc09f8c43157213c614d835510350ca608086af16a20ca43df8b7888f702e44ba43298d5e2d440e985b10f5a1ee45bf8b7d09e2008408f8c3116ea166c194814914a2074c4c3817d282e00449828b5d29c213141ab847a8d5f18f44e98a510c7a1e9c5be91f916ea1eac5bc90ef115221643408317166d1a0614d81b48c7b18f40808b7e822b047408a8d468c7b0df43c6863d0d021f1c0808b79023e35345ba859b0a8e453459146818d02047c0f0468190fa18f43c6837d130e156c5ba811f1b6e473c8b480b313921edc6d881890eea45545be88ff12020c342a5889324324cc4389878b08d62da42d1911b27f62dba2add1b51a6204844bd81ab0ab639f231ec78d0392294431e88a910b20df44e489a48cbf258c3b8463d8f1a0df40ea81c916f21f1c8778d4d16e9188e1aa89588b7300ac2dc8237046a34ca2dccd79047a34b22d3c9b501421f4a2bcc2c5131911468018e33215242b408890ae80b742c463f823b00b642da207c42109b64a0c392433784a23b6a18ecf1f0486398216cd3e70f62377c9f442b793ea2ce46ad933317ad07ee0c982b680d701ac3618bd118a501ae03583df050d0436021819f1c5a4a5a079c071148500d61be89af006a0b2c306872b058207c4a299499004a1ef43c480f30f9a169c19b81fb04a63e248458f351c760e640ac8227021a42ba0fdc7cd066e44dc1be857920aa3c9c8338e1b05b20564207885d10c607ec4238ff7063a16e4568440fa0da1c84228840f0de60fbc32f9068866f093c12d8f7520ae0e6419b90788b4f03cc01a87890c1a526416085a71d763ae41288ea48b4f26bc01a87890c1a526407987cd03e20094a2982cb06fa169c7388ea91cc6374c1cc8159044e3b0c086c2d9063a21143ff810c8b4f14841cc85a7066e3aaa2dcc6230ca9169e12883371da1148673682511ced03ce01a82cb01e501ee03d824f046e373a03dcdd10486383201ac7bf0f7a1ee43d68521226e00d430481f1009214340059453294e26bc4c692c5282e116c4d380a90b4e16e45998ac900f60a5c18d8e188b7302a40388ca3162e329c54e8bc68b4f32946548cad0a2a2dda290c035053318240f8804901e70e844c64035806a52642e780f307420e5c410879713660ce469540f3806a52642e7949b0f7e1ef43d687b9135e44dc41089b907320684962813703a60b4415780f305322ca46ae852117a6145459c452180e2006414f8b3685331484038801905320a5c52845218b720a6429085a68b7332a465a945d16f9169e8588ceb20c9148627f863d0a4209147948d4b20fd148678f901d0e06) (ReplayFast.packedGroup 6 0xe741be8dc704ca098c01c8751109a01b40e181f71e863d347718f3905ba0f34a2241f786fa095c7c989cd1eb1070e4cb839707420e74149837d1eaa1e0c0fb8f4080db0e741d0884d132e01b41ce899707421ce44ee85650836024c01c8dc703ce0e841ce89d9095a15b43ae811f20b500e61d080390ac901b6441820b13b500e66e381c30f7e098c132899705560e8405c87e900da00e4048857f13b900e61f789dd08d254644228f4b1de23e8c7cc8f591f3e17bc01c4845908a3d347718f391e925114a108a14908b095c7c38f551f163ba436385f080db371c13183a103861efc132899705562754422806d13ba11a4a7d857e93bb3d1c7ce82571f0921164cb8dc703ce098c05081c3017213e41d08d4f121e22c227cc5350a6213e4422406d8a5614bc03649d585562742426cf3f1efe095c7bc47e9932e0aac1d0839d13ba27543fc87e92a3221324eac39d07420aac4cb89dd13aa3cfc12b90a520025464106952693ab0e741d082ab132e27744ea87392a323d1a4eac25704460824a939519201d1d763ae89748387371c4ea81c293bb220c1058f3f13b73ce410a8de093b312b498649d5932e0aac1d0839d0e7215944e8c80d1041070e3df82ab06fa070c5db8bd283870e841ce83971b8e1efc2b28263261a12b413282ab13a21eb40e189d50d0a2b4c59890e3177527567ce9135114d27465dc85650d0a4c34a778f7f095a010c78e8ada939b0b740fbc1f7063d1d963b28bbc938f0ba44e1cb4d1386091412b8fba9387412411e8fe8932f00d44cb825f1b8d26de6f782451bf526d68618e3b045a425a4d7cbeb29be00fc19949ab821a0b524cbc39d1356529c69f89ab294e0e7415e89970f121e1c1678bc50219265e4d5819f008609a413581e505560e840ff899701461efc3c394dd114e0ba466549ab84be0e84504899f035525d623d8974933f18245f1462595aa091431241d18bbe07424c5cfb51d2609548144987865e07824bac90f034d239e4738b8692df08dc75845df8bbe3b0412a8fd492d73a4c11e8e7e84b3358c12c400d8036003405d483b848a3e923b2c765048a08f47f047659f72095c81f44ad8076010c0be4365895a3d2a171cde3047a37820dbc3650b421cec8aa93a9036e241202cc139071e267c428885310ae20ec449919923160b8c3b285ed00b11c8e20293b50fa51b36913928c811f01740474437861646da1e2c3c1232223641e28723086e179a0d8c59d036106663668198865b173c1964201a52a0802181c61f060525a61928d648cbf354432f418186b2060209ec13d1ef102fe01680be8437086c9ea46df83ca1b7a4b3c045188125660f4870d0bcd255e503928507a903562c880d483ff07940ff482781a625c2334c8271be10c3e64e86a5061e19a24a1c02b128608dc1228d82928735e411d8da4922b011401f8ae4861f0c3c57b48fba26a377c237485ba7161bdc19947978f2e387a32dc3c10cb64eda424c29b11150eb60f481e3075a0b4a422c06d004520fe41091350b9e32e241bc3b503522bcc981481b9c6209147074081810227e23ffcbdb0ffe3ed412b902c8fff08f41228fd48f6318cc69686d99a82094469946338c66092412b8d828c6736941268d78848318cc0158da5048234ca0ddc0b90142079c3e08cc9083a038633c846281bb03740dd86d901c2376a341c7b12105037606e8682811f497c502808e8fb304a408c80228f8301d419a47a58f821f643d28df08fb309341288df28f8338946fd82491c751ec612b8fc68f4b095c70d47a184923f923cbc2491be91dc61248fe28ecf1d9c566824f12ad1d9e5668f6f04aa3cf2396cebf1c56427c26e909c8df33b641288eae8dbf027403380228db31b643b381ba8db31d9c65d45d38e86174a254c0f1015212fc2548c908d5f01c454440e181ce03846e840dd81ca0372341c6d901de327a32dd27f025d147e28f828c860b1d2c18244b78df212fc25b45a58c7a16941f9463d8c7a2a1426081848c7b12fc25e8a868b4b1694317957b18ee30aa317c55b1aa62a1a2d2c185185255ec2ad45858b0a13242628b5c8b0b29242618a508afb1b740ec455b8ab630cc25a8a848ab713242588a80895b3d347a28ee31bc212b47a34549853a29422a2c3790a11147e175828a8a1306442d7913509bf166429a85330be6417a0c3c73b027e23fc0c3890088ab154c42440dd8ece1b6406e8eae87970f2c22a9079046e40fa22ac2510a890f2e8579031047641921a7c6df280616ea196c5d7086e2532118d13703e24e9c32d41998bde0fdc3099588820718240f1819d05c2502449a8e2c817f17bc1ff885a80ff1bac145407380e62c9c3d5818500e62c9c03f8acb0f5a2bd40c880bf037a1e9c51e8b11164a0a6c25985510b7622a442c8391062e2b6205fc073164e1eb41aa8af480ff01cc59389690ef601fc57a87a7164a02fc2e685d10e5e25e43d58b0b030a16742a885b717aa28f205fca3d00e62c9c05f87ab030902fe05f869700e62c9c245896e817f01cc593807f15ea1dec3d58185147a02fc9258a39163102fe0398b2700fe1eac0c28a3d15ea1dec4b480bf12361a543d283571c162c44abd8b0117aa2e9a05fc07f15ea01cc59387a7164a061451e829b00e219c4345866f17de2c2c1a780bd01865374588407f80e61eb4593407380e6)))) (q (q (ReplayFast.packedGroup 6 0xd842a984ed07521b84455892286c324fc1b087b712950e6e1d483ab0d3a49bc2414361873624ac49f83a907560e84491830d0772254c3dd8361128a1634489887d09421dd4a028555126e134c497458d8772254c1d0892309da0ea42ac88aa87731eac49f43a1927e0e843d58952874324fc1d091cf12250e8649f839b12561eec4a28d07234a24621cdc7bf127d012e1cd94a70096267c1cdc39b05820e821cdc3b900960ee41cd8d6d05a10e6e27981f30f9e17e402294a71ada07c416285cf104200ac31285f90b220b140d2839b055a0114a5384f303e61f3c2c6861125761bfc237461183e617e42c882c5034a18dc02281f10b9e0ae4410802b2936529c27987cf0c2236f46818d891b8a33ec66680fd0c0118462fc804503e2173c15c882100560b146b6949b09e607cc3e7824515aa36b46c38d011b3e33cc07e8d99021e18040aa8093197918061d38037077a1c1c42e45f98b2250ca2ecc11f05a107ce89b81f28933047c18741f383e60afc16582c50a62149c2c78423141e12622c7c6031bf912660f983b985960e862c7878a873b0e746718ce904a233721cec39d0c0235e21cec24f04b6360a0f9c39d0b2207ca1cec04b0b1e14c4293949b0bf2108a0fbc02b03ee338c11b8cdc83ef090c11c8d78815b07dc121898a80d7000c01a85d9093219c43de86950f7201ac62885fd0c0a0e849fe94950afe066c1ce81d30f5a1efc9ea8787015a08ca098c3b9049502b6056851d226604c415b45d980d600d41cf87668aff54b40d485910b85135e26b8243047241aa24cc06b000600d49c5445b904a08e412790328897209411b8e98883f3a744b78ec8877333741248cd2874320649fe8759073e0e761ce868d04aa093c7e0439d9d4e3af41248e7e872f112c0cc41fb876236746cd82e080d701ac1ce81fa818b19a412480c483f7377c0fd839f00d507eea5387fc818b1d4c6f8406b8f1235441dc865700d607ec3048045126a0e6406281a50b22162c94b40c583f61e241dc8d510cae18249c885e7072e1efc6ef819f018a16ac66782e907623672062c1fb0f120ee46a886570c1224d40cf93910bce19bc9688045072e1efc6ef85990cde4aec45380c50762366a0fdcddf03f50e5e1cb806b80060ee43c483a3083e01ac304804525a20e8220fc7890342506c16a43b99bbe1b8c001878907720e6403580450741105e2598b628773000c50543b187620b846c082371acd0ec601582371afd0e8695d828c872704b4925873122f6302a181c3b103f71e240354131845a04c2035c00300d60ec49c585b9196e07ec16a42e385c21a5414cc7871c5901ae001938b076216e465b806b03f71e1c086406b873e000c9c583b1141611ac05c832307261ef40d282d3032607ec0f4944d0bb217743d6806a84431bdc34d420989ca271a0fecd1f1a0a095c68a41f792d63af20edcfe11da2095485741c3a12e091c75e413d903638a2067c3ff08a600b43f5403383565194165878a80433e4c12d8e7280070aac01084a10f7e000c1328263019e03140199137294611da062c4a105d2445c25c40338f7e0aac019813d0166265c1ce83970006033c1d0856501420084062873901720c0c4e8413d873a0e84067884d132e0aac01087bf006603140e1839705261e0c12b8f4305ba3ce2067c7e900070aac01087bf006603142508997072e0e841ce80030386033c14c8a09027a172c148849908ca331209ec88305c6268411089da818b0614607803880671efc01084a1132e0aac1cb83a1073a1ee401a87ad00661a6c3c48787018a00e422d868b027a07dc2648ba8827b1a6c504846d0c6a076c21085cb05221b0c313813d0839076e34d8a0908da37dc9f686210522172c20f813d8a4e14a44d540c5873a0e8401a80330d361e243c38a090f720084250899705560e5c39c94830afe37dc9f6917d0c420a442e5841f0a4e26aa019c3a1004200d437487ad0f721efc4cb82ab072e0e74149826504c60ee43ae81db03861ce43c4857f1bee521c30884410f9600cc1048bdd027900ce1f787391e7e3d0c79c89db1dc63d3c16e8057082e399c0fe8f45006620a42fb80c484130aac01087bf04ca098c3d683b90eba076c4cb83a1073a09543e58e6f041239a23e5c39d0742265c01080350dd20aac3df826504c61eb41dc875d03b6377c0e141db894200e430a81da8ebb12d4258869d15790ee613182650742008401a86e9132e0e5c7d18d251a461e1c1dc46e98d92000c1328f8b04ae3d32067c0cf0e7107de22d8a5a83873dfc7ac81c303ee0824a488f4a88b7130c2638a6280731ba40c28bb50982298a010c3a100720084067c6091399008642280210072265c155839707420e7406785d10c0a181c22d8a09083611ac5b887bf247213a421389d727f1116e2e7875c8257069c0ca845a819f00e41d087cb108a0e744cb83a10e72008401c82ab072e0a4c504841b17ee11aca8792d10f721efc3d6821b1aba514414889f5190e04ac067484580720aac1d085fd108a2734504841b08d61ee4a4349cd80da07c2422c0390fd30e843e5c6710ebb377c628457f8f721f2a20dcf651f0a08f47a34021872e0e845398020879b2394046420b8466173c2ee80f68387070c7bf41f79efe3d6410a8dec83873d6410b8f9e80db012402281aa807300d44cb83970742) (ReplayFast.packedGroup 6 0x2e4a056cce71d2d015602a8ec51ba63b347638ecb1d921124116819880ab015412390c3219226d485b83972179015681a8e1109ba40ca010c0211f0100760ed801d04b6095c741401d975a3f5a007c2ab00aa007400781e303ce21cc3da84990ffe4ddc05640558f6a1bdc02a40ad815a08fa02ac483038e0c2436284a3226e06d45b8800d008a526c1a3949900aa17342f4811f040a1bb437f8a03027a0d5484c90951ffa424c5e0853a836b0c2424181c709460a4c26186ff0dfa070c130820b0026002c00d80550f761ea489b84090066047c93e864708421cb44ff8d5b0b6e22a442c81b489870c2424181c7094644dc15582cb0c1a514c3d481a90dfe1bf462a819108422d1c39644a383a21ffc006930d008650aa241c1c706120aac3dd87a90d22120c37f82310ffe098413184a322be2d1c84790a104ae3f42251c4a30ffd071e18482ab0986071c3dd869109061bfc11887ff04c2098c251c0a10946076442644a3a0be02e44ae44838d221bfc24141c789860c2426987bb0dee071c501850105561bb437f86fd084210b404084a3027a09848804501a26e011c98687fe838f0aac0c881d1181644dc15f8049059604640f88d470b1e173c37686ff03861c641308233038e44cc9d284ed894610b2269c4c306121ea41558ce706f61eec3ab44c386120aac8af87a90986339c1bd908f09a61bdc85044d384ae091412d8fd120560d1c75f44c38f52457c18482ab0d22339c1bd908f2142095c122825b1fa240ac75f80a11ada082a118c0450461120e45a81d086130aac3da830f0612120c5cf87bb05562e6c1558b810f52457c5d093610a45120e15587b506120c3c8fc8483062230fc3d4915f189a2d4c3dd934b1889120e15587b506120c3c5f282ab0f52457c5f387bb167a47e45ef8be10b36230a184c2ab061e0a4c3d4915f09060c2418b8b450c463052241d1f909060c3459c8bd717921eec9a58bce89072cac3118b90887f21fc743442d812602040f643d79a162d021dcd149075713146bb43a9972a2e6a1d0c881044a083470143699f5e3fac10c8dfa867f2d5462341c3867e070c123825b2051070e749824503850cfe8168ec10486425a12ad0c3067e42da125c163062a0c2c52b41318262092c12782551a590cbe52d8b2f01862e9210dc9870405058e10d8a3102c629043d48073053a1e9c51f87ab14761dec488832f14560fd451795450c361a5c51b84b1278e19fc1a9c9550f150cbe10d8a3102c629043d48073053a1e9c51f87ab147615444888191037a28dc25885bb1142224c19787132a5e28bc3a583a0865f06f41bc877b0b5a1e2c33f93c70d2e240c35a85330e8a1d24066859912f24ed2167c191275a0cbc0d2421b82c61eb45204163843628c43de80730752086c518816314560da41d58a3f0aa24a3447f91c102c628ac0c583690eea00d4516863b11da41cc3898307059e0abc1a9822f06050eae10d87b914610ea610d8a310f7e28ea10dc16314560ea451d87bb00e60a743114163843628ec0b187bf1461086e48883a914620dc410d43a986ba0d541d480a90b36151c6e0829514590ea61d4850b147d0ea61ae86cd14590e86488837912aa240a0b1c78d14761eec0b08163145e1edc51f830d19b1058e0b191a514750e6e10080a882c7064448886e1248a034c51b80bd019a12c47b38163015222744078c93147d0dbe02e802286c31644099c8e5121d042654b84ab1559035e7e98a5281a304cc4a580d101ae353405440d78266252c084892b01ae254c068836f06c216841d384ed0756166c2a381d303161dd4427886b111223fc2809155020e4534491413381ae254c1b783610b4213b41d581330152166c0d7c18b0eea49a43bc413381ae254c39a83610aa2042449580d106de168427683a91862248c09f8869120a4552084c36101ae254c1b781091296142c1eb410981ae254c068836f06c20fd40388923245e0f5a06bc36f0f5a24ac3d3894b0f522514a5e891e81a3035c49580d112a6244c1b78361012a0d6c22a912d02121ea40d740d781a21eb44a940d186c2244c099893701a202f406b94d512664bbc8848945074a24ba06bd1d306dd034609989370b560dbc1b0836b124613b41d480d101ae1ccc39a894b23a60d842a9890929aa43bc2dd89330152128442087b5035f24bc261894481af04d42a985a110d2223c482889d0f2215d49a140d1826624dc1b7813506c2154c2d0890909da0ea434b839b113a53549a190ef0b7624cc2bb80a90942185406b81af01a2203c40b894b0e6a1492099c36f026a0d842a983a90b4213b41dc888f0e6a252c1d0878f0d3a231c4a2891f0f8604cc49543b986c2154c44e81090b7612ac49743a186de0d8409a85530b4213b41d483ab02ca253c447848312561cd4258894b0f862512084c36f026a0d842a9890910122274a6a90ef0b7624cc08480a8873704d4896888f0f1e10b21b7c36f0ef60e8449b891906c206441d483ab0736251425883b91226154c2dd889d02ca121424180bd0d2e0de435a439b8f520dbe1b7892b074224dc1b08953087e252c1ae877507361ed44a2439b89620e6a21fc3b912260dbc49583192aba254a1dcc10112310dbe48c836f19f2244a1b7c3610aa60dbc49184ed07521eb44558952874324644fe891912a60e8421f89128743)) (q (ReplayFast.packedGroup 6 0xcfc0e88b1301f22d3c2d187f484170d540ed41fd86aa0cfc0e881bb01f21fcc8b88d71251a2d4a0ddca471f8a2a22010c01d057a012c007802128a600fc04989af01221cbc08f832500ba018c97a82d105220bdc58e41b587be1c62060c1910cf50086155801d001e1eec01082cb058e0b046b68c0b12d2099c3ca402186aa1bfc00e91370f164e9c2c982ab0f6a003c03a87bb03c6008408f812909da0f7c24d40218dfe007489b878b274e488415586fd001e01d43dd81e325ea54b402292bb0cf6076428c8021064a38140609047048a436a060ce1307fe091486c408baa5a1e2a02fc9bb28e633c200ec01d0116003c02f80b9016e07fa02fc01d00be003c0dd832501161bf437b86ed036a0a4405c80b7023e01d443982d5059a008c3c282f701820fac28141bb864a09a413685cb13ae047c3ea408b80be007408f82bd036a1bdc37e88e704821bfc4e187bb001e0c943ff82d50f0a4a5c01d808b041a08b420081fc80430aac28c84b703a24bbc1dc8021041506d602f801d0142003c0a4832528f614cc29c8153001e017c130825f064a275c8d0413d827a2ce20a9c19d116104f65eb8b9f14ce2f3c7248bc281c30aac1aa8080813f0b847168af080bf1eec00e82ab0dee027c09e804700be090407081a103b216bc007924508c6054c6a381e90f0a0b4a0a9c075001d0386110805f803a04f402382ab0f761bdc02f809f00de079c130826304be028427c896503b2353c070413d813e017c03786fd0dee1bfc37687bb003a0aac3628153036a079c130826304be028498692ef12ca076409e41b580be0aac03786ff0dfa108404087bb0dee027c34d81d9001e49141b982690eca1ea41aa835d0c8624f20a9c05f00de1bfc37e8421003a1eec37b80b90086054c0dd826304d2270c473840103fa08940da864283fb2ea435d8ba283771eec15581d9013e0f9a0a9c09f034904f621089dd06ca04f42288ee8827b088c12b873c813f007404f805f00de1bf437b86ff0dda0aac362819d0322067c34d81e704c2098c12f88210b9e19841d487a9027a26442418f80827b1084023894102a6518a02fc6fd0dee1bfc376801d05561b143d4825904ca017c2ca819d0322126c10b89dd0d364d1c049826107de2c241118f4d1e863b8c23e8b1280bf007437b826505561eec12c800f0dfa1bfc92281d913ba1a6c0fe8d4f042e04f412f92391406024c39c805f0666102c20a874303750cce50186ff11f50996131826484b3003c37b801d04b206440a89245033209962e5820c84b31bf437b87bb05561b140ec869b04c6097c10b809307de0d54584422384ae3bc47ac85f11f3d085e6f08de904ae37b2106cbbf136e095c11e8e1483df19e4372401d8f76007442d41db83a2320c54286af148d07465a58c28803b097c13182650666007415586ff0dee1bf42bd820d03de0964443813d03a228341d0887b03b611f41b48a8104b603946e641d1910e07443fc821704463ebc12d843e8667064442d826307cd007637b801c841b126c2ca820d23290076155833303ce099413082630dfe15ec00e93b9093612740f78595087a0fa449681a8803b0ccc13182ab09420fb40f7801d023e20da00ec33304c2098c1f6801d08761594226835b082e2d9a226ca9f14960d8c0388aa50f5e2a8a21dc33305560984131825f07da07bc250801d0dfa221c12c86c50f52003c251844d0876273a251c37f064a177a24cc11f035110ee05884bb0be23a3a1f6c19107cf4914007410f821e42221cbc037161a22ec8664309a13642445868f2a841b51840d441ef83b21592056d0cb1d9e091c81e402189562a12007c20d0baa17442e682ab001e257c3da87a9066a00848af80ad0876098419940ad841a003c15587b5066a17342e887a90baa257c01086fd0dfe1bb41cb4021841a17342e885d512be0aac00787b50e5e488419a82bd0f521d3c37e86ff0dda173c0f782c5057251bc8af804b226e0dec67380ad04c608cc4108719002628342108020815b0dec056823116e24aec3ee420d8dfe1ea4106410f821e3cc2106c20d22be0aac3da800f057a1bf4184826304c209940f383a90dee083421d91370096514c0f882c705721084004800b07ce339c11985d70bba1d3c010c3ed0dba008221dcce7003902b61bd80ac86131bb421d820d06120aac8af87a906f50c26106915f0611043e85e90b3021e4302184c6f707520ccc18481c303e2002c00482bd0096083406d829111c6081431586dd14c110ee37b83a906660c240e182b9058e078c15583e704da036474b8ce70876164c34787808877196433e891a87cf49cc24e8593087614f41f387110bcd0ea63d483a888a3190c5e0832e87531bf437f86ed29321bdc10682ab072f1b148fc915f023e0ea41cb916919ce0dec04f81930eca079c131825f10421984228803b29de004441f44518eca079c477946b0046011c22884839e86095c86a900d1e1e39044c490d087531e2c673837b0efe20843b24397857a1e14673837b0eca44d43728db51b2a095c69b423f88d2285a106c7b505560cd400741c38ffe52640e1420b87722a020edc25703b6097c6168225041a38220edc257047a07ac47382251c29071ea4c94531ba506d6131826911ce0da410c883a83330984131905e827b0aac5cd8a59096613141d48b970b12) (q (ReplayFast.packedGroup 6 0x2a1454589291512006c2a8810f1e2e25ec8da8a4714fa1c4c476863f14b10086010802f006d03460878a88805f1eec3db802e80ef0f7c8738022804b142c00d4021803621bc010801b80ee02a4012801a80ef00bc3dd8a8515122a2c03b8a7f01f2167445e8a6a80ef00bc3dd8a85151201dc07080d10e6204b409b84691815038601787bb0b260e4a068c9290b5e0644279832d0d2238742398a7d01a2208411889c2815b13cc26880ac81a313cc49484a109562a04056c43507921a3c4a6401b9512006c9598076805f24a40178a7f0226038406880ad015246d40908d3112f6363a070c02f14fe044c544806f01c2006c1cd41139512043c0dd81cd00dd00be544802f021e00941cd402f951200bc06880ad107900be5438a8b02c601bc8b18a7d0c7200bc5238cc1133103465438a891516044c06887c6823b11ec4ba811d03550346087887d09420342089ca7f01c22a245458735150a18f47e9859d0aa24ea452340f9951203e43dd8a850aa229fc2ce8fd3148e043c54587352752539425b40f9951201dc3dd8d29150a29fc2ce92b327a6227c436889d22e2059401280a902a22a14252842b0b3a2a2c494928d06ae417c05e80d3019a1ca40978a7d1816392c05791de81c316c48d287b7156d03462b3887522c62a040d98a7c80df2a1c0688a8b01c229ac39b8163062604e43bd8a85072602a42cd8d3914fa03e460580af21de48fc44f88a100de21b444991990e1643cc0af86310e2613f43c5867f29ce1284235845714fd03e6542877b072602a40b1831302721564083935481c3034454580e107661dec49480f90e5e23a207cc77b125225e42e688e881c32a1454380d1151629fc63b877b02c603e452380e108aa0d5c2c1861b0d2e04ec54040f983220ddc4ce81510566417c13e939d0a3503860688a8b0ef62a1454381630c3618bc64988a11126141c52c40d18ea21e343e3407782c6291c017d0e315150096545802115121cd40b18025298e291a012c1630a9a2a2c0e68a850b36009422c8a6a804b008454481cd150a43bc44f864b02c615342cd889d22e200bc53f83b702ca2a2c39a8929124e03440a880750eea4a343c8835720be372c06080bd1502009422286a10d3e168c1ee818d031e0d14907871509dd00be5428929005e29ac03a8077018100be22c8a8a803702b40708a6b125203e45238191275a0694021801b0026209a00dc0f9148e06440d293ad00862a242a5892902262a142cd8843016e027400d802f150d044e07c8a47275a02bc49482cf06ae2a240b1831315161cec3dd8a870eea155453e916327f629fc54086850b3e3b9207cca8902c60c4c2a58a8b035a0dac5428ab70f76458c54392e514f902b60708a890a9629ac27d84eb1252043c07c81011b6e291c23d8ab71ab602b2087c1c903aa291c0388a8481f303845448a6b151645544808893023e1ddc53e910314b1038601087b7006f2a142a3859b006d02b6545877506ce1cec9ae84a122aa16840db8187150100de5458a85266611645238fd314d500863db802103b206443da8a870f4e2a142cd81d902c61534545845914d600dc922402180421ed454340218f6e2a142cd81630a9a1e9c00dca8512522a2c3ba9333148e0b3c9d6801b256600841ab8a6b0e761c3c9ae80b718ed00de05e8f671b962a02017ca7f150a15440d380bb014600bc991887115024a1c53e402f913a45c454589290ef24a345238357059d006e00d8015032224a44214021a11a06445ff401d88b6112a007c6f7001e1bfc0178021003a047c0a4825f04c244dc19289d728f6060c29e9453292210742e7913f046500be3dd802104be098400e82ab001e00bc0ec80ad05f60afc01b40ad858a00de4e689bf035500be0a8819880431bb43dd82ab003a1bfc01787b5004244dc0078075006e05548af811f131a02b4827904b1e4a411412d84491d422c346b69052815b078c12182451dba43740228231036a082a01bc02f01f2008404980e11c2e0914728402f803a44dc01090c92076091c7668d6d026e433485c86ff217e08c4864903b048e3b3422480f109fa3cdc0d089bc80431eec010802f16e6007401780451ada008437e86ff03c60aac14986c50f52003c03a80c1036a044c118803702aa2c6a01bcb99293217a489b810f006e02b2087d137026e52642f48b99095231fc01b810e82270c9415c81d91025043e184810f1a1211f461283171761043e0878f0508fa2c1c2e98c7c821f043c7998ee10c26199c1fb8640821f2c341cb90c6806f070c85d90c1021e3cc485982b9006e13f484981130eb220143ed871e8387070c23e89b303b20c942e981db038e12fc64d841116d9071e02f8aa9155e2a4455641c39e16112478240ada1823cc458690b280ab01d4060402f803a008437e86ff03c60aac0078075005e047c09480c1163500bea96924b10c22fd489b8477038e00bc02a80ad038602a405880f0838713f463f8247216d015689b84770c1a0b1c0e19453084201520e3c861226e3b2c7628ec90bd611241fb803701e20eec61d88630c1a0b1c1608801038e070c29b8eb88043008407cc01d226e1bf437f842128a618340e7803f00de0aac3da81e30526003c3dd87a90f1648849668075018206d407c81d91406298207cc773023e45a4a9680af041607f41aa805f0676) (ReplayFast.packedGroup 6 0x76c85b85ef000211045cc41738556078c14780890ade05b40e3805d007e36946d4838529be15ac0a1840d2a56150c13f82f9204d05b614780890ade0aac01f906d004a36946d4956120160e14a6f8ae30e3a05541f784132186425c85b85ef289222e44238263041a0b5c190415780ba08420a0c613004a0aac0f58da31b4e17ec02b8829105620bc3538839112e2264419844f21960b2c79a82c121160b6c07e82b10b8a17243848867289216d4351875b07b2260c0a0888f10d220c4482825d2776037c154414182ae0502044c28f0d2e0aaca4881db218600fc836802503e2173c2f4860d21963e240b68f0b0112402c2fd8867105e153c44b863707de5122044c28f20da2e7415594910d2e236c01f81f10c1a432c01281e31b4a01841c294df04c600c493e8177081a13544b680891562153c09e416d84ea09e467a414b88820952012c28f20da00940a5821d1c75052e155802520da052c1c2900b04260bba0a5c2ab004a07ec84b82c7219605540b98f3502960d1c89b8441161a42da0a5c1fb212e05ec1558025008a05b4836814b0d2e36946d482152186084c80580610a3e54aa10ac2ab293600920fdc2ab004a41b411482ee804b41b415580251c7607ec84b8229060907ee155814b1e1641b476580df03f508460188f8883f70b1c162913709020aea012c14b1e1641b476580df0ade0aac34b82270456084484b90c32016180c139910d058a07c489b8295058e19e4004848128f202a41918583064a00920a5c2ab029638ec15e821520da07ec2b742158556052c71d82bd04d2402c10a909705562ecc08742bd857a011411582112186402c033947900ea1b7a0a5c2ab06120a3c836809d03c6071c0a582efa936430a0a5c03f29ee050c02e80910ad636946d482290426425c805827f02ea54ac0a582ef07c2507a184c2ab051e41b42b782752016084c182d49121850bee0ba909685ef09d43e942d988d20b4e02392ba857b0a3c83642ad82b23cd40d08f8885570a3c836812f1f110a460eb8f88851f000c087426d89fa1802041d137216d014e108805301050876115821d2186526c7ee41fb842207ea132c20f05ba0f4a131c03f28e217340f8423d85ba185c3cf41fb84ea402a086c04b0d2901ae37287fc8097012c2c8858b0cda1a2c94b8045047a19c43fe868b00d61a24156404b847a0694336804b0d1601ac3388689199e07ec086423d80961a2c03586710d12067466782e103f7040c15685b8820714c4335896703e6251a025c68b0cde19ac33886890cda175c11e85a904ca098c136819d020607cc025912703f509b602285a90b82149c94b426384c619b4335866f047a09942d4868b00d619c43449127256a067404f810f0b71098e345806b0ce2043c0ad423d8cde19ac11e93110d1601ac338866d072a4a141ea8263033a027c2ed853103e616e4a42841c84cf0ba4156815a84c719bc335823d26221a2c33886890cda17845b882e91996106c022890e847b1a2c33786890cda0e5425c8b650cda1a24345823d072a12e413180450b224a5a131c67105c2012c1d8423d84ce1a2c344866d0cde173c33883950972098c1718517047a00aa133c68b0d1219b43378671072a12e46cd86e50835099624d8497092614ac0ce85c084c7067420d426183b21ff212fcbfd1df509661cf812a84af003c0d94247826625fa121c4c1097e06120e3c03b013a0dba0cfc52d2629044e0cf812b0226098441085cf1bbe514c4bf4113807602840f38941021e044a0cfc12b021e377c1f8897f0596377c0cf81c701424b2c3be41c7838e343a120c24f1bad0896128825b1ba1088e37d84e684431d042f14217a03e091483441d584a2091478f41d183aa0742106c7d30ade5264a4d860d0031082e11b8e1483fb027403241f99e4608dc79441dba0da430c36790c8803300640ea8d691016153a0e8cd2103a2421a0eacd2104a208dc828405b80b6432a0e8c2452049073e26b841e838f347c1288d148257071c0958003039e377c4bf41cf838e528c09541c78256000c4dc81c70ff6529c7a041c7800626e409594a7100d04ae001812b036f06dc0e3824f04863d6a0e3cb431edd06de5738e6c8257000c09581ab83563e247ba824f1ced06ae0d5825b0a4106ae7b782531ce100d601a8003035606dc0e1c789112106de0d58789036e0c0c00185870f6204ca0ddc1f9286a12d40c241b7800606ac3c4897e83570c0c0d58787036e377c0d541b7872a06ac00181310b8506d63c3859883572a340d541b38b4e22420d5c0030fa6224405087b10b0e44d441086790bba4fe41b686e5074506666418c2882ff18bc2ad8184824b01cc153816280c7052427981211a621584558812502fe018c4b9418f870a0a1a0c6c32b0ba5061e26d855d078a0f0432689e882a70d749dd884b069504ee1bb813a829f051492e413b82a20c12034c19712ca01a43e2412f852604bc3e98587112204ce0508152825f18cc36c411380ba01841439209051d043e00782ac81f30cc40a7949105a900de35c81d51b6e06443d591cf19ce315407c803703aa1eec0578b9d0af20b6207cc7bb055900de609803681c30a7c14e801a806f047c0ea85670b5206ac0d2946d260a05f42568132805f078c0f387d280432614341825104923fa200dc0210152142c01080a9005e))))) (q (q (q (ReplayFast.packedGroup 6 0x13940014157849e094c000414d91221f4c3d88587048d04be09780011e4208ec793414ba05208ec82c41418282082c7124141848a0944706412f83aa07e2095c2251c49000e174800301eb03d438b8ec681eb096c37c40038006037e841824f1db1033ea16878a81930324122823720c5032e76482530de5032680b8251205902e678082451ded0266181806b817202643c3810f08ca16e41ca806a817f10e446740b9821e4e2a02bc8eb00ad026608787d2812f515ca2d40898abe365c3e34083816e02e4387405b85d60bcc16640579236240a018c0f50fe61fdc8b888a30f26144c2dd4027a7e641ac1038fda8003000c3dd8001219200c4137906d000616c401387ab02c21efc070403180061eac8578003004e00c47c481cd00bd00c61488003806204ac1cc90af0396096484b802707b6058c001906d06fa015c3e9856f0342011479a81591c7652441c290c30442402c143823d0dae4aec04e92a9217a1334a0f4057804e00c40958399215e096484b800320da0004864867704fa09dc785900b00ae083c16e9441105a1fc4531805b0192025c119405b80024324018827d1e1604ac1cc90af000641b41be8259212e09dc805820f05ba5104415884700e20c7a018cf89004e0004864803100b6006c52386b1039201bc3d38a8880b7043c01780012192016c3ce835280b7043c836829d0062009c02d8161149e2af40e481630f6a2aec18c91cc80b7043c83682950062009c02d81630392290a02dc001219236946d4815503b20644339810f20da00bc5ce8295004e000486486eb0d661ab485e887904ae1e2c49a860f274e5072018c001219206b40ec8031215e1e8c087906d01c2062402d82d706f5016e00090c9006242bc1428f0b04f640e404d810f20da009c3d1801b0502402c02b829503ea20b43f880cb08f220a441c81ad0ade068479a81d90dd61b9c85e90c30ca638ec52b816902ea000486486ad04f615bc0d08f350fa60a0401380830a7a4bfc1808d310582016c054408382ee00048648da51b522c7417a874721162a0c07e9129219500c60d681d9021e41b4013800121922e74018808306c61ac4534408380361ebc06840318002432437686e720da430c1158213043e00c471d900b070a3f72027c6eb273900c6115822905f638ea013c031051e41b400090c90dd6009c5ce4031804e0a3c83690bd01da039c0778ecb1e1638ec0188037112900c6147906d053e0004864828f20da42f40738f0b01de38ec7c4828500ba013c018805384fa1f4a027d097051e41b485e8f8901da3b2c0d080e71e1600bc0778e3b038e01740138001219236946d490af0706013c37390c304521acca1d83b9032e09f414183ef0fa6402c16e8617100620bc44b864905820062027c19d0ce601740bf83f30c7a1254615846f0dca196ca09841507861e743e387850cbd009e147906d005e000486483db053e009c13e87d30ade02747c481cb033a068402790bd04b20e640779097215e38ec1c281c7283e402c35982dd029a02ca027c0012192124404e83db0396507c37582591c7601cc1569096804f0a3c83683db1b4a36a478580e301be38ec7c48ecb073204bc099818e804b00dc039400180020a3c0134001851e0004027906c8003000485e802505561a5c3809491293638ec89b8ecb14de15c485b404f800242f4368802514c9009e8368001217a0aac34b80ed01ce03bc14d89151d963c2c71d8f89013a2e6402e949102da1c042d2887d039a309c9544001800238ec147906d004e038c78580e91d960aac027900b226e526c0a58b98809f000471d828f20da009c0748ecb01c63c2c04e82ab008a07c42e681ff2405009e7c480011c76128401282ab009e425c9878a63004e068479a815902c64db4521807114ce15b40c18541093e5262013c28f20da013c84b8025004e29641c190af0ade014c139900a80a700940298a650df6430c0008e3b055602fc0414053851e41b40128027053a2962027cf89094252c4012802714b20c1c7c484a10d2e298c02781d902c6154c2dd88a910b20e2c029835d121629a2029ca5906b2295a027c025004e29641838f89000238ec147906d1b4a36a40aa816b02e205e40e48f35148600a40388d7500a6299c534900b0e7e0cac90a40279f120f6c0008e3b051e41b401282ab0396096484b8027011202640748ecb013a0b645cc82ad216e110403986fb09a2430c06d804f019d0266044802704b2425c1ed837d000238ec147906d004a058c16f815920163cd413a81a10add022612c909707b6000471d828f20da0aac34b81db053e180c0b1815917c63cd2013c28f20da075c12c909707b60df40008e3b004a0aac34b8f0b01c6058c0ac8f3500920b2c0d090cb1d96009c154934f03b5009e04c80011c760a3c83680e300a2009441a8833116e1f9c3f7844f004e032c86183ef08f2088a000c28f20da009415586970112524486181db0c26000478583db070a402ca1f882f112e3e2412c8399212e0504227822f291e432a000c28f0d2e0aac044949103b6430c1be803f20da00940b68ecb0ade055c84b812b03a609e41c292a9215e402c1f7841304ca42dc05885ef000105b601f81e3013a2e64a2f957b283e0dc40e585c6811305cc805816d00ba0a3c044856f055600fc012869714ba29341f784132186) (ReplayFast.packedGroup 6 0x4d600f850f0dc20662070c08f0a16038409a8035006e007c047878d0f6a0ca40af81798a2a02a20afc035006e517400f4135806a01540708037003e0d7409a8b590a8e166c36d41358a16023a070c035011e1edc0ec408f80aa023c08787bb03960d54668408f806a1e3402a808f0f76073463880e102bd023e02a808f18e20a7409a815f8c462d7a09ac055011e31c400f81c9152e2c0c87280ad9152216449c408f80aa007c4f7835d06aa03545af85af0322072454b8b03053626942a98dc110ae166c2ce918b18d2315c93280ad011d035602a835506ba007c0c58623266620542ce91c118ae0d44348808384760002012c0350f76009203cc7b7006a015401b8b03054e1dd44458cd480ab00d406a81351836080401a8079138204d460d8a7d1e2e2bb406a8c23032216bc041801f02be499444e9171025a1cc4605850d22aa011c02a8bd882bf00d41d580ad1a1504d601a8083003e04d461080d51846151c2cd845917b200d403c8083003e04043da8b150dc2139c2164135806a020c00f90ef1142466403c813502022bb453e935b172504d601a810700f2064409a8c1723ae020c00f85470b36035461189c108b2070c5ec4135806a01e4083936d0106007c2a3859b01aa308c22084b708b22f6401a86e109c210b206ac03501aa01e44e08191034a36140d340d5806a03543d38c2081ab00d43d48079010604d427381990ef6007c58a81c915da499444e8165032216bc4e0815f17b20ddc144899d017a1a5c4b08487182e10a42cc84f701aa1af447e415f806a020c00f807903922bb493288a12332224c0c885af21e6057c38981070f16302c503809f22f6323c6dd413593fa01e601a8a7d1692020c00f8135184614549998c1f0b36167460d8c170d2201e46dc4135806a29f45a48083003e1dec3d487a7183e30842a8865117b2551430d869709160662041c03501062d2401b8aed026a1edc61087ab249a308a041c7b7006a1eec60f8a7d1382080c4c3835703c2010c05781cd184204643d58c230e6a020c60b8cff02f2325488c897109c614fc885829f0d0a1a5c4624179817a25dc2538198810700d44e08082829f04045af410f806a1e343a8810f0d8a1f1a087c1d703aa007c087835d1eee166c0e9410f8f1a07540c481d7003e4d84038878d1b6e45a40ca810f095a4ddc01a9169244206540c9811f1b6e12b4982817d001e463c0a7837b0e360b044bf410f860e0c940bc8a6d0542043a0ebc10103ab4eec483885906ba464c4d28a3283a747e45ac408f8966066200fc01f18de023c3d38c6c811f00d460e8a9306aa00d40478b5b183a007c637877b03160d6c6728bed0f52186c0c288770331023e00f8c6f152604043d487a715fe0614636808f17da389c5d4408f806a3074549801f18de1ea40c282a702022bfc0c88289011e1dec9b3835513e2386a00fca93006a074c0ea8c6d183a44e400f8b5a83ab00d40e98c1d2776241c42c810117962d6a0e9c0350eea30741ae8aff03a60bf463641d3806a307457f835d03aa2d6c0eb81d317d9075e01a8c1d0eea21220eac035183a04d427841d3806a2bfc60e8373012627c45d48315064e38aa0e5c29b053a2a520ccc19918ba072c3db8c60839700d40cc8c5d006e2bec60c8319151e1eec62f82a70f5652d46314199806a074c62d8a8f0396318460c819915f60c642d8812d0e62302c8bd878b0ef64e5c63141d3951e43bc4548859006a072c6308c1903322bec18c8680833306640808b56822b160408a936c839700d42858c5b183243bc4548859151e1e9c6f58c62838701d433d4199806a06b42d88c19072a0664631933328ba167462d8c4f09e604b4398820123f21a441da922111620d5458d4199806a30641ad85b10f4e1ea46308c5f0aa201c454784e70ca213247c88be8832f41a470d83f920cd00fe01d803f1121063e0138ff7043e3eaa062c15b27fe100406282f08307224441087d282ff00d40cc84bf1a4d05ee01a80b30992043c0bd831719260ad459d88a306ae1ccc46892b70d2e1c820bdc17b147230220bdc0350166043c0bd817f23f20c3a0bfc10f01660a941ad80b309920e3c705867510aa215c6008bf10fee23448c586bf11922fe20bdc4c9054a18ec2a88071069e19fc6dc417986c605ea087ca57021e1ed401a8b8102f22e2c0bf8b9106ba02cc087850b1712166c1aa834082ff1e9c087417b88fe0e3a087c03502f602cc5c7817917162e0414d810f02fe1a9408087a9165601c46d5417f806a2e045c787a9296a2e420bdc03502f22e2c5c08b8f0aa23a3445488590d0200d40bc8b8b17022e3c2a88e8d11522164352810117962caa0bcc035170200dc0bc8b2b039a1edc19a830f0f7602cc52b82a7021e3db20bcc179170a16c43db8411171d05e60bc87b7171d05e601a817916562e043dd80b314ae0a9c01b8acf115e1eac5c84179806a295c3dd80b3006e2b3c5c0898f039a080c4c387b722c60d5c5c78407170505ce0388f6e82b305647b781a11e4d021679390b101fa0b0482a40058fa615bc70d8051017a021451381a11e4e42c400282c720b103d61638277058a0ae4838901920aa3c9c07e826c81bf03d406f800082e3155c0e191370f1244d423a406b806a078c0f3806a82db059c0d4416b95a2032427f822d028105a6a5389b88007)) (q (ReplayFast.packedGroup 6 0x529c007812f226e34c401b80792936529c38094a3041a526430681d1008a44dc35886b304622dc415b816b01220fbc38180ad07960bcc11087410bca419a056c03500be0a5c833907b20ba025e1bf817e80f300d4a5194a7001e5264306811f008a526c0f1803700f201d4192818d05a202b43d480350796025c375816b038e0a32056c035041a0dd417986eb05160f7c0e3816b027901e6a5394a3001e018e3d48059806a339c1bd83ca80ab12f4a449403036100f637a82f0804b0d640124031921a0ae409d4025861a423a00fc07900c6009401e8b5d003e274c039401f804a1eac02a803d015a31c42ac803101660c3439b8359003e072c02c4031807a01540318b5d004a06440e08289039a007c01880bd152a06f409a81991ad62692018c0250e9600f402a806316ba06440e081cd06ee240c34b801f1a1a01cc14480bd0b5a04d40de92650332139c44e803102ca0e043bd84871b364762056c7a70049018e031803d00f2009405687a718e102b603c803d003e015454a80ad00e6062c1ad91f918ce237c5d540ad80aa007c01e8079004a1dec04a912d113a1e9c8778c7118ce01c40968d57011f1cc48bd924a80f31ea401240638f560096031801f004a00f43dd8c7280c7057c012803d18e6003c03180550f6a31d40b98a9905422eba031c025153201540128b6102022c140318c75063201e445488590d0101e6012806318ea04045828553007a31cca6c8c9318b212cc7a8819880c7009401e87b518e500f6031808f00aa0a74057805500f200f41ac8101015a268c2648b03086e4992056c05502c62a5c18585530e6e016203cc055007a0d6403c8063149202b400f89a30f4e2d7a056c7ab00c500f602a8355007a02b400f805514da01e459f806313a62b842a9840306321e9c5f840ad807a01e459f89ad070e018a03cc03d00f229b403c8055015a0fd454b80af8f4e018a056c08f00c501e60318079011f1eac00f407980aa023c1af89a300f2018c3d380ad23f24cdc634408f80aa018c01e86c50f56007c3d3817a80f301541538063007a1e9c03c8bf103160c2c7c7407991a60152031c0251532009402a806316c200f45f9813f09e10196025940880c700d40128055053a00f45f98063003e00dc0f087b7160a041c63a830b027215640af91f480c7009401e8bf300aa04045828a99061604e43f08bae807b00f4362802500c6007c0328b61153213247e986e1160a139c3148bae80cb0154031801f007a00941ad818b15320d541a64063807a009402a8063054e2a62031c03500c6009401e8037160a01543e887b718e9018e012803d234a2d8201ec0550f56007c01e806300ca1e9c54b8b5f09920d6c22a406580c61eac01e801f00aa154418c806514920d54201406580aa4e64031c7ab00c600f43bd87a700f22d7c0328a9680f31e9c3bd803d00aa007c362855100f229242c282a71d1a228c46886c52a8a446c8c340798f4e1dec01e801f0d8a01c430d865d065e0664273863b09623e6a032c0c3015d018e0328063006a1dec01e801f0d8a28cc0ec808e80c700f402a801f0d8a018c05a8a490b0a1e9c5af8c931152216403c40b5803e01c43bd87a7152e02d48fc8c68816b1d2c00f859b180a02be30d819880c700f400f80b500c602bc68c40b58ef61b14047c4c91dda186c2734065807a023c519801f00ca02bc52490ef00e2018c05440af913a44b402a80b51491019602a801f00ca43bc44e912d0f4e02d40a740658e9616b405484f30ac2048405784af00c902be0a484f30e9a02bc08b89ee815f46d4698860b0f02186a047c01f0992023c44288a91d1a0f1c2888573090a28940cc40ad8f4e2c0a047c81d10b2015405a87a7007a2d7c01e805500f301e418b8b2e80f31a0402a403d851202f468681910b5a007c3628981026a0664273803d1466499444e816502be366c4ce86970d7a204201ec055054e1b144c084e7026a0a241bb877b26ce00f483a403184e209f4018403d80aa0a9c362898109ce04d4144874b133a17cc1388031a03e0ce483440258062007c3db8055004a01e454b84f5007901e601a807900aa00c400f8037004a023c0568cd9061a4acc57040ad804a347402a407980aa4eec4838859120a452c480889306ba1cd401286c50062007c3db80790632441c04a815d13c501e601a8031003e00dc02a816317962b1a012c05500f200c400f878d0f7600940b0829b11a901e6018801f0f6e1eec638403d8062007c3db807916bd00c601a8055006200f4362878d040202b487790e5015100f602a80310b62043c047803d0eea02bc54b80ff25662fc2057c03d00aa16c40878c7101aa2d7a01ec0350f6a00c42a9808f0f1a0804633945d0b362d7422c8ce0806301542d8810f006200f458187b500e500f601880550b62043c3c68189007a1ed406a403d820201542d8810f0f6a2d7a018c0e100aa16c4087808f006204044be8b5f259e24ec8b48db70662165c395803d091900c601a80e10d8a01542d8808f0f1a2b1c3ba835d040206449d68afd02c60494057937d0b361164264803115c202f40df40e18d8a0384a2e817881c300d43c68200811f023c3da8055039603840afc35500a9038602a80e1039a007c047877506ba235c1c6869710a2215c8b8918b0f26144c2dd84a10f6a12e428789310331) (q (ReplayFast.packedGroup 6 0x142c05490ef115221641aa87de8023004402a40758526525a008c01b00ea29541aa8010812b01d452a8951022901d6069801b035a02540b1810700aa47e4054835500e9041e069809502c6062c00d835b157a35343da80a918062b0204ac1ad157a05540be801b012a44b444e90ef01e7020405440d3803616c43dd803702c2058c069835b012a44b44f040d38036034c2d887bb02c200dc0b187b71a3a0152069c03702c6006c4a88a5504361edc0f0835700aa041c2ac91a514f60d5446e40b387ea52f405940cd948a2944525863b1045023e5218a5707ea298a040c7311b72355c09b846d247501d600d805f01ae0c5c1c5917910a2293c6b88abc80e3152c3a8817d01a20204018818514c61aac53a403180e21524a4b401180221c4c3a8810101e600c48d2821b026a3542018c751006204ec018801b0202058c084831b0ea2003c03a800f00221c4c95983ad001e00c400d810102c6042418d80110e261d440478191248a034c06681f90fb203040e9803b008a476c55a4031820200c43d4806e80631ea40184075826a023a018c7510202042401880110e261dec3c58163063604d46c589fd0ab206442d78f79013e074c08385050166075c49040318322267492283af04e209f4141803100ea2ad40e3938a821303cc0808163029e247418c821b14c604244fe8a5f02a629942589265115221640eb839082a71ea4084c10102c6054c0a740f38202058c1bc801b02a60dcc1bc919d00361d4408081fb06ae058c07985b10f760584151911d0a0d03ce1b9813503f60de409d800f011f0a5482c40118ea2023c0bd8011006e274c09d4011821203cc047801102ba00440b18109011e15640df899a82f7042400880f3011e057434c8a5107ea06143d5816082bb1a640594109821229a40798a57002202040ae803714c61544729415d81e6295c0848a69247a058a084c011011e29940798a570212290c3d589d313fa298c0b18a5f096243cc8a392648213295c1fa87ab14c503ce00880f3006e46940b18109111a290a084c01101e616c404781090d320582084c7ab01e70044084874b06ea240c0ae83070632187c0b1877b12aa052408f8e7505aa015c079415d811e075c084874b011e0dd448186c1002205740b183252a3e09ac82c415d8722215c8c5815d14c6299452f8173896249920aec39110a6224c3af863f0d32007c0c292851a2d042604787510275035e5318a6928ba290a047c0d70f76003c008810902ba1ea402b808f02c6054c14a90710f1205320a9c319239a29a2047c325011e0b3469f8317055e0834534822f02a50576083812d034202a47b788bf13ed042606b800f0f760044079c109011e0c5c18c8a6302c604040798db682130c940e982c9058a206206bc00f00221d443d4919d0102023c09a810123f202a42a5876111e621640ea838a811f426c3c4872f0f9a5264452408b858e0b140454081862e0c3452b4057808a529c0f885cf0e5e20840e8401180361ea40a7801b027e015c0b287370622020406b817f0ea2034401b811f02be00446c9815c810305940a7813f0c761d4400f865d01021d8c01b88f102be076c8c5933d0379015e0a7813f0c76006c3a8874b06ea042402b808f01020344192955b1b6e547c89f84ad03fd020604980811c71023e00d8751011d015e00d837502fe0b9440685ff00ad04260a7813f0c76006c3a890c70cba023e04780d78f5601ba047c0d129c901560478ac30f560152047c055006e058c3dd820b02e6035c0478a7906161ada047c055234a01543dd820b02e60a7404740d780aa25240b9835706c6086c529408f8c46294a02ac1730da6015455f8173011e0d740bd408f957605cc06b81630aa6023c02a8abf129237041c6859b0b3a215c0548aa32316061c070935f0212499206bc08f01ae29e44a48173022a238452940d781ae015455f81730c4605ee3d48ac2811f0d540b940558d8a04ec0bd80550ef6058c0b98a7906160a7455d83551a86525c08380a9011e074a02ac173053a05ec0b186c502762aec1aa8cd714a606444ce837705121dec34b827d04e201548328d7920322a8c3f6834301322ab482a82c1096222b4947878a82f72aec0bd88a910b205cc661817306ae49241ad8a5282f70e9487780a9003e06c44608aa282f3079c0bc815d099205ea105c5b102c21e9c55f42078ac6107201ac03504cd080e01a83d6811300d40444201806a0982068c03501a100de01a803680bf00d402f401b806a006a037c03500dd07ee01a830e83f300d43e04081806a02020fac035040107ae01a840e83cf00d431e4007806a001a0edc03507e5076601a857c83af00d45ce41d5806a339a0e9c0351815072e01a89c8838700d48a741c1806a12220dfc035085d06f601a883c833300d45cd417f806a24a20bec03503b105ee01a8c2a82f300d46144173806a2a220b2c03514d5057e01a8a8482bb00d453f414f806a296209fc035150d04f601a8b96827700d43e34139806a2d4209ac0350669049601a8c48824300d461e4117806a312a087c07b07fe007207fc95902090386348800f01ab44dc0a640c5833a26e2061c0b5072a118205ec0a10cf102d627981f30f9d02be16184e4815b031403cc421003d018e08f936d001e528ca538063006a047ca4c860d064a0b44a4d818d2946) (ReplayFast.packedGroup 6 0xf3201ac28f294e004c0138069013e0054117808f033a00d401b923922660f941038041004900d6a53822f0069027e00885a90b5606ec6ce4069851e529c0348d35046a35ea034c08f033a01a420e8ced0a621e1c04f4069802a023c0d0819d08da02cc1e74015811e00f4147801500d10256161813a80d300f4008802300cf2c84018805b813a11b402380ba804706840ce846b0dea16fc06284268027023c0d0819d051e008c6bd8d7900b600f40338013274a11b40624067807a005629685bd0ad215ac2ae817d07aa00c423586f5015e04ea009c08f007a067417081e500ce0024009801507ca264c21185430dea16fc303891b12c604ea033c62d011e00f4147819d05c207940d0952b00ce02540e6924506e61b8404e806908d61bd427240698062067c236804707aa181c0348959262d0256008817d22b616fca1d8b2080cf06843ea405ba94e023c0d08c071a7d008e04a822f051e529c0ad808f045e008c0309239039205dc01d94df0342529c00880e700b611b405b88f5046a036c779405b80c248e401b803b29be0a3ca538067083a0f8447182e928761b8c02d828c80cf47e41e7402383ca023c0d0819d002200f405484a101de18640188cbd197e0274033846d008e008a054c08f007a0a3ca5380a902b5008e19e83d50c0e0b84011853f07c603fc98b40a98342067423580a9018b0f54059c789262d02a623586f50b7e1394667819d051e3bfc72d87870a4e15ac09d86e502fa2acc24788f6807b007c503803d006211ac265408f851e00447b7808f1bd22b7404ac6f503ad023e147811302d21ff2040c13b0ed606ca03cc3ff20cd009e013818f201101d601e807880e341a483583f720cd00f6377803c80df065411985cf139901b636586c720d501ae71e90b907fe431202fce03200a0ffc8044055818a15ba027d0670bca41fa018c42105e2007a012c7d30e4606d200dc3ff003d004602f8055009e020400d802502c6040400887a913da47e406880a900de0c5c1aa8030809f00940b1811f0202006c027808100be015400887a913da01b42b5806b234205fc48b80b3123901b600f80110f52017c02a865d00da530c68d406d8036020400887a909d212e47cd406b834a1ddc173890e80370044035801b00d901be01281630392020402f8ad680db00940b191f9015201b40e4805f01a200443d4808100de0152036c0110f52017c035802502c6020402a811d00da057c09f814f023e006c0de877702ca166c00f8737062234e2036c06b0022006c02f806b004a058c08e80110f520154036811f0eee007c32e828f03ae0d5431f906a80db017c01281630102015400889d3011d013e0128163028e01b4027806b0239013e01281630286047c0a4804f28560c1c8fc8081002205143d4805f00aa27b46ad8071011e02cc0664071804a058c8fc808100be01540a2801102921ea44f68d5b0286047c027942b060e04fc0b28179119a053a036c04f004a058c0a181450292150429f8535010200442d6816703b250aa027c011004a058c0a281490f5214bc040805f00aa1dec0f1804f26c601b405480d100df0d54038404f828e243c246816d034d009604080110f520254012804f13fa0ba2027c011012a02043d48025009e27f4272404f810200443d4804f00be01540aa806f063201d409a909280eb017c02a8155010200443d4835500dd013e03a8025012a064400880810f521dec1bb815105124ab4159827d009e07cc25c851a80eb009404a805f00aa055404080110f5201bc4fe837905d2139403a8355215501d600885ad0ef602540c8807506f202043d4802513fa0ba4272851b00be01540aa806f06aa40d41a1908903d20b3c27282e90412027c6c64075804a02540c880110ef616b44fe8379080a137a012c01101021ea4012818501a601d404c40d382aa017c02a808100221ea40378355012a064418c877b0b5a44d4284851d06ae45e40544075802202043d48025030a034c0aa805f00aa01bc1aa809503220c643bd80750f12035c061813703420b140548ebd205208e4a4b40d781021e2404a819102aa00443bd85ad03a611b4716850d15aa02a203ac78b0002492c16380a900ea052a012c15500be015404080110f5201bc14e8355012a06443bd85ad004a0a3c6bc80bf0b3222c404c82c7058a1e2c23281d2804b055402f8055010200443d4806f06aa0c6414e839110ae462c035809503221dec6c587ed06f2006c0128a7502e629c2069c01100d602540c881a30389025602f805502aa020400887a900de0c640be80952976293c1aa829d292e03ca04ad4bb14a102063d5801080bf1e9c008401b87661decaa288eb12aa1a4c3c54011812a015402f8011003604048c9816280bf017c008809500aa034c00d928d120e216404080a915de035a040c0d323f205f404040958022034c04a80f90a1602a40839259124a293a083c01101a62914a2e8a7481f3025400880d3003603e453a818114c503e604a801b0202092c28580a927ba43bc4548859071e1ed40eb40958e56034c285832701521ed404a80d7020e04240a4818d023e03e2084c01b0546034c0b1817d062a0a3c7b641078022034c0c2945d14a1025639580d3020205440c883271aa21d0c17f92450252475c0e98b9905a90046534809502c6006c0698abd0022)))) (q (q (ReplayFast.packedGroup 6 0xd247934025800a001c6bc800b0079008e23585fd0de20432010c005000e11ac022860901760e5401086f10d2a040c53b4021800a001c1ca846b008a02ec3048011001e35e437a8a76800b001c0088395004e00845138133000900860148007029a0e5401380252936035402d801f20ce000483585eb1c3601140108b990dbe0a0c22084d9032641bc01c845303d6184c43287510cc90016014901903be386c06a9067005a0e9c003814d072a009ca4d805b003e41ac0228021002200bc513825f00a2026c002844109b2114c42e87c901f6067405b81eb1992042a002c0292032097c04d8e1b00a2004451381df01aa419c003814d072a009c012949b20d62dc40d0812f006a00140b5949901ea173428f8204800b001c0148e1b00a2406406a9067005a0534a4d805b20d600140438601004603f415c9054806b386c833802d074e41ac3f187e50f92217c04283bc8053001c0a6949b0042004400782d908d208fc12f80e30081009e0a68011000e35e405a8026804b00940a68029006e44dc8358ff7000200d40889066806f0534a4d80068053000401a814d0042004400380e304be0b64013d49b001d009600380530299008600380111642008401281a10002009c3d287d301de09f47938fc320de09d401485f5156a3fdc40f9454804f001ca4d9137006100966f480ef1edd008601283ef000e0044590800120d238dc0108297047640d413e90bf04ea401c9a2882f112e2854a4d90ba804b001c000801f004a08ec0138d9d1b3600840299034804f0004012823b0022001c0778cbd197e38440998de8804b00440128b21000e41a40cb8e1b098a0b4c03e80e100e600dc0c24025853e131c834402382b2416200bc3950b85001e0088017000e008c37a8467004e110403489b1004a05c40338799036e1e6c3c388f9037205f40cd815523f2269c02f9067161a3c9a02fc29b053e0482012c4a10b7e52cc0748e708047004400389b10ade029c0b882ec800f017c00889b1000e15bc13a80250002009c00b86fb00460864065405f802226c4003856f014e19e4448801700be175c067878b006606e42df817d09d215ac8fc9077084e1dac32a405f802226c4003805f0add001e00889b1000e019c9c540078022009c00380699af203a467140078022005c3048027136201a43cc806b0d2a1e24170806f053e03a40038e710f6e1e9c0dc818902f901be0088ea901622fbc5c6819b20ee269c078400780220a6c14f80e91ce216fc003406d85360a7c092406b8dea005a034c011002e1bd4a0540279362386c6e980270472000470880678ce2017e0538232801f003c0eb4053814222c4099806e808300043d2823b068e3842007c2970062010465e8cbf001e1bd400087a50476011470880a104ea289c0ce86790e49010614b803101c6003c37a8001049a08ec020805317320bda029c4db04ea014c00f40419e0a3c2412f8ef307fe0d1c26d801e807b11ac6678040802b396c3068014807301b483786d52189003e00786ff00721bd40a640398f76008c007803d007211a426d801f1bd23e1c1ff8f82807b008c00786ff007211a426d801f007a016e70d807920d500f600786eb004600e423484db003e01ac02f845f08821bd4362803d00b632f465f8e11014207ba02dc0010cc64d14414889b00a6016c6d08d9f0265016e2f5868680a740dc1ff9032807b003c37a80828073008c022800f0dea000437586ff0d8a0d1c01c83ef006a00f43938ff6807b00f4835906f0bd614ea01ec23b0022038c95d8ef88073007c1fd84e100be01ac23c86630b6600d670d823b1c21008e00786f50dfe000401a801f004e004437f86f50002032c1ff803901d2008c76240398046419a01ac001019617ac36283ef0022009430b864511661a9c0ee80279c36094c6e940259c063fdc0748e8e804744dc4484013a92a1662007c00f006200445908017008e0274009895703c6183c380802307f641dc2ae8425132614fc1f28193023604144ad870d0d51008e07080308027003c0088b21002e004c0298700802f005c5758c2e802f386c71b80ed1ba5005609d877b0f15004e04780130dde00542fe819d051e005c6bc82e2802f004c37781d6802b0a3c00885af0b5216b46bd8ccf02fa0624152809e80270a3ca538011002616a42d58d351af6368410f81d705361bd40cc813d09663672009c013011e06741478015002e008c012802703ae35e414c4027851e529ca779035203240dc7db821f0071009623594ef005601a2011c017002a023c01e802508d6008c272852d0ad615a404a817c804b0a3c0338010802f023c0d0828f002207842de85bf004a00f4590819f22b6005c0fe4025806e48e404983e5040e54ec01a4015802a1bd4147801100ea016c5904015811e0684a53801502ea34fa00bc53109e60f5420e4015807644cc9bb4013811e067414794a7045e005401d80130a4e14a42de8177112a48e4899809302fa005c2b4841912ca4ddc0e18099222e0092009c015051e004c117802728be54dc00a8027012600dc503801f051e321c0eb8070804f005414794a7045e009c23586f5199e16e4034c03b00831e1c94b4027811e068401383e12a76107401ac46d0f120f42013c28f294e004c0138069013e005401d822f002200d4236841d0b72056c29e81bb006e) (q (ReplayFast.packedGroup 6 0x802002c28f000622449c594950262049a001c00f0006002421a800508e611d426680070f9d001600485ab001e00144cf857e800b000c00484350b561e1c640800f03c60044147800501ba11c402683de800b00243c38003051e003c0fb87ed0322001403d87890d1619fc00d800d0022128426784cd00d604ec012801f011200741948db707fe0ff414f819b2ad20d3c4d388cb0f66329a004c01b00061104007800d000a00441478015001226542df81710276139c3a883ef03e60084345878700d6117400b879900f61e6c00e8599005a17dc0cd83bb134e1c12010c569051e15bc3c582ed0efe4abc045800b269e183c32f4009801e0a3c00487870f0a15bc05382ec8013000c00780210012267c0d44021851e05c43c54009954e00249f240158006003c00a800f000600840d4899f019d00863c387d68037078c3bd800f051e000c3d581710f161824345891b0f4e16b40088021275a07240c881d301860124096854503ee02fc47c87d901ba006c72240218ef6003c14780030f5605c43c585ad006a003c14787ab004a12640078003051e1eac0128db7001a05c48da8155000a1dec3c5868b0882004400a806b003a1e6c0cd89a7161a017c18e40158b2a44dc2384003801e0034008828f00061824a05869525a21e640fb866f05c200543d387ab0042009c06e9311014a282c0dc817d01b615ac02993c4804f000c007828f001a502c3cc81f70c121a5417080150f561e9c0108053032200942b594871dfd00960be81b6802b000c007828f001a502c00a80250006003c147800d28161e640fb86090d2a0b840ca819300a60054337878927224b440f184e5027601dc72d80490ede074c01380f6804b16fc0db4015801e004414780dd00060034a05879903ee182434a82e1000a282c0dc878900a6066c5c6801d134e017c07880b11d5e336c66f82430982110c22387b716ea32a40d78caa8007003c006800500220a3c2b78037002a029c13e86790006009406f80eb01de3acc75a86c9019e064413c81cb1d550096007828f004a16fc0d540258006003c147856f002a029c33c878b001a1cac09d4003801e0a3c2b78015014e19e43c5827d001a1eac00180d90be644d42a0853d092e13a40d582cb02fa0b1c8894015801e0034008828f01ba26542df80250c06183c00a4025801e0a3c006801101ba26542df80030056165445386c1004900ae0078011051e037400689950b7e000c2d5839d0ade00943bd91350b3100960078011051e037400689950b7e13a40f1813b00b6014c72d400f851e00941a38a0b051e00440028025068e2e640068065028200ac4a180450176028c0f18b71121e014c2df88a7156604ec72d8603001d00ae015802901ca02e2012d4a7072a528c022800500220a3c4a18141004a1e1402a872508c6006c00f802b00520fe4027402b84a203bc8cf4025a9460a3c0028141001a00440e8878b0ef6009411b825101de467c4dc81f508d2068402f904309fa04ba012c78b0ef60a3ca5181d1008a0034012801f269e44dc9d3804f09b204ec3a88adf0e060b1409740258f161dec00683ef004a07d43e74025a9460a3c0028141009e0ffca4d84fe804301a4020401ba69e1082006c02b00620a3c00d802f004201140128b71121e02ec051834712860e542cc8785026e526c00687a90f761ed40318057058a04d497a80c102f9015e0178005019208340b581fb01820ada012c02b0042528c0158021051e006c0028141004a00f63c580398e26015a018c0e100a500ae147801b02990096147949b09fe164c89b88d9004a007a010c01b051e001401b802101c200c44d48a6f003e0ffc01e402180360a3c00280371122014c018856f226a00cc3dd87b5005e004404587cd00421bec01e83ff003e00ac0e9817d0092066c08c867b03f500ae08f89ca8043001401b856f1122037c06e803901de03ac13c801f1d56031c04b401b851e1a4401083950f761bbc37a802b2716006c00393870afd00ae14794e7140e010a010c6ef0d220a3c3dd86f50056014c00dc00500221084010829b049e080c00d402b8dea1e1c1ca86ef0d2200141478045068e3214029802b046e0086210801f00ce01bc0108e2080df0fdc2008e1e80cf1084033801e8087108400f800500de010c03883f91c4609246fc40718f4241f2037c421003e0014037807108021dc401040718f2e0012037c3f707fe07b2035c60708ce1a52034c005003e0feca05810e80cf420471183f920f9016e0e0813b0c9e24d2029d07707121022028c28f1371012e65b85b91389010e7f3824921010106304940b0d2a33f40e740358ce231440be811f0afd00c6018803502ae419a01ec6f302ae0cdc7644039800a00d41fc80378256089412040358062055c12d907e80633ab476a82511d89006e7698dd51dae108400d4029842e467a013c56d02461f52012c3ff009e08dc128904280470c942ec4021a0f60ffc840400f8c3a24d43c5876b156616fc09d4007a52a04b48fc81d2800b0a3c003800512ae003c01880050bfa00440108005000e009c0128d7b1af2008c7b74027800a001c65e8cbf004637a2012c0ef15ba36746cd8023833a0b8a010c6ef0009003e0088005000e0084011800f20ce1bd40038005004641ac7e18e1b158a11ac02586950c0a41c401280bb0086) (ReplayFast.packedGroup 4 0x140284007851e00140a694a3000e1ea43dd8005051e002c3c2800d001e0024002828f000600fc080808c801301640118008801f0a3c002800b000e1f4c15f800f000a0a3c3e987bb1b62018c0be400f851e000c00287d3001a0afc01f936d011900360058007000a0a3c3e9803100062dc4030805d00fe4e9a005c005051e00f43e9400982fa26e2003c005051e1f4c003877b0079001e002828f0fa6001c16382b9226e075c16281d1009e04bc218800c800f04ec002828f0fa600440038009001626e40d085bf0052131c01c8005051e04bc3e981d10e0644dc027400da0ae40541229054801732d40928623137207345be4009800a0a3c10640078276000c002828f0fa65244008829b053e01b408b818900e6006439a82cb298e078409c400189fe0004835823b206d00160038671046602ac0059135051e00143c393e50262004a003c005051e4e2c3049453000500166ef8005294e0262002c003007602ec14794a70095000e147800d000600140038009001e04342fe8607008616fc50580051bbe0022007c009000a000c6ef80988013000c147814c800f000c14780070efe1e1c0c14007800a000c006828f029a377c00380990bfa0432003c005000600341478ddf196e02642dc9297008e02b472d8c8709ca3bfc09d856b13fa))) (q (ReplayFast.packedGroup 2 0x1edc00085a70f621f4c04087850eda1da4a7788e506c21d54196846318ca024424684328003001c00287a7051e00bc00194910e561e2c05e8001031a045402c4001800a001c395878b017a000c50184410006524400387b50ea20014147800100120684097872b03a217b489b81d7009e13f438283be8013) (q (ReplayFast.packedGroup 1 0x44cc33c4009800a0a3c0008891000600fca5440078002001414788910066000c01f816f2a5a52a43c5400180060a3c002803f005e0e5400387b50f4e) (ReplayFast.packedGroup 0 0x1414780010ade000c00380090f16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35301 : (runProg 6 (evenMask 217) (s35301,get4 s35301 0) p35301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1954 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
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
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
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
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h29 h64 h72 h78 h84 h87 h90 h93 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u126 (R u90 (R u78 Z1564 78) 90) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35301 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,Z7527,(R u1 Z3 1)⟩,⟨(R u87 Z980 87),Z4648,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1856,Z5690,Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z6796,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z161,Z3684,Z7673,Z161⟩,⟨(R u87 Z1192 87),(R Z4861 u72 72),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2015,Z5823,Z2015,Z2015⟩,⟨Z2737,(R Z6937 u94 94),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1410,Z5025,Z1410,Z1410⟩,⟨Z2177,(R Z6198 u94 94),Z2177,Z2177⟩,⟨Z2889,Z7114,Z2889,Z2889⟩⟩,⟨⟨Z614,Z4228,Z614,Z614⟩,⟨Z1627,(R Z5353 u84 84),Z1627,Z1627⟩,⟨(R u45 Z2310 45),Z6472,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3143 109),(R (R Z7362 u16 16) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,Z7573,(R u65 Z32 65)⟩,⟨Z1003,Z4712,Z1003,Z1003⟩,⟨Z1886,Z5758,Z1886,Z1886⟩,⟨(R u113 Z2604 113),Z6823,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,Z7744,(R u65 Z226 65)⟩,⟨Z1218,(R Z4879 u72 72),Z1218,Z1218⟩,⟨Z2049,Z5851,Z2049,Z2049⟩,⟨Z2804,Z6968,Z2804,Z2804⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z3988 u72 72) u84 84),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1437 u26 26),Z5048,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2223 43),(R Z6280 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z2973 126),(R Z7218 u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4300 u84 84),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u128 Z1671 128),(R Z5381 u84 84),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6584 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u128 Z3244 128),(R Z7389 u16 16),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,Z7612,(R u65 Z65 65)⟩,⟨(R u22 Z1102 22),(R Z4750 u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1943,Z5778,Z1943,Z1943⟩,⟨Z2649,Z6859,Z2649,Z2649⟩⟩,⟨⟨Z305,Z3806,(R Z7785 u94 94),Z305⟩,⟨(R u90 Z1342 90),(R Z4900 u72 72),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2065,Z6000,Z2065,Z2065⟩,⟨(R u87 Z2833 87),Z6997,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z533,(R Z4032 u72 72),Z533,Z533⟩,⟨(R u29 Z1473 29),Z5251,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u107 Z2240 107),Z6334,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3033 107),(R (R Z7298 u16 16) u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z773,Z4554,Z773,Z773⟩,⟨Z1768,(R Z5399 u84 84),Z1768,Z1768⟩,⟨(R Z2483 u110 110),Z6658,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R u128 Z3307 128),Z7424,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,Z7647,(R u65 Z117 65)⟩,⟨(R u87 Z1176 87),(R (R Z4793 u72 72) u84 84),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1975,Z5799,Z1975,Z1975⟩,⟨Z2681,Z6905,Z2681,Z2681⟩⟩,⟨⟨Z357,Z3848,Z357,Z357⟩,⟨Z1369,Z4993,Z1369,Z1369⟩,⟨(R Z2097 u72 72),Z6056,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2867,(R Z7044 u94 94),Z2867,Z2867⟩⟩,⟨⟨Z589,Z4096,Z589,Z589⟩,⟨Z1579,Z5284,Z1579,Z1579⟩,⟨(R u107 Z2272 107),Z6420,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3075 u64 64),(R (R Z7323 u16 16) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4592,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),Z5667,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),(R Z6764 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3339,Z7464,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3432,(R Z7534 u94 94),(R u65 Z19 65)⟩,⟨Z991,Z4664,Z991,Z991⟩,⟨Z1863,Z5695,Z1863,Z1863⟩,⟨(R u113 Z2555 113),Z6802,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z176,Z3707,(R Z7699 u94 94),Z176⟩,⟨(R u87 Z1196 87),(R Z4865 u72 72),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2021,Z5828,Z2021,Z2021⟩,⟨(R u126 Z2762 126),Z6942,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z463,(R Z3895 u72 72),Z463,Z463⟩,⟨Z1418,Z5030,Z1418,Z1418⟩,⟨(R Z2203 u110 110),(R Z6240 u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u49 Z2908 49),(R Z7140 u94 94),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z618,Z4240,Z618,Z618⟩,⟨(R Z1647 u64 64),(R Z5357 u84 84),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 Z2320 109),Z6518,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R u126 Z3195 126) 128),(R (R Z7366 u16 16) u94 94),(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,(R Z7588 u94 94),(R u1 Z37 1)⟩,⟨Z1007,Z4728,Z1007,Z1007⟩,⟨Z1890,Z5763,Z1890,Z1890⟩,⟨(R u113 Z2614 113),(R Z6839 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R Z7769 u94 94),(R u65 Z233 65)⟩,⟨(R Z1226 u23 23),(R Z4884 u72 72),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2053,Z5857,Z2053,Z2053⟩,⟨(R u87 Z2817 87),(R Z6973 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4010 u72 72),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1445,Z5055,Z1445,Z1445⟩,⟨(R u107 Z2227 107),Z6298,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z2984 126),Z7234,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4474,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5385 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6588 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7401,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,Z7619,(R u65 Z69 65)⟩,⟨(R u22 Z1106 22),(R Z4775 u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1955,Z5783,Z1955,Z1955⟩,⟨Z2653,Z6871,Z2653,Z2653⟩⟩,⟨⟨(R Z321 u23 23),Z3825,(R Z7791 u94 94),(R Z321 u23 23)⟩,⟨(R u90 Z1349 90),Z4931,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2069,Z6008,Z2069,Z2069⟩,⟨Z2843,(R Z7004 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z548 107),(R Z4038 u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 Z1483 29),Z5268,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u43 Z2244 43),Z6364,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3042 107),(R Z7302 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z804 78),Z4564,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1774,(R Z5405 u84 84),Z1774,Z1774⟩,⟨(R u49 Z2499 49),Z6713,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3317,Z7429,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R Z7654 u94 94),(R u65 Z127 65)⟩,⟨(R u87 Z1180 87),(R (R Z4798 u72 72) u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1982,Z5804,Z1982,Z1982⟩,⟨Z2705,(R Z6918 u16 16),Z2705,Z2705⟩⟩,⟨⟨Z365,Z3859,Z365,Z365⟩,⟨Z1388,Z4999,Z1388,Z1388⟩,⟨(R Z2101 u72 72),Z6086,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2873,(R (R Z7059 u16 16) u94 94),Z2873,Z2873⟩⟩,⟨⟨Z596,Z4106,Z596,Z596⟩,⟨(R u29 Z1588 29),Z5288,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u107 Z2276 107),Z6430,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u128 Z3079 128),(R Z7328 u16 16),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4603,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),Z5673,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,(R (R Z6770 u16 16) u94 94),Z2522,Z2522⟩,⟨Z3357,Z7475,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,Z7557,(R u65 Z23 65)⟩,⟨Z995,Z4680,Z995,Z995⟩,⟨Z1875,Z5702,Z1875,Z1875⟩,⟨Z2575,(R Z6809 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3719,(R Z7734 u94 94),(R (R Z190 u72 72) u84 84)⟩,⟨(R u87 Z1200 87),(R Z4870 u72 72),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2032,Z5838,Z2032,Z2032⟩,⟨(R u126 Z2774 126),Z6959,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z3974 u72 72),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1422,Z5038,Z1422,Z1422⟩,⟨(R u43 Z2212 43),(R Z6248 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2942,Z7158,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4268 u84 84),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5362 u84 84),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 Z2324 109),Z6552,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3232 u64 64),(R Z7371 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3527,(R Z7597 u94 94),(R u1 Z41 1)⟩,⟨(R u29 (R u22 Z1050 22) 29),(R Z4741 u72 72),(R u29 (R u22 Z1050 22) 29),(R u29 (R u22 Z1050 22) 29)⟩,⟨(R u45 Z1904 45),Z5768,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2628,Z6844,Z2628,Z2628⟩⟩,⟨⟨(R u22 Z263 22),Z3774,(R Z7774 u94 94),(R u22 Z263 22)⟩,⟨(R Z1278 u26 26),(R Z4889 u72 72),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2057,Z5865,Z2057,Z2057⟩,⟨(R u87 Z2822 87),Z6977,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z512,(R Z4016 u72 72),Z512,Z512⟩,⟨(R u90 Z1455 90),(R Z5200 u84 84),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2232 107),Z6312,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z7259 u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4484,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5390 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,Z6608,Z2435,Z2435⟩,⟨(R u128 Z3297 128),Z7408,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,Z7628,(R u1 Z89 1)⟩,⟨(R u22 Z1110 22),(R Z4780 u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1962,Z5790,Z1962,Z1962⟩,⟨Z2666,Z6878,Z2666,Z2666⟩⟩,⟨⟨(R u87 Z342 87),Z3829,Z7804,(R u87 Z342 87)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4942 u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2078,(R Z6040 u16 16),Z2078,Z2078⟩,⟨Z2850,Z7012,Z2850,Z2850⟩⟩,⟨⟨(R u107 Z557 107),(R Z4046 u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1490 29),Z5273,(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u43 Z2248 43),Z6402,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3052,(R Z7307 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z810,Z4572,Z810,Z810⟩,⟨Z1780,(R Z5411 u84 84),Z1780,Z1780⟩,⟨(R u113 Z2508 113),Z6719,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3323,Z7445,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z146,Z3654,(R Z7658 u94 94),Z146⟩,⟨(R u87 Z1184 87),(R Z4842 u72 72),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z1991 u110 110),Z5811,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u113 Z2714 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3863,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1395,Z5015,Z1395,Z1395⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6120,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2878,(R Z7064 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z603,Z4120,Z603,Z603⟩,⟨(R u87 Z1606 87),Z5297,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2298 45),Z6440,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3102,(R Z7335 u16 16),Z3102,Z3102⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z4612,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1840,Z5677,Z1840,Z1840⟩,⟨(R u49 Z2526 49),Z6781,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3388,(R Z7492 u94 94),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,(R Z7569 u94 94),(R u65 Z27 65)⟩,⟨Z999,Z4694,Z999,Z999⟩,⟨Z1881,Z5754,Z1881,Z1881⟩,⟨(R u49 Z2588 49),Z6819,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3739,(R Z7738 u94 94),(R u1 Z195 1)⟩,⟨(R u22 Z1214 22),(R Z4875 u72 72),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2044,Z5843,Z2044,Z2044⟩,⟨Z2789,Z6964,Z2789,Z2789⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z3983 u72 72),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1432,Z5043,Z1432,Z1432⟩,⟨(R u43 Z2218 43),(R Z6264 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z7179 u16 16) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4288 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u128 Z1661 128),(R Z5376 u84 84),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6574 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3237,(R Z7379 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3555,(R Z7601 u94 94),(R u1 Z45 1)⟩,⟨(R u22 Z1098 22),(R Z4745 u72 72),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u109 Z1925 109),Z5773,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2645,(R Z6851 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u78 Z291 78),Z3797,(R Z7779 u94 94),(R u78 Z291 78)⟩,⟨(R u90 Z1335 90),(R Z4894 u72 72),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2061,Z5976,Z2061,Z2061⟩,⟨(R u87 Z2829 87),(R Z6983 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4024 u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u29 Z1468 29),(R Z5205 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u107 Z2236 107),Z6320,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3011 43),(R Z7293 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z752,Z4498,Z752,Z752⟩,⟨Z1749,(R Z5394 u84 84),Z1749,Z1749⟩,⟨(R (R Z2459 u16 16) u64 64),Z6620,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 (R u126 Z3303 126) 128),Z7415,(R u128 (R u126 Z3303 126) 128),(R u128 (R u126 Z3303 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,(R Z7643 u94 94),(R u1 Z101 1)⟩,⟨(R u22 Z1114 22),(R (R Z4789 u72 72) u84 84),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1967,Z5795,Z1967,Z1967⟩,⟨(R Z2677 u84 84),(R Z6892 u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u87 Z346 87),Z3833,Z7819,(R u87 Z346 87)⟩,⟨Z1361,(R Z4948 u84 84),Z1361,Z1361⟩,⟨Z2086,Z6052,Z2086,Z2086⟩,⟨(R Z2861 u64 64),Z7023,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z579,(R Z4060 u84 84),Z579,Z579⟩,⟨(R u29 Z1573 29),Z5279,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u43 Z2252 43),Z6412,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3067,(R Z7316 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R Z828 u72 72),Z4576,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u43 Z1789 43),Z5663,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2512 113),(R Z6732 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,(R Z7455 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z156,Z3677,Z7663,Z156⟩,⟨(R u87 Z1188 87),(R Z4846 u72 72),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1996,Z5818,Z1996,Z1996⟩,⟨(R u113 Z2725 113),Z6932,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3875,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1401,Z5020,Z1401,Z1401⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6148,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2882,(R Z7098 u94 94),Z2882,Z2882⟩⟩,⟨⟨Z610,Z4214,Z610,Z610⟩,⟨(R u87 Z1618 87),Z5303,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2306 45),(R Z6458 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7353 u16 16) u94 94),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z959 u23 23),Z4628,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1850,Z5684,Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z6788,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3399,Z7507,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,(R Z7531 u94 94),(R u1 Z5 1)⟩,⟨Z982,Z4652,Z982,Z982⟩,⟨Z1858,Z5692,Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R Z6797 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z162,Z3686,Z7674,Z162⟩,⟨(R u87 Z1193 87),(R Z4862 u72 72),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2017,Z5824,Z2017,Z2017⟩,⟨Z2746,Z6938,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z440 65),Z3884,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,Z5026,Z1411,Z1411⟩,⟨Z2178,Z6218,Z2178,Z2178⟩,⟨Z2893,(R Z7128 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z615,Z4232,Z615,Z615⟩,⟨Z1630,(R Z5354 u84 84),Z1630,Z1630⟩,⟨(R u45 Z2311 45),Z6478,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3145 109),(R (R Z7363 u16 16) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z7574,(R u65 Z34 65)⟩,⟨Z1004,Z4720,Z1004,Z1004⟩,⟨Z1887,Z5760,Z1887,Z1887⟩,⟨(R u113 Z2605 113),Z6824,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,Z7748,(R u65 Z227 65)⟩,⟨Z1219,(R Z4880 u72 72),Z1219,Z1219⟩,⟨Z2050,Z5853,Z2050,Z2050⟩,⟨(R Z2809 u23 23),Z6969,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4003 u72 72),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1440 90),Z5050,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2224 43),(R Z6282 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z2978 126),Z7223,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R Z4304 u84 84),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R Z1672 u94 94),(R Z5382 u84 84),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6585 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u128 Z3246 128),(R Z7392 u16 16),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3581,Z7614,(R u65 Z66 65)⟩,⟨(R u22 Z1103 22),(R (R Z4768 u72 72) u84 84),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1944,Z5779,Z1944,Z1944⟩,⟨Z2650,Z6863,Z2650,Z2650⟩⟩,⟨⟨Z309,Z3811,(R Z7787 u94 94),Z309⟩,⟨(R u90 Z1343 90),(R Z4902 u72 72),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2066,Z6005,Z2066,Z2066⟩,⟨Z2834,(R Z7001 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u107 Z542 107),(R Z4034 u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 Z1477 29),Z5254,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2241 107),Z6336,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3035 107),(R Z7299 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z774,Z4556,Z774,Z774⟩,⟨Z1769,(R Z5400 u84 84),Z1769,Z1769⟩,⟨(R u49 Z2490 49),Z6664,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3308 128),(R Z7425 u94 94),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,Z7648,(R u65 Z118 65)⟩,⟨(R u87 Z1177 87),(R (R Z4794 u72 72) u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1976,Z5801,Z1976,Z1976⟩,⟨(R u49 Z2682 49),(R Z6908 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z359,Z3849,Z359,Z359⟩,⟨Z1383,Z4994,Z1383,Z1383⟩,⟨(R Z2098 u72 72),(R Z6066 u94 94),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u128 Z2868 128),(R Z7053 u16 16),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4100,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1582,Z5285,Z1582,Z1582⟩,⟨(R u107 Z2273 107),Z6422,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3076,(R Z7325 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4596,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),Z5668,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),(R Z6766 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3351,Z7468,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R Z7535 u94 94),(R u65 Z20 65)⟩,⟨Z992,Z4669,Z992,Z992⟩,⟨Z1867,Z5697,Z1867,Z1867⟩,⟨(R u113 Z2556 113),Z6803,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z182,Z3708,(R Z7701 u94 94),Z182⟩,⟨(R u87 Z1197 87),(R Z4867 u72 72),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2022,Z5829,Z2022,Z2022⟩,⟨(R u126 Z2768 126),Z6944,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z474,Z3926,Z474,Z474⟩,⟨Z1419,Z5032,Z1419,Z1419⟩,⟨(R Z2204 u110 110),(R Z6242 u16 16),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2916,(R Z7141 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4244,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5358 u84 84),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2321 109),(R Z6534 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R Z7367 u16 16) u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,Z7589,(R u1 Z38 1)⟩,⟨Z1008,(R Z4734 u72 72),Z1008,Z1008⟩,⟨(R u45 Z1892 45),Z5764,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2616 113),Z6840,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,(R Z7770 u94 94),(R u65 Z237 65)⟩,⟨(R u87 Z1236 87),(R Z4885 u72 72),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2054,Z5859,Z2054,Z2054⟩,⟨Z2819,Z6974,Z2819,Z2819⟩⟩,⟨⟨(R u78 Z503 78),(R Z4011 u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1449,(R Z5196 u84 84),Z1449,Z1449⟩,⟨(R u107 Z2228 107),Z6300,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z7248 u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4476,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5386 u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6592 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7402 u94 94),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,Z7620,(R u65 Z70 65)⟩,⟨(R u22 Z1107 22),(R Z4776 u72 72),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1956,Z5785,Z1956,Z1956⟩,⟨Z2654,Z6872,Z2654,Z2654⟩⟩,⟨⟨(R Z323 u23 23),Z3826,(R Z7792 u94 94),(R Z323 u23 23)⟩,⟨(R u90 Z1353 90),Z4933,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2072,Z6012,Z2072,Z2072⟩,⟨Z2844,(R Z7005 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z551 107),(R Z4039 u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1487 29),Z5269,(R u29 Z1487 29),(R u29 Z1487 29)⟩,⟨(R u43 Z2245 43),(R Z6368 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3044 107),(R Z7303 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 Z806 78),Z4566,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1775,(R Z5407 u84 84),Z1775,Z1775⟩,⟨(R u49 Z2505 49),(R Z6715 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3318,Z7430,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R Z7655 u94 94),(R u65 Z130 65)⟩,⟨(R u87 Z1181 87),(R Z4839 u72 72),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1985,Z5807,Z1985,Z1985⟩,⟨(R u113 Z2708 113),(R Z6919 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,Z3860,Z366,Z366⟩,⟨Z1391,Z5001,Z1391,Z1391⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6108 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2874 128),(R Z7060 u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z597,Z4107,Z597,Z597⟩,⟨Z1591,Z5291,Z1591,Z1591⟩,⟨(R u107 Z2277 107),Z6434,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3089 128),(R Z7330 u16 16),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z883,Z4604,Z883,Z883⟩,⟨(R u107 Z1830 107),Z5674,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2523 49),(R Z6773 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,Z7479,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,Z7558,(R u65 Z24 65)⟩,⟨Z996,Z4684,Z996,Z996⟩,⟨Z1876,Z5704,Z1876,Z1876⟩,⟨(R u49 Z2576 49),Z6812,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3722,(R Z7735 u94 94),(R (R Z192 u72 72) u84 84)⟩,⟨Z1201,(R Z4871 u72 72),Z1201,Z1201⟩,⟨Z2035,Z5839,Z2035,Z2035⟩,⟨(R u126 Z2777 126),Z6961,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z3975 u72 72),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1423,Z5039,Z1423,Z1423⟩,⟨(R u43 Z2213 43),(R Z6256 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2946,Z7159,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4276 u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u128 Z1658 128),(R Z5373 u84 84),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 Z2325 109),Z6556,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3234 u64 64),(R Z7373 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3545,(R Z7598 u94 94),(R u1 Z42 1)⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z4742 u72 72),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u45 Z1905 45),Z5769,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2633,(R Z6848 u94 94),Z2633,Z2633⟩⟩,⟨⟨(R u22 Z266 22),Z3793,(R Z7776 u94 94),(R u22 Z266 22)⟩,⟨(R u90 Z1283 90),(R Z4890 u72 72),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2058,Z5867,Z2058,Z2058⟩,⟨(R u87 Z2823 87),Z6978,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4019 u72 72),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1458,(R Z5202 u84 84),Z1458,Z1458⟩,⟨(R u107 Z2233 107),(R Z6314 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2999,(R Z7260 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R Z748 u16 16),Z4488,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1731,(R Z5391 u84 84),Z1731,Z1731⟩,⟨(R Z2456 u64 64),Z6612,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u128 Z3298 128),Z7411,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,Z7630,(R u1 Z91 1)⟩,⟨(R u22 Z1111 22),(R Z4781 u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1964,Z5791,Z1964,Z1964⟩,⟨Z2671,(R Z6885 u16 16),Z2671,Z2671⟩⟩,⟨⟨(R u87 Z343 87),Z3830,Z7805,(R u87 Z343 87)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4944 u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2080,Z6042,Z2080,Z2080⟩,⟨Z2852,Z7016,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z558 107),(R Z4047 u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1492 29),Z5274,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u43 Z2249 43),Z6404,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3054,(R Z7310 u16 16),Z3054,Z3054⟩⟩,⟨⟨(R u78 Z815 78),Z4573,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1781,(R Z5412 u84 84),Z1781,Z1781⟩,⟨(R u113 Z2509 113),(R Z6722 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3324,Z7448,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z148,Z3656,Z7660,Z148⟩,⟨(R u87 Z1185 87),(R Z4843 u72 72),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z1993 u110 110),Z5813,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R u113 Z2718 113),(R Z6924 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3864,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1397,Z5016,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6134 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2879,(R Z7073 u94 94),Z2879,Z2879⟩⟩,⟨⟨Z605,(R Z4192 u84 84),Z605,Z605⟩,⟨(R u87 Z1615 87),Z5298,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2299 45),Z6442,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3105,(R Z7337 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z936,Z4620,Z936,Z936⟩,⟨Z1841,Z5679,Z1841,Z1841⟩,⟨(R u49 Z2528 49),(R Z6784 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3392,Z7501,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,Z7570,(R u65 Z28 65)⟩,⟨Z1000,Z4696,Z1000,Z1000⟩,⟨Z1882,Z5755,Z1882,Z1882⟩,⟨(R u49 Z2591 49),(R Z6820 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3756,(R Z7739 u94 94),(R u1 Z206 1)⟩,⟨(R u22 Z1215 22),(R Z4876 u72 72),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2046,Z5844,Z2046,Z2046⟩,⟨Z2790,Z6965,Z2790,Z2790⟩⟩,⟨⟨(R u78 Z492 78),(R Z3984 u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1433,Z5044,Z1433,Z1433⟩,⟨(R u43 Z2219 43),(R Z6270 u16 16),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R Z2970 u26 26),(R Z7180 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4292 u84 84),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1668,(R Z5377 u84 84),Z1668,Z1668⟩,⟨(R u45 Z2330 45),(R Z6578 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3238 128),(R Z7383 u16 16),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R Z7602 u94 94),(R u65 Z62 65)⟩,⟨(R u22 Z1099 22),(R Z4746 u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u109 Z1930 109),Z5774,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2646,(R Z6852 u94 94),Z2646,Z2646⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3799,(R Z7782 u94 94),(R (R Z296 u72 72) u86 86)⟩,⟨(R u90 Z1336 90),(R Z4895 u72 72),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2062,Z5978,Z2062,Z2062⟩,⟨Z2830,Z6988,Z2830,Z2830⟩⟩,⟨⟨(R u43 Z525 43),(R Z4026 u72 72),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u29 Z1469 29),(R Z5207 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u107 Z2237 107),Z6326,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3018 43),(R Z7294 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z753,Z4500,Z753,Z753⟩,⟨Z1754,(R Z5396 u84 84),Z1754,Z1754⟩,⟨(R (R Z2460 u16 16) u64 64),Z6630,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7417,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,Z7644,(R u1 Z104 1)⟩,⟨(R u22 Z1115 22),(R (R Z4790 u72 72) u84 84),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1969,Z5796,Z1969,Z1969⟩,⟨(R Z2678 u84 84),Z6895,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z348 u72 72),Z3842,Z7833,(R Z348 u72 72)⟩,⟨Z1362,(R Z4949 u84 84),Z1362,Z1362⟩,⟨Z2087,Z6053,Z2087,Z2087⟩,⟨(R Z2864 u64 64),Z7027,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4076,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1575 29),Z5280,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u107 Z2269 107),(R Z6414 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3072,(R Z7320 u16 16),Z3072,Z3072⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4580,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1801 43),Z5664,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2513 113),Z6736,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,(R Z7456 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z158,Z3680,Z7667,Z158⟩,⟨(R u87 Z1189 87),(R Z4848 u72 72),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2003,Z5819,Z2003,Z2003⟩,⟨(R u113 Z2726 113),Z6933,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z406,Z3880,Z406,Z406⟩,⟨Z1407,Z5022,Z1407,Z1407⟩,⟨Z2155,Z6154,Z2155,Z2155⟩,⟨(R u128 Z2883 128),(R Z7109 u94 94),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z611,Z4216,Z611,Z611⟩,⟨(R Z1621 u93 93),Z5304,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 Z2307 45),(R Z6460 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7354 u16 16),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z960,Z4632,Z960,Z960⟩,⟨Z1851,Z5686,Z1851,Z1851⟩,⟨(R u49 Z2532 49),Z6789,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3401,Z7508,Z3401,Z3401⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3420,(R Z7532 u94 94),(R u1 Z9 1)⟩,⟨(R Z986 u84 84),Z4656,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1859,Z5693,Z1859,Z1859⟩,⟨(R u113 Z2553 113),Z6800,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z164,Z3688,Z7678,Z164⟩,⟨(R u87 Z1194 87),(R Z4863 u72 72),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2018,Z5825,Z2018,Z2018⟩,⟨(R u22 Z2750 22),Z6940,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z455,Z3885,Z455,Z455⟩,⟨Z1412,Z5028,Z1412,Z1412⟩,⟨Z2201,(R Z6234 u16 16),Z2201,Z2201⟩,⟨(R u49 Z2898 49),(R Z7138 u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z616,Z4236,Z616,Z616⟩,⟨Z1636,(R Z5355 u84 84),Z1636,Z1636⟩,⟨(R u45 Z2312 45),Z6480,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 (R u126 Z3185 126) 128),(R (R Z7364 u16 16) u94 94),(R u128 (R u126 Z3185 126) 128),(R u128 (R u126 Z3185 126) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7576,Z35⟩,⟨Z1005,Z4725,Z1005,Z1005⟩,⟨Z1888,Z5761,Z1888,Z1888⟩,⟨(R u113 Z2612 113),Z6825,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3762,Z7755,(R u65 Z231 65)⟩,⟨Z1220,(R Z4882 u72 72),Z1220,Z1220⟩,⟨Z2051,Z5854,Z2051,Z2051⟩,⟨(R Z2810 u23 23),Z6971,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z500,(R Z4004 u72 72),Z500,Z500⟩,⟨(R u90 Z1442 90),Z5051,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2225 43),(R Z6284 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u90 Z2979 90) 126),Z7224,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4309 u84 84),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1678,(R Z5383 u84 84),Z1678,Z1678⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6586 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3263,Z7398,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3582,Z7615,(R u65 Z67 65)⟩,⟨(R u22 Z1104 22),(R Z4772 u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1949,Z5780,Z1949,Z1949⟩,⟨Z2651,Z6869,Z2651,Z2651⟩⟩,⟨⟨Z315,Z3818,(R Z7788 u94 94),Z315⟩,⟨(R u90 Z1347 90),Z4927,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2067,Z6006,Z2067,Z2067⟩,⟨Z2840,(R Z7002 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z545 107),(R Z4035 u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1478 29),Z5255,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2242,Z6340,Z2242,Z2242⟩,⟨(R u107 Z3037 107),(R Z7300 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z775,Z4558,Z775,Z775⟩,⟨Z1771,(R Z5402 u84 84),Z1771,Z1771⟩,⟨(R u49 Z2492 49),Z6674,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 Z3309 128),Z7426,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R Z7652 u94 94),(R u65 Z125 65)⟩,⟨(R u87 Z1178 87),(R (R Z4795 u72 72) u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1979,Z5802,Z1979,Z1979⟩,⟨(R u49 Z2688 49),Z6913,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z360,Z3854,Z360,Z360⟩,⟨Z1384,Z4997,Z1384,Z1384⟩,⟨(R Z2099 u72 72),(R Z6068 u94 94),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2870,(R Z7056 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R Z591 u16 16),Z4104,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1584 29),Z5286,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u107 Z2274 107),Z6426,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3077 u64 64),(R Z7326 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4600,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),Z5669,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2520 113),(R Z6767 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3352,Z7469,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3436,Z7542,(R u65 Z21 65)⟩,⟨Z993,Z4672,Z993,Z993⟩,⟨Z1870,Z5698,Z1870,Z1870⟩,⟨(R u113 Z2557 113),Z6806,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3712,Z7708,(R (R Z188 u72 72) u84 84)⟩,⟨(R u87 Z1198 87),(R Z4868 u72 72),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2025,Z5831,Z2025,Z2025⟩,⟨(R u126 Z2771 126),Z6949,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3934,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1420,Z5035,Z1420,Z1420⟩,⟨(R Z2206 u110 110),(R Z6244 u16 16),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u113 Z2928 113),(R Z7143 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4252,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5359 u84 84),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2322 109),(R Z6536 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,(R (R Z7368 u16 16) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,Z7593,(R u1 Z39 1)⟩,⟨Z1009,(R (R Z4735 u72 72) u84 84),Z1009,Z1009⟩,⟨(R u45 Z1898 45),Z5765,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2617 113),Z6842,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3767,(R Z7771 u94 94),(R u65 Z239 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R Z4886 u72 72),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2055,Z5861,Z2055,Z2055⟩,⟨(R u87 Z2820 87),Z6975,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4012 u72 72),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1451 90),(R Z5198 u84 84),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2229 107),Z6302,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z2989 126),Z7251,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z724,Z4478,Z724,Z724⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5387 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6594 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u128 (R u126 Z3294 126) 128),Z7406,(R u128 (R u126 Z3294 126) 128),(R u128 (R u126 Z3294 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,Z7623,(R u65 Z71 65)⟩,⟨(R u22 Z1108 22),(R Z4778 u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1959,Z5787,Z1959,Z1959⟩,⟨Z2660,Z6874,Z2660,Z2660⟩⟩,⟨⟨(R u87 Z340 87),Z3827,(R Z7794 u94 94),(R u87 Z340 87)⟩,⟨(R (R u90 Z1354 90) u94 94),Z4936,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2076,Z6014,Z2076,Z2076⟩,⟨Z2846,(R Z7006 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z554 107),(R Z4040 u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 Z1488 29),Z5270,(R u29 Z1488 29),(R u29 Z1488 29)⟩,⟨(R u43 Z2246 43),Z6372,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3045 107),(R Z7304 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z807 78),Z4568,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1778,(R Z5408 u84 84),Z1778,Z1778⟩,⟨(R u113 Z2506 113),Z6716,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3319,Z7432,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3649,(R Z7656 u94 94),Z139⟩,⟨(R u87 Z1182 87),(R Z4840 u72 72),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1988,Z5808,Z1988,Z1988⟩,⟨(R u113 Z2712 113),(R Z6920 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z369,Z3861,Z369,Z369⟩,⟨Z1392,Z5012,Z1392,Z1392⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6112,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u128 Z2875 128),(R Z7062 u16 16),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z599,Z4108,Z599,Z599⟩,⟨(R u87 Z1603 87),Z5293,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u107 Z2278 107),Z6436,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u128 Z3090 128),(R Z7333 u16 16),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R Z907 u26 26),Z4608,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1833,Z5675,Z1833,Z1833⟩,⟨(R u49 Z2524 49),(R Z6775 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,Z7480,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,Z7567,(R u65 Z25 65)⟩,⟨Z997,Z4690,Z997,Z997⟩,⟨Z1878,Z5706,Z1878,Z1878⟩,⟨(R u49 Z2578 49),Z6814,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3733,(R Z7736 u94 94),(R (R Z193 u72 72) u84 84)⟩,⟨(R u22 Z1212 22),(R Z4872 u72 72),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2038,Z5840,Z2038,Z2038⟩,⟨(R Z2783 u86 86),(R Z6962 u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u78 Z486 78),(R Z3976 u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1430,Z5041,Z1430,Z1430⟩,⟨(R u43 Z2214 43),(R (R Z6258 u16 16) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2949,Z7164,Z2949,Z2949⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4280 u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1659,(R Z5374 u84 84),Z1659,Z1659⟩,⟨(R u109 Z2326 109),(R Z6570 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3235 u64 64),(R Z7374 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,(R Z7599 u94 94),(R u1 Z43 1)⟩,⟨(R u22 Z1096 22),(R Z4743 u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u109 Z1918 109),Z5770,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2636,(R Z6849 u94 94),Z2636,Z2636⟩⟩,⟨⟨(R Z269 u14 14),Z3794,(R Z7777 u94 94),(R Z269 u14 14)⟩,⟨(R u90 Z1284 90),(R Z4891 u72 72),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2059,Z5870,Z2059,Z2059⟩,⟨Z2827,Z6979,Z2827,Z2827⟩⟩,⟨⟨(R u43 Z519 43),(R Z4020 u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1464 u84 84),(R Z5203 u84 84),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u107 Z2234 107),(R Z6316 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3005 43),(R Z7261 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z749 u16 16),Z4492,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1742,(R Z5392 u84 84),Z1742,Z1742⟩,⟨(R Z2457 u16 16),Z6614,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7413,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,(R Z7634 u94 94),(R u1 Z92 1)⟩,⟨(R u22 Z1112 22),(R Z4783 u72 72),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1965,Z5792,Z1965,Z1965⟩,⟨Z2675,Z6886,Z2675,Z2675⟩⟩,⟨⟨Z344,Z3831,Z7812,Z344⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4946 u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2081,Z6044,Z2081,Z2081⟩,⟨Z2853,Z7018,Z2853,Z2853⟩⟩,⟨⟨Z565,(R Z4048 u72 72),Z565,Z565⟩,⟨(R u29 (R u22 Z1521 22) 29),Z5276,(R u29 (R u22 Z1521 22) 29),(R u29 (R u22 Z1521 22) 29)⟩,⟨(R u43 Z2250 43),Z6406,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3056,(R (R Z7311 u16 16) u94 94),Z3056,Z3056⟩⟩,⟨⟨(R u78 Z816 78),Z4574,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1782,(R Z5414 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2510 113),Z6725,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3325,Z7449,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z152,Z3672,Z7661,Z152⟩,⟨(R u87 Z1186 87),(R Z4844 u72 72),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1994 u110 110),Z5815,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u113 Z2719 113),(R Z6926 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3866,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1398,Z5017,Z1398,Z1398⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6136 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z2880 128),Z7078,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z608,Z4206,Z608,Z608⟩,⟨(R u87 Z1616 87),Z5299,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2300 45),Z6454,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7339 u16 16),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z957 u23 23),Z4624,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1843,Z5681,Z1843,Z1843⟩,⟨(R u49 Z2529 49),Z6786,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3393,Z7502,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3467,Z7571,(R u65 Z29 65)⟩,⟨Z1001,Z4700,Z1001,Z1001⟩,⟨Z1884,Z5756,Z1884,Z1884⟩,⟨(R u113 Z2602 113),Z6821,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,Z7741,(R u65 Z221 65)⟩,⟨(R u22 Z1216 22),(R Z4877 u72 72),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2047,Z5846,Z2047,Z2047⟩,⟨Z2795,Z6966,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z3986 u72 72) u84 84),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1434 u26 26),Z5046,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2221 43),(R Z6272 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7184 u16 16),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4294 u84 84),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u128 Z1669 128),(R Z5378 u84 84),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u45 Z2331 45),(R Z6580 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3239 128),(R Z7384 u16 16),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,(R Z7603 u94 94),(R u65 Z63 65)⟩,⟨(R u22 Z1100 22),(R Z4747 u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u109 Z1931 109),Z5775,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2647,(R Z6853 u94 94),Z2647,Z2647⟩⟩,⟨⟨Z300,Z3800,(R Z7783 u94 94),Z300⟩,⟨(R u90 Z1337 90),(R Z4897 u72 72),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2063,(R Z5994 u94 94),Z2063,Z2063⟩,⟨(R u87 Z2831 87),(R Z6992 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4028 u72 72),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u29 Z1471 29),Z5248,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u107 Z2238 107),Z6328,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3028 107),(R Z7295 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z767,Z4504,Z767,Z767⟩,⟨Z1755,(R Z5397 u84 84),Z1755,Z1755⟩,⟨(R u128 Z2480 128),Z6638,(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨(R u128 (R u126 Z3305 126) 128),Z7418,(R u128 (R u126 Z3305 126) 128),(R u128 (R u126 Z3305 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,Z7645,(R u65 Z115 65)⟩,⟨(R u22 Z1120 22),(R (R Z4791 u72 72) u84 84),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z1972,Z5797,Z1972,Z1972⟩,⟨(R Z2679 u84 84),Z6897,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z354,Z3843,Z7837,Z354⟩,⟨Z1365,(R Z4951 u84 84),Z1365,Z1365⟩,⟨Z2092,Z6054,Z2092,Z2092⟩,⟨(R Z2865 u64 64),Z7031,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4084,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1576 29),Z5281,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u107 Z2270 107),(R Z6416 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3073 u64 64),(R Z7321 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4586,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1802 43),Z5665,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2515 113),(R Z6739 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3333,(R Z7457 u94 94),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z159,Z3682,Z7668,Z159⟩,⟨(R u87 Z1190 87),(R Z4859 u72 72),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2006,Z5820,Z2006,Z2006⟩,⟨Z2731,Z6934,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z414 1),Z3881,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,Z5023,Z1408,Z1408⟩,⟨Z2175,Z6156,Z2175,Z2175⟩,⟨(R u128 Z2884 128),Z7110,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z612,Z4218,Z612,Z612⟩,⟨Z1625,Z5307,Z1625,Z1625⟩,⟨(R u45 Z2308 45),Z6464,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7357 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z962 u23 23),Z4636,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1852,Z5687,Z1852,Z1852⟩,⟨(R u113 Z2549 113),Z6790,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3412,(R Z7522 u94 94),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R Z7533 u94 94),(R u1 Z18 1)⟩,⟨Z990,Z4660,Z990,Z990⟩,⟨Z1862,Z5694,Z1862,Z1862⟩,⟨(R u113 Z2554 113),Z6801,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z165,Z3691,Z7683,Z165⟩,⟨(R u87 Z1195 87),(R Z4864 u72 72),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2020,Z5827,Z2020,Z2020⟩,⟨(R Z2755 u62 62),Z6941,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z459,Z3886,Z459,Z459⟩,⟨Z1413,Z5029,Z1413,Z1413⟩,⟨(R Z2202 u110 110),(R Z6236 u16 16),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u49 Z2902 49),(R Z7139 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z617,Z4238,Z617,Z617⟩,⟨(R Z1646 u16 16),(R Z5356 u84 84),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 Z2319 109),(R Z6498 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R u126 Z3186 126) 128),(R (R Z7365 u16 16) u94 94),(R u128 (R u126 Z3186 126) 128),(R u128 (R u126 Z3186 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,Z7584,(R u1 Z36 1)⟩,⟨Z1006,Z4727,Z1006,Z1006⟩,⟨Z1889,Z5762,Z1889,Z1889⟩,⟨(R u113 Z2613 113),Z6833,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,Z7759,(R u65 Z232 65)⟩,⟨Z1221,(R Z4883 u72 72),Z1221,Z1221⟩,⟨Z2052,Z5856,Z2052,Z2052⟩,⟨(R Z2813 u23 23),Z6972,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4009 u72 72),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1443 90),Z5053,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2226 107),Z6296,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z2983 126),(R Z7229 u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R Z4312 u84 84),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5384 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6587 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7399,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3585,Z7618,(R u65 Z68 65)⟩,⟨(R u22 Z1105 22),(R Z4774 u72 72),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1954,Z5782,Z1954,Z1954⟩,⟨Z2652,Z6870,Z2652,Z2652⟩⟩,⟨⟨Z318,Z3823,(R Z7789 u94 94),Z318⟩,⟨(R u90 Z1348 90),Z4928,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2068,Z6007,Z2068,Z2068⟩,⟨Z2841,(R Z7003 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z547 107),(R Z4036 u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1479 29),Z5257,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u43 Z2243 43),Z6350,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3041 107),(R Z7301 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z776,Z4560,Z776,Z776⟩,⟨Z1772,(R Z5403 u84 84),Z1772,Z1772⟩,⟨(R u49 Z2496 49),Z6694,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 Z3315 128),Z7428,(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R Z7653 u94 94),(R u65 Z126 65)⟩,⟨(R u87 Z1179 87),(R (R Z4796 u72 72) u84 84),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1981,Z5803,Z1981,Z1981⟩,⟨(R u49 Z2694 49),(R Z6917 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z363,Z3858,Z363,Z363⟩,⟨Z1385,Z4998,Z1385,Z1385⟩,⟨(R Z2100 u72 72),Z6072,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u128 Z2871 128),(R Z7058 u16 16),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z592,Z4105,Z592,Z592⟩,⟨(R u29 Z1585 29),Z5287,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u107 Z2275 107),Z6428,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3078 u64 64),(R Z7327 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4601,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),Z5671,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),(R Z6768 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3353,Z7474,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,Z7553,(R u65 Z22 65)⟩,⟨Z994,Z4676,Z994,Z994⟩,⟨Z1873,Z5701,Z1873,Z1873⟩,⟨(R u113 Z2558 113),Z6808,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3716,(R Z7733 u94 94),(R Z189 u72 72)⟩,⟨(R u87 Z1199 87),(R Z4869 u72 72),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2026,Z5834,Z2026,Z2026⟩,⟨Z2772,(R Z6950 u94 94),Z2772,Z2772⟩⟩,⟨⟨(R Z483 u26 26),Z3970,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1421,Z5036,Z1421,Z1421⟩,⟨(R u43 Z2210 43),(R Z6246 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2937 113),Z7148,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4266 u84 84),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5360 u84 84),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2323 109),Z6540,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3229,(R Z7370 u16 16),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z7594,(R u1 Z40 1)⟩,⟨Z1042,(R Z4739 u72 72),Z1042,Z1042⟩,⟨(R u45 Z1899 45),Z5767,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2626,Z6843,Z2626,Z2626⟩⟩,⟨⟨Z247,Z3773,(R Z7772 u94 94),Z247⟩,⟨Z1254,(R Z4888 u72 72),Z1254,Z1254⟩,⟨Z2056,Z5863,Z2056,Z2056⟩,⟨Z2821,Z6976,Z2821,Z2821⟩⟩,⟨⟨(R u90 Z505 90),(R Z4015 u72 72),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1452 90),(R Z5199 u84 84),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2230 107),Z6304,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z7257 u94 94),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4480,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5389 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6606,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u128 Z3295 128),Z7407,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z7627,Z88⟩,⟨(R u22 Z1109 22),(R Z4779 u72 72),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1960,Z5789,Z1960,Z1960⟩,⟨Z2662,Z6875,Z2662,Z2662⟩⟩,⟨⟨Z341,Z3828,Z7798,Z341⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4940 u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2077,Z6032,Z2077,Z2077⟩,⟨Z2847,(R Z7007 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z556 107),(R Z4045 u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1489 29),Z5271,(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u43 Z2247 43),Z6384,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3047,(R Z7305 u16 16),Z3047,Z3047⟩⟩,⟨⟨Z809,Z4570,Z809,Z809⟩,⟨Z1779,(R Z5409 u84 84),Z1779,Z1779⟩,⟨(R u113 Z2507 113),Z6718,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3320,(R Z7444 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3651,(R Z7657 u94 94),Z141⟩,⟨(R u87 Z1183 87),(R Z4841 u72 72),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z1990 u110 110),Z5810,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2713 113),(R Z6922 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z372,Z3862,Z372,Z372⟩,⟨Z1394,Z5014,Z1394,Z1394⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6118,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u128 Z2877 128),(R Z7063 u16 16),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z602,Z4112,Z602,Z602⟩,⟨Z1604,Z5294,Z1604,Z1604⟩,⟨Z2294,Z6438,Z2294,Z2294⟩,⟨(R u128 Z3096 128),(R (R Z7334 u16 16) u94 94),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u90 Z929 90),Z4610,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1837,Z5676,Z1837,Z1837⟩,⟨(R u49 Z2525 49),Z6780,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3382,Z7489,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,Z7568,(R u65 Z26 65)⟩,⟨Z998,Z4692,Z998,Z998⟩,⟨Z1879,Z5753,Z1879,Z1879⟩,⟨(R u49 Z2579 49),Z6815,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z194,Z3735,(R Z7737 u94 94),Z194⟩,⟨(R u22 Z1213 22),(R Z4873 u72 72),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2043,Z5842,Z2043,Z2043⟩,⟨Z2787,Z6963,Z2787,Z2787⟩⟩,⟨⟨(R u90 Z488 90),(R Z3982 u72 72),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1431,Z5042,Z1431,Z1431⟩,⟨(R u43 Z2216 43),(R (R Z6260 u16 16) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2960,(R Z7175 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u109 Z657 109),(R Z4284 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u128 Z1660 128),(R Z5375 u84 84),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2327 109),(R Z6572 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3236 u64 64),(R Z7377 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,(R Z7600 u94 94),(R u1 Z44 1)⟩,⟨(R u22 Z1097 22),(R Z4744 u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u109 Z1924 109),Z5771,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2643,(R Z6850 u94 94),Z2643,Z2643⟩⟩,⟨⟨(R u78 Z282 78),Z3795,(R Z7778 u94 94),(R u78 Z282 78)⟩,⟨(R Z1306 u93 93),(R Z4893 u72 72),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2060,Z5972,Z2060,Z2060⟩,⟨(R u87 Z2828 87),Z6980,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4023 u72 72),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u29 Z1467 29),(R Z5204 u84 84),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u107 Z2235 107),Z6318,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3009 43),(R Z7262 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z750,Z4496,Z750,Z750⟩,⟨Z1748,(R Z5393 u84 84),Z1748,Z1748⟩,⟨(R (R Z2458 u16 16) u64 64),Z6616,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7414 u94 94),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,Z7639,(R u1 Z100 1)⟩,⟨(R u22 Z1113 22),(R (R Z4787 u72 72) u84 84),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1966,Z5793,Z1966,Z1966⟩,⟨(R Z2676 u84 84),Z6889,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u87 Z345 87),Z3832,Z7818,(R u87 Z345 87)⟩,⟨Z1360,(R Z4947 u84 84),Z1360,Z1360⟩,⟨Z2083,Z6050,Z2083,Z2083⟩,⟨Z2859,Z7022,Z2859,Z2859⟩⟩,⟨⟨Z568,Z4056,Z568,Z568⟩,⟨Z1572,Z5278,Z1572,Z1572⟩,⟨(R u43 Z2251 43),Z6410,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3061,(R Z7315 u16 16),Z3061,Z3061⟩⟩,⟨⟨(R u78 Z819 78),Z4575,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1784,(R Z5416 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2511 113),Z6727,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3326,(R Z7453 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z154,Z3675,Z7662,Z154⟩,⟨(R u87 Z1187 87),(R Z4845 u72 72),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z1995 u110 110),Z5817,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u113 Z2720 113),(R Z6928 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3868,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1399,Z5018,Z1399,Z1399⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6140,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 Z2881 128),Z7095,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z609,Z4208,Z609,Z609⟩,⟨Z1617,Z5300,Z1617,Z1617⟩,⟨(R u45 Z2301 45),Z6456,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7344 u16 16) u94 94),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z958 u23 23),Z4626,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1849,Z5683,Z1849,Z1849⟩,⟨(R u49 Z2530 49),Z6787,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3395,(R Z7503 u94 94),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3488,Z7572,(R u65 Z30 65)⟩,⟨Z1002,Z4708,Z1002,Z1002⟩,⟨Z1885,Z5757,Z1885,Z1885⟩,⟨(R u113 Z2603 113),Z6822,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3759,Z7742,(R u65 Z225 65)⟩,⟨(R u22 Z1217 22),(R Z4878 u72 72),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2048,Z5847,Z2048,Z2048⟩,⟨Z2801,Z6967,Z2801,Z2801⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z3987 u72 72) u84 84),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1435 u26 26),Z5047,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2222 43),(R Z6278 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2972 u26 26) u62 62),Z7215,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4296 u84 84),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u128 Z1670 128),(R Z5379 u84 84),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u45 Z2334 45),(R Z6582 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3242 128),(R Z7388 u16 16),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,Z7608,(R u65 Z64 65)⟩,⟨(R u22 Z1101 22),(R Z4748 u72 72),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1939,Z5776,Z1939,Z1939⟩,⟨Z2648,Z6857,Z2648,Z2648⟩⟩,⟨⟨Z302,Z3803,(R Z7784 u94 94),Z302⟩,⟨(R u90 Z1341 90),(R Z4898 u72 72),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2064,(R Z5996 u94 94),Z2064,Z2064⟩,⟨(R u87 Z2832 87),Z6993,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4031 u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 Z1472 29),Z5249,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u107 Z2239 107),Z6332,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3031 107),(R Z7297 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z772,Z4512,Z772,Z772⟩,⟨Z1756,(R Z5398 u84 84),Z1756,Z1756⟩,⟨(R u128 Z2481 128),Z6656,(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨(R u128 (R u126 Z3306 126) 128),Z7419,(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,Z7646,(R u65 Z116 65)⟩,⟨(R u87 Z1175 87),(R (R Z4792 u72 72) u84 84),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1973,Z5798,Z1973,Z1973⟩,⟨(R Z2680 u84 84),Z6904,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z356,Z3847,Z356,Z356⟩,⟨Z1368,Z4992,Z1368,Z1368⟩,⟨Z2096,Z6055,Z2096,Z2096⟩,⟨(R Z2866 u64 64),Z7032,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4088,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1578,Z5282,Z1578,Z1578⟩,⟨(R u107 Z2271 107),Z6418,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3074 u64 64),(R Z7322 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4588,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1807,Z5666,Z1807,Z1807⟩,⟨(R u113 Z2516 113),Z6758,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3337,(R Z7459 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z160,Z3683,Z7669,Z160⟩,⟨(R u87 Z1191 87),(R Z4860 u72 72),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2008,Z5822,Z2008,Z2008⟩,⟨Z2734,Z6936,Z2734,Z2734⟩⟩,⟨⟨Z429,Z3882,Z429,Z429⟩,⟨Z1409,Z5024,Z1409,Z1409⟩,⟨Z2176,Z6182,Z2176,Z2176⟩,⟨(R u128 Z2886 128),Z7112,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z613,Z4220,Z613,Z613⟩,⟨Z1626,Z5309,Z1626,Z1626⟩,⟨(R u45 Z2309 45),Z6470,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7358 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u87 Z979 87),Z4640,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1853,Z5689,Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6794,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3413,Z7526,Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35301 ok35301)
