import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s22708 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138546787147822) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 1062965520469164052) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980235) (lf 9445831973799331790956) (lf 13758980235) (lf 13758980235)) (lf 9298262528114529304756)) (node (node (lf 79791760605869320014209030) (lf 102258474024988) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8707709976289488486540) (lf 1062977069569114216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 2023635) (lf 1148555360443678910)) (node (node (lf 927828394321764486) (lf 13825065000) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12148170917) (lf 8781532961585907662860) (lf 12148170917) (lf 12148170917)) (lf 7852597349) (lf 3309867)) (node (node (lf 84122707067016) (lf 113263388508236) (lf 84122707067016) (lf 84122707067016)) (node (lf 138551150149804) (lf 9445831934216913190948) (lf 138551150149804) (lf 138551150149804)) (lf 110016824868412175078228012) (lf 3539291))) (node (node (node (lf 1597579) (lf 16913031292) (lf 1597579) (lf 1597579)) (node (lf 102815948431499) (lf 950352991003951142) (lf 102815948431499) (lf 102815948431499)) (lf 15906480269) (lf 2105589)) (node (node (lf 2885804043) (lf 138546786975772) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810447) (lf 6125057697579801018376) (lf 61026049810447) (lf 61026049810447)) (lf 2056413) (lf 3514795)) (node (node (lf 9731956873) (lf 138550008840236) (lf 9731956873) (lf 9731956873)) (node (lf 11437512784544503480342) (lf 6936714443421567451156) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16443547813) (lf 3522871)) (node (node (lf 33537050976269) (lf 950337595827666952) (lf 33537050976269) (lf 33537050976269)) (node (lf 139650796011678) (lf 6936768498711723900970) (lf 139650796011678) (lf 139650796011678)) (lf 69826572574767) (lf 3309933))) (node (node (node (lf 10000343173) (lf 98965710602256) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723179) (lf 1062965521945559082) (lf 59927477723179) (lf 59927477723179)) (lf 13893214353) (lf 16846250171)) (node (node (lf 80999653353768227677749252) (lf 112157702848540) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914795126800) (lf 8707709954294892953608) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14832804045) (lf 3178773)) (node (node (lf 46732801155093) (lf 102266661453876) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638710399019) (lf 8707908119275567382548) (lf 34638710399019) (lf 34638710399019)) (lf 62129453998121) (lf 3375433)) (node (node (lf 303139) (lf 950350790235832332) (lf 303139) (lf 303139)) (node (lf 7822338331541218279556) (lf 9445615768031868780592) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 70926084202601) (lf 3219847))) (node (node (node (lf 13355786375) (lf 10200924184) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 950363987596787772) (lf 95119232770189) (lf 95119232770189)) (lf 102762974726248130400632900) (lf 9445872513900345131196)) (node (node (lf 25840603766799) (lf 116558836432926) (lf 25840603766799) (lf 25840603766799)) (node (lf 8929061901273753084066) (lf 6936714439023520940044) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 106994141370981130044981282) (lf 3522847)) (node (node (lf 3691192343) (lf 138550679928886) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860085) (lf 8560081973902582349860) (lf 68723570860085) (lf 68723570860085)) (lf 15906726091) (lf 3539279)) (node (node (lf 810742502000967812) (lf 950363984509779982) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12101532526851584983048) (lf 8707746011679214305340) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 68727329415221) (lf 9664225296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900827140072210486) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 950350791846445092) (lf 57727112241161) (lf 57727112241161)) (lf 59928551661581) (lf 2023667)) (node (node (lf 110511187370119) (lf 7516520476) (lf 110511187370119) (lf 110511187370119)) (node (lf 34637904994347) (lf 1071986461069115475) (lf 34637904994347) (lf 34637904994347)) (lf 5973385289) (lf 17249067261)) (node (node (lf 26939175854093) (lf 17046683688) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685058213) (lf 9445804899425009385484) (lf 12685058213) (lf 12685058213)) (lf 7315693637) (lf 3522863)) (node (node (lf 3959676955) (lf 139651667968076) (lf 3959676955) (lf 3959676955)) (node (lf 69823216705591) (lf 6936768496512700645414) (lf 69823216705591) (lf 69823216705591)) (lf 139104127590573) (lf 3228003))) (node (node (node (lf 1089541) (lf 79167521783824) (lf 1089541) (lf 1089541)) (node (lf 1053936882281627786) (lf 950367284655325222) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 12322920488879339946054) (lf 2056315)) (node (node (lf 11476787339) (lf 98963563118620) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365777) (lf 8707601867903835865096) (lf 26941189365777) (lf 26941189365777)) (lf 1728667) (lf 3326217)) (node (node (lf 11879456909) (lf 12080021550) (lf 11879456909) (lf 11879456909)) (node (lf 12819292327) (lf 9445498659048394145812) (lf 12819292327) (lf 12819292327)) (lf 7047274535) (lf 3178813)) (node (node (lf 86441664369572064459407374) (lf 950352988990685192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630403) (lf 9445615764733333897258) (lf 1630403) (lf 1630403)) (lf 69826438094895) (lf 3375473))) (node (node (node (lf 11074117765) (lf 109960827043856) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 950367285326413872) (lf 59926672416805) (lf 59926672416805)) (lf 1679561) (lf 70926889492541)) (node (node (lf 95117487743115) (lf 1135023662652096540) (lf 95117487743115) (lf 95117487743115)) (node (lf 1450128) (lf 8781532959386884407304) (lf 1450128) (lf 1450128)) (lf 1040479) (lf 3408153)) (node (node (lf 83418980840616371454885892) (lf 116560312827956) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 94905178124558541550600218) (lf 9445795896623801139220) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 13282160193960348811304) (lf 3490121)) (node (node (lf 1351843) (lf 950362884863918092) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 9003074054247129382960) (lf 1630279) (lf 1630279)) (lf 62129722695729) (lf 3441021))) (node (node (node (lf 11208417415) (lf 109961363914776) (lf 11208417415) (lf 11208417415)) (node (lf 103915728511141) (lf 1062965523153518652) (lf 103915728511141) (lf 103915728511141)) (lf 1098999269653364932) (lf 9445872510601273245884)) (node (node (lf 43432789794823) (lf 11543085096) (lf 43432789794823) (lf 43432789794823)) (node (lf 1482805) (lf 6936741460621285212172) (lf 1482805) (lf 1482805)) (lf 1876163) (lf 3260709)) (node (node (lf 10268893319) (lf 113262180548666) (lf 10268893319) (lf 10268893319)) (node (lf 33538661785629) (lf 9002812838871671652388) (lf 33538661785629) (lf 33538661785629)) (lf 16040943787) (lf 3473749)) (node (node (lf 8412526040113556504708) (lf 1071972719321268238) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012103) (lf 9445777904215524180028) (lf 15638012103) (lf 15638012103)) (lf 13724936101522781798452) (lf 286748)))) (node (node (node (node (lf 1335429) (lf 13423370312) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 950362886474530852) (lf 57727649128457) (lf 57727649128457)) (lf 12249124504285601153036) (lf 17114783975)) (node (node (lf 7379382255801213173892) (lf 11543085084) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941189316623) (lf 1099009165123027054) (lf 26941189316623) (lf 26941189316623)) (lf 1007709) (lf 3195139)) (node (node (lf 1140957193) (lf 116555749425192) (lf 1140957193) (lf 1140957193)) (node (lf 16443154597) (lf 6936768483318561112078) (lf 16443154597) (lf 16443154597)) (lf 6778560549) (lf 3309873)) (node (node (lf 12550627475) (lf 139651802185806) (lf 12550627475) (lf 12550627475)) (node (lf 34638307647519) (lf 8560136018197622521894) (lf 34638307647519) (lf 34638307647519)) (lf 1135037413930598572) (lf 3178857))) (node (node (node (lf 4630585349) (lf 711647908646338576) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 1098994318696153126) (lf 26941055131685) (lf 26941055131685)) (lf 13893197967) (lf 17114833147)) (node (node (lf 24740957888523) (lf 954865381221548060) (lf 24740957888523) (lf 24740957888523)) (node (lf 62125695688721) (lf 8560036922513145774088) (lf 62125695688721) (lf 62125695688721)) (lf 8389369941) (lf 3260685)) (node (node (lf 10134659219) (lf 13422362670) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 9445525680646158417940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16577847527) (lf 3350935)) (node (node (lf 104464276209814) (lf 950363984107126792) (lf 104464276209814) (lf 104464276209814)) (node (lf 97926681079912863791333380) (lf 8560136023695180660784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139654017663206) (lf 3482023))) (node (node (node (lf 13221798021) (lf 9664593936) (lf 13221798021) (lf 13221798021)) (node (lf 33538124849165) (lf 1098994319367241776) (lf 33538124849165) (lf 33538124849165)) (lf 113263389507728) (lf 114852675792889672658288700)) (node (node (lf 774698310208405636) (lf 10603528222) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 30240126951443) (lf 9445795890026731372552) (lf 30240126951443) (lf 30240126951443)) (lf 843877) (lf 3473693)) (node (node (lf 117110136316053) (lf 7822338320538517733428) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911276715) (lf 6936723459416915230756) (lf 105015911276715) (lf 105015911276715)) (lf 128108541542600) (lf 3440973)) (node (node (lf 1351717) (lf 1071972719187050508) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 8707709977384637136946) (lf 13893181639) (lf 13893181639)) (lf 13577380161132323242032) (lf 3359103))) (node (node (node (lf 22541666230281) (lf 10201464856) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304812916909) (lf 1044951124778221630) (lf 130304812916909) (lf 130304812916909)) (lf 729159) (lf 115457138711704186097745982)) (node (node (lf 81605370723237347941498886) (lf 139646432821288) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 29140480991253) (lf 8707655913298387664908) (lf 29140480991253) (lf 29140480991253)) (lf 1892547) (lf 3211559)) (node (node (lf 12282224791) (lf 139650460008506) (lf 12282224791) (lf 12282224791)) (node (lf 11658617006051033448476) (lf 9002857874867945439268) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 68727060930667) (lf 3424599)) (node (node (lf 88859811084653856798556166) (lf 950350790772703252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495625) (lf 9445804925813288452156) (lf 13490495625) (lf 13490495625)) (lf 139104664576213) (lf 138546787147804)))) (node (node (node (node (lf 1335431) (lf 14228676692) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 1062965521542905892) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 13758980237) (lf 2023669)) (node (node (lf 900803498022609028) (lf 376860) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 61026184060943) (lf 6493884492663606050824) (lf 61026184060943) (lf 61026184060943)) (lf 614427) (lf 3293443)) (node (node (lf 10035244958226898321416) (lf 112161729380396) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1499191) (lf 8707709957593427836942) (lf 1499191) (lf 1499191)) (lf 16443613413) (lf 3227955)) (node (node (lf 1946329101) (lf 16912449648) (lf 1946329101) (lf 1946329101)) (node (lf 140200551866551) (lf 9445777892120896274470) (lf 140200551866551) (lf 140200551866551)) (lf 1957999) (lf 3342697))) (node (node (node (lf 2483200005) (lf 79172353720336) (lf 2483200005) (lf 2483200005)) (node (lf 33538124898341) (lf 950362886877184042) (lf 33538124898341) (lf 33538124898341)) (lf 131405532717199) (lf 17114816755)) (node (node (lf 42333143965709) (lf 14227767324) (lf 42333143965709) (lf 42333143965709)) (node (lf 62125695639569) (lf 8707655911099364409352) (lf 62125695639569) (lf 62125695639569)) (lf 8389369885) (lf 3244303)) (node (node (lf 1220629) (lf 917550) (lf 1220629) (lf 1220629)) (node (lf 1482905) (lf 8707709960891962720276) (lf 1482905) (lf 1482905)) (lf 9076870068535266164902) (lf 3227973)) (node (node (lf 2080612377) (lf 1071972718918615048) (lf 2080612377) (lf 2080612377)) (node (lf 125908377215173) (lf 9445579739234849751088) (lf 125908377215173) (lf 125908377215173)) (lf 1144045712696983758) (lf 3309941))) (node (node (node (lf 2617368583) (lf 10200776728) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238059478307602444) (lf 1044951123972915250) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1990867) (lf 141304224719085)) (node (node (lf 918828891447050372) (lf 102265185058846) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031301390908245950482) (lf 8781316788803793485836) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 876647) (lf 3408159)) (node (node (lf 7822230218758660702340) (lf 112162400469046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9224227824150619963546) (lf 6936741473815424745508) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7315742763) (lf 3408207)) (node (node (lf 88255274414891845003001860) (lf 950350790370050062) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 9445795913116475555890) (lf 1646665) (lf 1646665)) (lf 16443662515) (lf 3473791))) (node (node (node (lf 79790579942186610048679940) (lf 7822338305145354944536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130303739076749) (lf 1062965523690389572) (lf 130303739076749) (lf 130303739076749)) (lf 974919) (lf 140204310388927)) (node (node (lf 711647915559436422) (lf 12482723880) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64325524299813) (lf 8560136003903971360780) (lf 64325524299813) (lf 64325524299813)) (lf 1990819) (lf 3424553)) (node (node (lf 10330573011789929414664) (lf 116561655005256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 139100906021037) (lf 9445777891021384646692) (lf 139100906021037) (lf 139100906021037)) (lf 62129722466349) (lf 3391835)) (node (node (lf 126455045701766) (lf 950362885400789012) (lf 126455045701766) (lf 126455045701766)) (node (lf 5302231115) (lf 8707908145663846449220) (lf 5302231115) (lf 5302231115)) (lf 16443547829) (lf 98966985670696))))) (node (node (node (node (node (lf 90119) (lf 12080930868) (lf 90119) (lf 90119)) (node (lf 57727112241189) (lf 1071972719723921428) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634004080183119200394) (lf 9445831974898843418734) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023543)) (node (node (lf 79791760605869320014209028) (lf 327708) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8707709974640019669132) (lf 1071984268823871592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1728663) (lf 2105473)) (node (node (lf 1187857) (lf 14227767336) (lf 1187857) (lf 1187857)) (node (lf 12148170901) (lf 9445615748240659480588) (lf 12148170901) (lf 12148170901)) (lf 7047258181) (lf 3326251)) (node (node (lf 1269787) (lf 116561923440716) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 6494019617145101828134) (lf 1564735) (lf 1564735)) (lf 110016824881924623227781164) (lf 3318163))) (node (node (node (lf 1335443) (lf 17047249022) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 950357389050527782) (lf 129205167038635) (lf 129205167038635)) (lf 130305886822541) (lf 2007273)) (node (node (lf 5033517067) (lf 139646432821276) (lf 5033517067) (lf 5033517067)) (node (lf 61026049777679) (lf 6493992579054663139336) (lf 61026049777679) (lf 61026049777679)) (lf 1810587) (lf 3178761)) (node (node (lf 11879456911) (lf 139649520484396) (lf 11879456911) (lf 11879456911)) (node (lf 12819292339) (lf 9002749779680795328532) (lf 12819292339) (lf 12819292339)) (lf 15369543845) (lf 3359035)) (node (node (lf 85837127663780156267462668) (lf 950340894362599432) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 8707655929791062081578) (lf 565315) (lf 565315)) (lf 62129856700463) (lf 3342701))) (node (node (node (lf 11074084997) (lf 810727105280507920) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964941) (lf 1071972721200316458) (lf 59926403964941) (lf 59926403964941)) (lf 1695945) (lf 2072701)) (node (node (lf 81000834017446539126980612) (lf 1135019264605519900) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914660876304) (lf 9002857859474782650376) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 16980353237) (lf 3227925)) (node (node (lf 46732801187861) (lf 109963242962996) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064487979) (lf 9445777882225291624468) (lf 33539064487979) (lf 33539064487979)) (lf 13282160193960349040712) (lf 3408201)) (node (node (lf 319523) (lf 950352989259120652) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 8707908134668730171440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129856913457) (lf 3375485))) (node (node (node (lf 10134610055) (lf 98966247473176) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125925) (lf 950367286131720252) (lf 130303739125925) (lf 130303739125925)) (lf 102762089264516544363790356) (lf 9445872513900345000124)) (node (node (lf 43432789811215) (lf 10604118046) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929043885775664726162) (lf 8707601870102859120652) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1892581) (lf 3178789)) (node (node (lf 3691241495) (lf 139650191573046) (lf 3691241495) (lf 3691241495)) (node (lf 33539064438813) (lf 8707655926492527198244) (lf 33539064438813) (lf 33539064438813)) (lf 15906726059) (lf 3375445)) (node (node (lf 1026919682631049378) (lf 950367283044712462) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12101532535098123534344) (lf 8707908141265799938108) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 68727329300565) (lf 13087408144)))) (node (node (node (node (lf 1106053) (lf 107214598438966) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 950352990869733412) (lf 26940786647049) (lf 26940786647049)) (lf 12249124504285601153092) (lf 2089207)) (node (node (lf 84122371432581) (lf 138546786926620) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941189349391) (lf 1071986467847127148) (lf 26941189349391) (lf 26941189349391)) (lf 5973385241) (lf 2105599)) (node (node (lf 1140973577) (lf 954873077803057192) (lf 1140973577) (lf 1140973577)) (node (lf 12685058197) (lf 9445831921022773657612) (lf 12685058197) (lf 12685058197)) (lf 7315693605) (lf 3178801)) (node (node (lf 10671579283) (lf 116562057658446) (lf 10671579283) (lf 10671579283)) (node (lf 34638576082975) (lf 8560081975002093977638) (lf 34638576082975) (lf 34638576082975)) (lf 130307497500845) (lf 3260771))) (node (node (node (lf 872488965) (lf 774698303697944592) (lf 872488965) (lf 872488965)) (node (lf 8633913990596238000266) (lf 1044951123167608870) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 12322848423038629232654) (lf 8523849851)) (node (node (lf 13624270987) (lf 837769590141796380) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 9445471630853560107016) (lf 62125695688749) (lf 62125695688749)) (lf 1663131) (lf 3178765)) (node (node (lf 11879456905) (lf 12214255662) (lf 11879456905) (lf 11879456905)) (node (lf 12282290327) (lf 6936768486617095995412) (lf 12282290327) (lf 12282290327)) (lf 7449927719) (lf 3277117)) (node (node (lf 105014032031887) (lf 950356287525617672) (lf 105014032031887) (lf 105014032031887)) (node (lf 1663171) (lf 9445804915917683802154) (lf 1663171) (lf 1663171)) (lf 110621361578709332567834670) (lf 3408241))) (node (node (node (lf 13221601413) (lf 112159850332176) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350157) (lf 1044951123838697520) (lf 33538393350157) (lf 33538393350157)) (lf 13758963857) (lf 68727329366077)) (node (node (lf 95117487743109) (lf 138546787516444) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879678096) (lf 8707908112678497615880) (lf 11879678096) (lf 11879678096)) (lf 778271) (lf 3473689)) (node (node (lf 83418980840616371656237060) (lf 12080513076) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 94905178124557991190806554) (lf 9445804903823055896596) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 13282160193960214593576) (lf 3293515)) (node (node (lf 1368227) (lf 950363984375562252) (lf 1368227) (lf 1368227)) (node (lf 5302198343) (lf 9445804919216218685488) (lf 5302198343) (lf 5302198343)) (lf 70926084186161) (lf 3473789))) (node (node (node (lf 13356032135) (lf 112160387203096) (lf 13356032135) (lf 13356032135)) (node (lf 97318390243469) (lf 1071972722408276028) (lf 97318390243469) (lf 97318390243469)) (lf 990909030104334484) (lf 2089087)) (node (node (lf 43433863667727) (lf 100059182383144) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538661834789) (lf 8707628891700623392780) (lf 33538661834789) (lf 33538661834789)) (lf 1876131) (lf 3309861)) (node (node (lf 12282175639) (lf 116560715481146) (lf 12282175639) (lf 12282175639)) (node (lf 68723570810925) (lf 9445534696641506197540) (lf 68723570810925) (lf 68723570810925)) (lf 16846250155) (lf 3490133)) (node (node (lf 1368103) (lf 1098994317085540366) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 8781713131959281877052) (lf 13490512009) (lf 13490512009)) (lf 13724904574675183108148) (lf 1335324)))) (node (node (node (node (lf 1597573) (lf 13690830883) (lf 1597573) (lf 1597573)) (node (lf 10920940892388331929608) (lf 950363985986175012) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 100344827939107644646129676) (lf 17114783927)) (node (node (lf 900799099506311300) (lf 918828887084204060) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61026184060967) (lf 1153052360651571310) (lf 61026184060967) (lf 61026184060967)) (lf 680011) (lf 3227907)) (node (node (lf 26939175837705) (lf 98967589650476) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702859460773) (lf 8560081961807954444302) (lf 134702859460773) (lf 134702859460773)) (lf 15906709733) (lf 3326257)) (node (node (lf 1946378261) (lf 14227996756) (lf 1946378261) (lf 1946378261)) (node (lf 69823216672815) (lf 8707709970787567370278) (lf 69823216672815) (lf 69823216672815)) (lf 1067481769849749676) (lf 3211625))) (node (node (node (lf 1409392645) (lf 86871082516496) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350187) (lf 1153037514224697382) (lf 33538393350187) (lf 33538393350187)) (lf 13893165199) (lf 16980599027)) (node (node (lf 42333143932939) (lf 13422362652) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941055115281) (lf 9445480638052814864392) (lf 26941055115281) (lf 26941055115281)) (lf 6241820701) (lf 3293453)) (node (node (lf 12013707411) (lf 13690830894) (lf 12013707411) (lf 12013707411)) (node (lf 12282405017) (lf 6936777493816350752788) (lf 12282405017) (lf 12282405017)) (lf 16040911047) (lf 3547567)) (node (node (lf 104464276209806) (lf 950367282642059272) (lf 104464276209806) (lf 104464276209806)) (node (lf 97926681115941660810297348) (lf 8707709976285125509168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 131407344877774) (lf 3506545))) (node (node (node (lf 1105927) (lf 138548129792016) (lf 1105927) (lf 1105927)) (node (lf 59927477723173) (lf 950362887414054962) (lf 59927477723173) (lf 59927477723173)) (lf 696403) (lf 114852675792889672121417788)) (node (node (lf 918813498284261508) (lf 10603577374) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 63225878470707) (lf 9445831918823750402056) (lf 63225878470707) (lf 63225878470707)) (lf 876645) (lf 3490077)) (node (node (lf 810731505810817156) (lf 9298113875234985246772) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 8560036937906308562980) (lf 105015911211163) (lf 105015911211163)) (lf 1925227) (lf 3457357)) (node (node (lf 29140078370853) (lf 1098994316951322636) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503794375) (lf 9002857882564526833714) (lf 15503794375) (lf 15503794375)) (lf 13577380161132323209264) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 138548666662936) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577741) (lf 1071972722542493758) (lf 130304007577741) (lf 130304007577741)) (lf 974937) (lf 115457138711701987074490430)) (node (node (lf 87420906365067) (lf 12080021544) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412517) (lf 8781442889593360089100) (lf 64324987412517) (lf 64324987412517)) (lf 1990891) (lf 3227943)) (node (node (lf 6715326495144419672198) (lf 9298113878533520130106) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 95509714816837451367415836) (lf 9445579732637779984420) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 68727060930661) (lf 3473751)) (node (node (lf 88859811120682653817520134) (lf 950352989795991572) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595131529) (lf 9445831947411052724284) (lf 128106595131529) (lf 128106595131529)) (lf 16980549845) (lf 10940039198)))) (node (node (node (node (lf 1597575) (lf 917571) (lf 1597575) (lf 1597575)) (node (lf 90068884532267570048622626) (lf 1071972720797663268) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 15906480325) (lf 2105591)) (node (node (lf 1138699) (lf 112155286683676) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 6936606350433440595976) (lf 25841409253391) (lf 25841409253391)) (lf 1007643) (lf 3318163)) (node (node (lf 79724190736521) (lf 113261241024556) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638307680295) (lf 8781505941087655018510) (lf 34638307680295) (lf 34638307680295)) (lf 15906676933) (lf 3309875)) (node (node (lf 4093878293) (lf 17046683760) (lf 4093878293) (lf 4093878293)) (node (lf 140200551866527) (lf 9003074048749571244070) (lf 140200551866527) (lf 140200551866527)) (lf 69826572574827) (lf 3178861))) (node (node (node (lf 4630683653) (lf 774698303832293392) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 950363986388828202) (lf 24741897609229) (lf 24741897609229)) (lf 131405532684431) (lf 17114816747)) (node (node (lf 42334217707533) (lf 917532) (lf 42334217707533) (lf 42334217707533)) (node (lf 11215841098488869093392) (lf 9002803816279254106120) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1810645) (lf 3293455)) (node (node (lf 29139004465171) (lf 16912449582) (lf 29139004465171) (lf 29139004465171)) (node (lf 12215287960) (lf 9002857866071852417044) (lf 12215287960) (lf 12215287960)) (lf 1908841) (lf 3260741)) (node (node (lf 2080612369) (lf 1098994316682887176) (lf 2080612369) (lf 2080612369)) (node (lf 125908377247941) (lf 8560172052492199690288) (lf 125908377247941) (lf 125908377247941)) (lf 62129856946281) (lf 3252619))) (node (node (node (lf 9597689991) (lf 86871619387416) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292645) (lf 1062965522482430002) (lf 97318390292645) (lf 97318390292645)) (lf 1728659) (lf 141304224653501)) (node (node (lf 918828891648401540) (lf 109961766567966) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92487031319405306755432466) (lf 9445399575458545303564) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 843843) (lf 3440927)) (node (node (lf 954862087049461892) (lf 113261912113206) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224218816401005428890) (lf 8707628904894762926116) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 7449960491) (lf 3440975)) (node (node (lf 88255274414894044026257412) (lf 950352989393338382) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259986953) (lf 9445831941913494585394) (lf 57729259986953) (lf 57729259986953)) (lf 16846315699) (lf 3506559))) (node (node (node (lf 79791760533807327459983364) (lf 10603446300) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6936768500368374268044) (lf 1071972722945146948) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 974871) (lf 1153061709118619886)) (node (node (lf 7600770206283894702214) (lf 900822184887795752) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64325524299797) (lf 8707709956493916209164) (lf 64325524299797) (lf 64325524299797)) (lf 8929278100447367282850) (lf 3162411)) (node (node (lf 10268893333) (lf 13422690376) (lf 10268893333) (lf 10268893333)) (node (lf 139100905971885) (lf 9003074047650059616292) (lf 139100905971885) (lf 139100905971885)) (lf 68726792233005) (lf 3440987)) (node (node (lf 1035927981061849222) (lf 950363984912433172) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7181295691) (lf 9445804930211334963268) (lf 7181295691) (lf 7181295691)) (lf 16443416757) (lf 1335342))))) (node (node (node (node (node (lf 155655) (lf 13087703092) (lf 155655) (lf 155655)) (node (lf 26940786663433) (lf 1098994317488193556) (lf 26940786663433) (lf 26940786663433)) (lf 1679437) (lf 8523800691)) (node (node (lf 84122371432583) (lf 112155286634524) (lf 84122371432583) (lf 84122371432583)) (node (lf 8707709976289488437388) (lf 1099005866588143720) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 2023575) (lf 70927023841393)) (node (node (lf 9346855575561) (lf 917544) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443154611) (lf 8781713105571002810380) (lf 16443154611) (lf 16443154611)) (lf 7047258149) (lf 3457325)) (node (node (lf 2080612379) (lf 13691125836) (lf 2080612379) (lf 2080612379)) (node (lf 34638576148527) (lf 6936741474914936373286) (lf 34638576148527) (lf 34638576148527)) (lf 139104127639725) (lf 3514795))) (node (node (node (lf 1597587) (lf 83572547584016) (lf 1597587) (lf 1597587)) (node (lf 837764100167843978) (lf 950362886608748582) (lf 837764100167843978) (lf 837764100167843978)) (lf 8707854107422429315212) (lf 2105577)) (node (node (lf 9597722763) (lf 837768490630152220) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 6936714436824497684488) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1728715) (lf 3227913)) (node (node (lf 97316510998665) (lf 7527172396562072010796) (lf 97316510998665) (lf 97316510998665)) (node (lf 12282388647) (lf 9445471637450629873684) (lf 12282388647) (lf 12282388647)) (lf 1892455) (lf 3391803)) (node (node (lf 1302559) (lf 950349690455752712) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 9445525692740786323498) (lf 614467) (lf 614467)) (lf 69826438324303) (lf 3285391))) (node (node (node (lf 13221568645) (lf 100065222246416) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350181) (lf 1098994318964588586) (lf 33538393350181) (lf 33538393350181)) (lf 13893181585) (lf 70926889558125)) (node (node (lf 81000834017453136196747268) (lf 1144027563506122780) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1450156) (lf 9445579717244617195528) (lf 1450156) (lf 1450156)) (lf 16980353229) (lf 3277077)) (node (node (lf 83417800140907063963435012) (lf 112162266251316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638576115755) (lf 8781713109969049321492) (lf 34638576115755) (lf 34638576115755)) (lf 13282160193960349040680) (lf 3424585)) (node (node (lf 352291) (lf 950356287794053132) (lf 352291) (lf 352291)) (node (lf 8412670170696942895236) (lf 9003056039848619868208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 70926084202545) (lf 3391869))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884139) (lf 1044951124644003900) (lf 130304812884139) (lf 130304812884139)) (lf 102762974726248130400632852) (lf 9445872513899808129212)) (node (node (lf 43433863553039) (lf 138549069316126) (lf 43433863553039) (lf 43433863553039)) (node (lf 8929061900174174208146) (lf 6936723446222775697420) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1925349) (lf 3195173)) (node (node (lf 10268893331) (lf 109963645616186) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860077) (lf 9002803831672416895012) (lf 68723570860077) (lf 68723570860077)) (lf 16846282987) (lf 3391829)) (node (node (lf 1026915284114751620) (lf 1044951121556996110) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532535098123517960) (lf 8781695117560772362300) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 68727329300533) (lf 13087473688)))) (node (node (node (node (lf 1138821) (lf 1135014320695902262) (lf 1138821) (lf 1138821)) (node (lf 57727649128485) (lf 950356289404665892) (lf 57727649128485) (lf 57727649128485)) (lf 12249052438445024641036) (lf 2023655)) (node (node (lf 110511187435657) (lf 94561087356956) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026184060971) (lf 1099008065611399276) (lf 61026184060971) (lf 61026184060971)) (lf 5973286937) (lf 2105597)) (node (node (lf 26939175854089) (lf 954875276826345512) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443220149) (lf 6936723447322287325198) (lf 16443220149) (lf 16443220149)) (lf 7852564549) (lf 3211569)) (node (node (lf 10671579275) (lf 13825343566) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705583) (lf 8707655927592038826022) (lf 69823216705583) (lf 69823216705583)) (lf 139104127393965) (lf 3309923))) (node (node (node (lf 1409359877) (lf 9663905808) (lf 1409359877) (lf 1409359877)) (node (lf 1053944578863022218) (lf 1062965521677123622) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 12322920488879339945998) (lf 8389615675)) (node (node (lf 13624500363) (lf 12214255644) (lf 13624500363) (lf 13624500363)) (node (lf 26941189333009) (lf 6494001586253917896712) (lf 26941189333009) (lf 26941189333009)) (lf 1126020867216195738) (lf 3195149)) (node (node (lf 792713258540826760) (lf 12482723886) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16577388711) (lf 8560081965106489327636) (lf 16577388711) (lf 16577388711)) (lf 16040927463) (lf 3309885)) (node (node (lf 105014031999119) (lf 950357387037261832) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 9445831937515448074282) (lf 1613893) (lf 1613893)) (lf 140203773485263) (lf 3441009))) (node (node (node (lf 11074183301) (lf 113259361976336) (lf 11074183301) (lf 11074183301)) (node (lf 59927477755949) (lf 1062965522348212272) (lf 59927477755949) (lf 59927477755949)) (lf 1679505) (lf 114852675792889672658419804)) (node (node (lf 112711552868493) (lf 139646433361948) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 9445777875628221857800) (lf 1466419) (lf 1466419)) (lf 2105565) (lf 3490073)) (node (node (lf 117108257235091) (lf 138550545711156) (lf 117108257235091) (lf 117108257235091)) (node (lf 105016045559987) (lf 9445831925420820168724) (lf 105016045559987) (lf 105016045559987)) (lf 15638257865) (lf 3375437)) (node (node (lf 1400995) (lf 950367282910494732) (lf 1400995) (lf 1400995)) (node (lf 6912811079) (lf 9445831940813982957616) (lf 6912811079) (lf 6912811079)) (lf 70926084153393) (lf 3506557))) (node (node (node (lf 1122313) (lf 113259898847256) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 1098994320172548156) (lf 130304007577765) (lf 130304007577765)) (lf 1098999269653364884) (lf 115457138711704186634747998)) (node (node (lf 81604190059559036492267526) (lf 376872) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538661834773) (lf 6936768482219049484300) (lf 33538661834773) (lf 33538661834773)) (lf 1925351) (lf 3326245)) (node (node (lf 10671546515) (lf 12483166266) (lf 10671546515) (lf 10671546515)) (node (lf 68723570810909) (lf 8560136017098110894116) (lf 68723570810909) (lf 68723570810909)) (lf 15772246187) (lf 3539285)) (node (node (lf 30239724216359) (lf 1153037512614084622) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147913) (lf 9003074060844199149628) (lf 128106595147913) (lf 128106595147913)) (lf 112434676543674628493180980) (lf 548892)))) (node (node (node (node (lf 1138823) (lf 13691805772) (lf 1138823) (lf 1138823)) (node (lf 10920940892388331913224) (lf 950367284521107492) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 12249124504285601103884) (lf 16577781943)) (node (node (lf 900803497552822404) (lf 954857684640038940) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 34637904994319) (lf 1153055659186454644) (lf 34637904994319) (lf 34637904994319)) (lf 1007699) (lf 3252619)) (node (node (lf 3288473613) (lf 6863008545114027376684) (lf 3288473613) (lf 3288473613)) (node (lf 134702322458773) (lf 8707655914397899292686) (lf 134702322458773) (lf 134702322458773)) (lf 15638241477) (lf 3162419)) (node (node (lf 15944730714125) (lf 138552693194836) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216672799) (lf 9002857875967457067046) (lf 69823216672799) (lf 69823216672799)) (lf 1135037413930401964) (lf 3228009))) (node (node (node (lf 2483134469) (lf 79167924535312) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 950356289807319082) (lf 26941055131661) (lf 26941055131661)) (lf 16040714383) (lf 16980599019)) (node (node (lf 42334217674763) (lf 13690830876) (lf 42334217674763) (lf 42334217674763)) (node (lf 62125695672361) (lf 6936768480020026228744) (lf 62125695672361) (lf 62125695672361)) (lf 8389369933) (lf 3326221)) (node (node (lf 12013723795) (lf 13825065006) (lf 12013723795) (lf 12013723795)) (node (lf 1499317) (lf 9002812830075578630164) (lf 1499317) (lf 1499317)) (lf 16040911015) (lf 3178821)) (node (node (lf 104464276177038) (lf 1044951121154342920) (lf 104464276177038) (lf 104464276177038)) (node (lf 97926681115943859833552900) (lf 8781496952580097933360) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139654017663182) (lf 3178869))) (node (node (node (lf 1006706695) (lf 139647641436176) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 950363986925699122) (lf 59926403915789) (lf 59926403915789)) (lf 1745107) (lf 114852565098911132447113276)) (node (node (lf 7527046280383705464964) (lf 98966650126366) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 92484965266054652776169490) (lf 6493893502061884063756) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 942181) (lf 3522845)) (node (node (lf 954846693886673028) (lf 102266795671606) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138001528610987) (lf 9445480653445977653284) (lf 138001528610987) (lf 138001528610987)) (lf 7449976939) (lf 3490125)) (node (node (lf 88253503491431971867082756) (lf 950340894765252622) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893165191) (lf 9445579740334361378866) (lf 13893165191) (lf 13893165191)) (lf 13577380161132188991536) (lf 3408255))) (node (node (node (lf 40134926016521) (lf 139648178307096) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460010125) (lf 1098994320306765886) (lf 103915460010125) (lf 103915460010125)) (lf 680007) (lf 115457101795695841518534718)) (node (node (lf 113810124955787) (lf 900818886352863272) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987412501) (lf 9445525676248111906828) (lf 64324987412501) (lf 64324987412501)) (lf 1925315) (lf 3309863)) (node (node (lf 1253401) (lf 112163608428616) (lf 1253401) (lf 1253401)) (node (lf 11658900734476825231388) (lf 8707745998485074772004) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 68727060930637) (lf 3490135)) (node (node (lf 100066766635142) (lf 950356288330924052) (lf 100066766635142) (lf 100066766635142)) (node (lf 15638012041) (lf 9445615775728450175038) (lf 15638012041) (lf 15638012041)) (lf 16980549813) (lf 13087522846)))) (node (node (node (node (lf 1204363) (lf 1597552) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1098994318561935396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 13758931085) (lf 2023657)) (node (node (lf 1006739467) (lf 116553870065692) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 6493893499862860808200) (lf 61026049810471) (lf 61026049810471)) (lf 104576584825608356753915930) (lf 3326211)) (node (node (lf 9731956877) (lf 116559775957036) (lf 9731956877) (lf 9731956877)) (node (lf 11437512784544503578646) (lf 6493992585651732906004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15906676901) (lf 3326259)) (node (node (lf 4093878285) (lf 139654889193596) (lf 4093878285) (lf 4093878285)) (node (lf 105015844192414) (lf 9445795906519405789222) (lf 105015844192414) (lf 105015844192414)) (lf 69826572574823) (lf 3195245))) (node (node (node (lf 4630814725) (lf 94567664025616) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 950367284923760682) (lf 59926403964965) (lf 59926403964965)) (lf 1071970524325265550) (lf 17114816699)) (node (node (lf 42333143932933) (lf 16912449564) (lf 42333143932933) (lf 42333143932933)) (node (lf 11216124826914795126824) (lf 9445525674049088651272) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1810637) (lf 3375377)) (node (node (lf 29139004497941) (lf 17046683694) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 9445579723841686962196) (lf 1531963) (lf 1531963)) (lf 62129454243913) (lf 3293509)) (node (node (lf 2080579601) (lf 1153037512211431432) (lf 2080579601) (lf 2080579601)) (node (lf 117111747289221) (lf 8707746005082144538672) (lf 117111747289221) (lf 117111747289221)) (lf 70926084202605) (lf 3449251))) (node (node (node (lf 10134560903) (lf 10200875032) (lf 10134560903) (lf 10134560903)) (node (lf 97318390292621) (lf 1071972721737187378) (lf 97318390292621) (lf 97318390292621)) (lf 1744981) (lf 139104664527037)) (node (node (lf 1171471) (lf 112160789856286) (lf 1171471) (lf 1171471)) (node (lf 102816619602099) (lf 6272631652368769122316) (lf 102816619602099) (lf 102816619602099)) (lf 942187) (lf 3473695)) (node (node (lf 954862087250813060) (lf 116560447045686) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1548349) (lf 6936768495413189017636) (lf 1548349) (lf 1548349)) (lf 16040960235) (lf 3457359)) (node (node (lf 99517413499013) (lf 950357387439915022) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 8707718990081450033212) (lf 57729259970569) (lf 57729259970569)) (lf 2007157) (lf 3539327))) (node (node (node (lf 79791760605864921497911300) (lf 3087335452) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 1098994320709419076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 103367511432038938879508502) (lf 1153061709118619838)) (node (node (lf 927820697673220230) (lf 13422362664) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 64324987297813) (lf 8781496932788888633356) (lf 64324987297813) (lf 64324987297813)) (lf 1876069) (lf 3244331)) (node (node (lf 10268893321) (lf 138551887888456) (lf 10268893321) (lf 10268893321)) (node (lf 138551150198964) (lf 9445795905419894161444) (lf 138551150198964) (lf 138551150198964)) (lf 110016824881924623630630956) (lf 3473755)) (node (node (lf 1035927981061849222) (lf 950367283447365652) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 9003074085033454960744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 139104664461525) (lf 548910))))) (node (node (node (node (node (lf 155659) (lf 13087719478) (lf 155659) (lf 155659)) (node (lf 57727649128487) (lf 1153037513016737812) (lf 57727649128487) (lf 57727649128487)) (lf 42336231399437) (lf 8523800631)) (node (node (lf 110510650499207) (lf 116553870016540) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941189349415) (lf 1153049062116687976) (lf 26941189349415) (lf 26941189349415)) (lf 135254024700054) (lf 17249067261)) (node (node (lf 1140973581) (lf 16912449576) (lf 1140973581) (lf 1140973581)) (node (lf 134702322573477) (lf 9445795892225754628108) (lf 134702322573477) (lf 134702322573477)) (lf 7852630117) (lf 3457327)) (node (node (lf 3959660571) (lf 138552156323916) (lf 3959660571) (lf 3959660571)) (node (lf 34638576148511) (lf 6567833615037838524454) (lf 34638576148511) (lf 34638576148511)) (lf 130307900154029) (lf 3162467))) (node (node (node (lf 7158066364012550996100) (lf 684626315713904656) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944578930204834) (lf 950363986120392742) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1695823) (lf 140753999134952)) (node (node (lf 11476770955) (lf 12080021532) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 8560027915313891016712) (lf 1450033) (lf 1450033)) (lf 2056403) (lf 3293449)) (node (node (lf 9731940489) (lf 7822338316140471222316) (lf 9731940489) (lf 9731940489)) (node (lf 12282388631) (lf 6936741465019331723284) (lf 12282388631) (lf 12282388631)) (lf 7449944167) (lf 3522875)) (node (node (lf 4228112399) (lf 950350789967396872) (lf 4228112399) (lf 4228112399)) (node (lf 1614019) (lf 8707709972986590625834) (lf 1614019) (lf 1614019)) (lf 69826438291535) (lf 3342703))) (node (node (node (lf 10000375941) (lf 102264245534736) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 950362887279837232) (lf 26941055082509) (lf 26941055082509)) (lf 1695889) (lf 70926889558077)) (node (node (lf 81000834017453136398098436) (lf 116555749425180) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879678096) (lf 8707745983091911983112) (lf 11879678096) (lf 11879678096)) (lf 778319) (lf 3293461)) (node (node (lf 83418980840614172431630340) (lf 113261777895476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665754) (lf 9003074038853966594068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 108807456308923179341512744) (lf 3457353)) (node (node (lf 417827) (lf 950357387305697292) (lf 417827) (lf 417827)) (node (lf 8412670172895966150788) (lf 8781713125362212110384) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 70926084186217) (lf 3416479))) (node (node (node (lf 13355835527) (lf 102264782405656) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 1062952873400885308) (lf 130303739125901) (lf 130303739125901)) (lf 134704470204565) (lf 9335178535360133824700)) (node (node (lf 43432789794827) (lf 139648580960286) (lf 43432789794827) (lf 43432789794827)) (node (lf 8929061901273685835922) (lf 6494019602851450667020) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1990885) (lf 3227941)) (node (node (lf 10671562903) (lf 112162668904506) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860061) (lf 6936777502612443775012) (lf 68723570860061) (lf 68723570860061)) (lf 16040943819) (lf 3424597)) (node (node (lf 1026919682161262724) (lf 1062965520066510862) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 110514274869385) (lf 9003056046445689634876) (lf 110514274869385) (lf 110514274869385)) (lf 68727329169461) (lf 107214597963804)))) (node (node (node (node (lf 1204357) (lf 13087752250) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 950357388916310052) (lf 57727112224777) (lf 57727112224777)) (lf 12249124496039062568972) (lf 2023607)) (node (node (lf 684626317392527492) (lf 810742494416699420) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 34637904994343) (lf 1153051261139943532) (lf 34637904994343) (lf 34637904994343)) (lf 761931) (lf 3162371)) (node (node (lf 3288473615) (lf 112157702848552) (lf 3288473615) (lf 3288473615)) (node (lf 12148056213) (lf 6936741461720796839950) (lf 12148056213) (lf 12148056213)) (lf 7852564517) (lf 3244337)) (node (node (lf 12550660251) (lf 138552290541646) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705567) (lf 8707664934791293583398) (lf 69823216705567) (lf 69823216705567)) (lf 1135037413930598604) (lf 3342691))) (node (node (node (lf 2483101701) (lf 1134986279256293392) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 1071972720931880998) (lf 1417261) (lf 1417261)) (lf 12322920488879339913230) (lf 8523833403)) (node (node (lf 1155085) (lf 12482723868) (lf 1155085) (lf 1155085)) (node (lf 62125695688745) (lf 6936723444023752441864) (lf 62125695688745) (lf 62125695688745)) (lf 6241820749) (lf 3244301)) (node (node (lf 3422724115) (lf 1135009369000722478) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841255) (lf 8707655917696434176020) (lf 105015642841255) (lf 105015642841255)) (lf 15638257831) (lf 3326269)) (node (node (lf 87421510402190) (lf 950362884595482632) (lf 87421510402190) (lf 87421510402190)) (node (lf 46734412161093) (lf 7231970450385677025328) (lf 46734412161093) (lf 46734412161093)) (lf 140203773452495) (lf 3457393))) (node (node (node (lf 13221666949) (lf 116557896908816) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 1071972721602969648) (lf 59926672416781) (lf 59926672416781)) (lf 1646737) (lf 114852675792889672658419772)) (node (node (lf 112711552835717) (lf 86864505929758) (lf 112711552835717) (lf 112711552835717)) (node (lf 32439284441139) (lf 9003074032256896827400) (lf 32439284441139) (lf 32439284441139)) (lf 2097372) (lf 3391773)) (node (node (lf 117108257235077) (lf 139650057355316) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001528627387) (lf 6494001601647080685604) (lf 138001528627387) (lf 138001528627387)) (lf 15638241481) (lf 3391821)) (node (node (lf 1466531) (lf 1062965519932293132) (lf 1466531) (lf 1466531)) (node (lf 6912860231) (lf 7010609522600271380530) (lf 6912860231) (lf 6912860231)) (lf 13577380161132323242088) (lf 3539325))) (node (node (node (lf 40133315338247) (lf 116558433779736) (lf 40133315338247) (lf 40133315338247)) (node (lf 103915728511117) (lf 1153037515701092412) (lf 103915728511117) (lf 103915728511117)) (lf 1098995421161226388) (lf 115457138711704186634616894)) (node (node (lf 81605370651179753903570950) (lf 7516569640) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 64325524299827) (lf 8560081960708442816524) (lf 64325524299827) (lf 64325524299827)) (lf 1990887) (lf 3162407)) (node (node (lf 10671546503) (lf 138550948364346) (lf 10671546503) (lf 10671546503)) (node (lf 68723570745373) (lf 8707709969688055742500) (lf 68723570745373) (lf 68723570745373)) (lf 1941613) (lf 3359063)) (node (node (lf 56628540153895) (lf 950349691261059092) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638012101) (lf 9445795918614033694780) (lf 15638012101) (lf 15638012101)) (lf 16443662517) (lf 1597468)))) (node (node (node (node (lf 1204359) (lf 13826023502) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1044951123033391140) (lf 1400875) (lf 1400875)) (lf 13758980293) (lf 17249001717)) (node (node (lf 900803498022609030) (lf 94565516541980) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 61027123601455) (lf 5239505895649074839560) (lf 61027123601455) (lf 61027123601455)) (lf 1007691) (lf 3260675)) (node (node (lf 3288473609) (lf 109962706092076) (lf 3288473609) (lf 3288473609)) (node (lf 9002857884217955877012) (lf 8560136005003482988558) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15638241445) (lf 3195187)) (node (node (lf 33537051025421) (lf 139652204838996) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015911309471) (lf 9445579733737291612198) (lf 105015911309471) (lf 105015911309471)) (lf 1135037413527748780) (lf 3309929))) (node (node (node (lf 4630618117) (lf 9664004112) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416811) (lf 950357389318963242) (lf 59926672416811) (lf 59926672416811)) (lf 113813078204559) (lf 16980598971)) (node (node (lf 24740957921293) (lf 13825064988) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695672337) (lf 8560081958509419560968) (lf 62125695672337) (lf 62125695672337)) (lf 6241755165) (lf 3162383)) (node (node (lf 7748434236364146507923) (lf 14227767342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499289) (lf 9445534687845413175316) (lf 1499289) (lf 1499289)) (lf 15503777959) (lf 3195205)) (node (node (lf 855771350710796430) (lf 1062965519663857672) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 117111747322053) (lf 9002857881465015205936) (lf 117111747322053) (lf 117111747322053)) (lf 139654017630414) (lf 3277173))) (node (node (node (lf 2617319431) (lf 9371873810140984098832) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723149) (lf 950367285460631602) (lf 59927477723149) (lf 59927477723149)) (lf 1728707) (lf 114852675792886373586534460)) (node (node (lf 918828891648401546) (lf 100066161770526) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 92487031319406406334308386) (lf 6936642381429482881036) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 827459) (lf 3359007)) (node (node (lf 954862087250813074) (lf 109963377180726) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9224227824150620029082) (lf 6494019616045590200356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315742795) (lf 3359055)) (node (node (lf 88255274378863047984037892) (lf 950349690858405902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 8707908135768241799218) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7852679219) (lf 3441023))) (node (node (node (lf 40134926082057) (lf 7822320290746845429784) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884133) (lf 1044951125180874820) (lf 130304812884133) (lf 130304812884133)) (lf 974931) (lf 141304358887615)) (node (node (lf 113810124955783) (lf 954862082686615592) (lf 113810124955783) (lf 113810124955783)) (node (lf 33538661720085) (lf 7231970430594467725324) (lf 33538661720085) (lf 33538661720085)) (lf 1925283) (lf 3326247)) (node (node (lf 1677893641) (lf 113263120072776) (lf 1677893641) (lf 1677893641)) (node (lf 103916399665325) (lf 8707908128071660404772) (lf 103916399665325) (lf 103916399665325)) (lf 68727060930605) (lf 3359067)) (node (node (lf 126456052375714) (lf 950357387842568212) (lf 126456052375714) (lf 126456052375714)) (node (lf 1044945627757707400) (lf 8707908142365311565886) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443547861) (lf 4496670760)))) (node (node (node (node (lf 1335435) (lf 16912769148) (lf 1335435) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 1153037514090479652) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 14832738445) (lf 17248985321)) (node (node (lf 2885787659) (lf 7516569628) (lf 2885787659) (lf 2885787659)) (node (lf 61027123585067) (lf 6936615357632695353352) (lf 61027123585067) (lf 61027123585067)) (lf 1810643) (lf 3350935)) (node (node (lf 97316511015049) (lf 11543642156) (lf 97316511015049) (lf 97316511015049)) (node (lf 11437512780695877238806) (lf 6567779561946705330196) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 16443547845) (lf 3424567)) (node (node (lf 6241361933) (lf 950336496316022792) (lf 6241361933) (lf 6241361933)) (node (lf 139650796044470) (lf 9445831935316424818726) (lf 139650796044470) (lf 139650796044470)) (lf 69826572574799) (lf 3244397))) (node (node (node (lf 9463472261) (lf 9664053264) (lf 9463472261) (lf 9463472261)) (node (lf 33538124898317) (lf 1044951123436044330) (lf 33538124898317) (lf 33538124898317)) (lf 1695949) (lf 16846315707)) (node (node (lf 42334217805837) (lf 17046683676) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494582086001678942224) (lf 8560136001704948105224) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 2072797) (lf 3522833)) (node (node (lf 46731190542357) (lf 100067638165556) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638710399027) (lf 8707745989688981749780) (lf 34638710399027) (lf 34638710399027)) (lf 62129454243881) (lf 3342661)) (node (node (lf 1946361873) (lf 950340894631034892) (lf 1946361873) (lf 1946361873)) (node (lf 8412670172896167502018) (lf 8781532981377116962864) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129856946225) (lf 3187075))) (node (node (node (lf 11208302727) (lf 94568200896536) (lf 11208302727) (lf 11208302727)) (node (lf 103915460059301) (lf 1098994319501459506) (lf 103915460059301) (lf 103915460059301)) (lf 64327135043605) (lf 9445872513900345131228)) (node (node (lf 43431850270731) (lf 113260301500446) (lf 43431850270731) (lf 43431850270731)) (node (lf 6863008549520194945170) (lf 6493992581253686394892) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 876611) (lf 3490079)) (node (node (lf 1237015) (lf 12214730806) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 7231916400593078714404) (lf 33539064504349) (lf 33539064504349)) (lf 16846266603) (lf 3490127)) (node (node (lf 125906229502117) (lf 950362884998135822) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101532535098123534404) (lf 8781505966376422457404) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 68727329415253) (lf 89619861569552))) (node (node (node (lf 79791760605869319544422404) (lf 98959536488476) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707655931444491223180) (lf 1153037516237963332) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1728711) (lf 1153061708850118846)) (node (node (lf 927828394321764490) (lf 13690830888) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685058227) (lf 8707745985290935238668) (lf 12685058227) (lf 12685058227)) (lf 7315726437) (lf 3260715)) (node (node (lf 10268876937) (lf 139651399532616) (lf 10268876937) (lf 10268876937)) (node (lf 138551150198956) (lf 9445804912619148918820) (lf 138551150198956) (lf 138551150198956)) (lf 110016382146554406048989228) (lf 3490139)) (node (node (lf 26940786663461) (lf 1044951121959649300) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772262603) (lf 9445795942803289505896) (lf 15772262603) (lf 15772262603)) (lf 139104664330421) (lf 1597486))))))
set_option maxRecDepth 524288 in
private def p22708 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x111c48c891b07960fe42cf83e319b610a2234c8e908c612ec48f8ce1122e15042678455191e248419c83370c4a186c3108381122611a4236836d183205fc0bd8abf16da304410081fb17210fb61f684868ed7117c52847678bce326a231cce1123a245c647892111d21dac42f813f00ee335425c84630ece247a66ac077027e12e434184638912114c267891f097a150448c83af07ca1d94231476b923a23a4647891719ca33a23b3c7670d16248a3b3c541091218ac3a88919089a20f421f82b900ea246c1e5859f07c61d162e98cd50e891d462448453097215d41d78cef08c61dac3b387850f7a1f343a88653033a1052677c4b903360664329841519d71f343aac7850ea93396672892099d3248448f854119d633a264dc45309720db464d4ced999e1f32675c92106721884312838112260db45f34ce98912114c25c84cf097a24642ba83af08c21dac3b387850f7a1f343a884150816067424b86548e871d0c3a74ce78a2e154264dc6510286326a672c5e70672244a671c76507bd338648f8c8f11d2113c224883d05960ae441e891f124224642ca80d70aea02e45784caf839232ba66fc7bd0e891b5639986d48e331eec38c4c938c5e13241c486070cdd1c966498724981b18bc1c48c0c99bb02bc2084cdb8eae1d0266cc45308c50ede23483b70772164a66bc3cb07c533563de87ac99a70ebc1ef469980121e0c34c4cd18a2613ea365c7470d95333e3c2876a8d7f1ccc35f47578fa61d5a666c3931989332e3e887a8995b115465643b788aa0eda3d7c7b10f5d3326305867c998f0e6c6454cad8be632b2384c7330e1133160f6832099871f64383c7b10e0d32c622a8cb09983130c333461386c219421ccc3990c25022e21a80fe810b022c0428026997f1f1c3924cbd88a60ebc2304cbb8c56327265cc03f01a91dbe3e9876f08f90dce3948372996f1f643aec7b10eb930361678c0c98130e6c6044cb58d1232ce25f84ce996305442364caf8a2e078a656c4c308d931e622a8c788dc31ccc370471f85f22daa31dc7bd0e3d1826306860909f518e631d863909f532ae0238153003a0362237c45508dd32a622a84c108d9329e22a846c876f0edc2344ca588aa11a204cc55d18c9025e04b800b0131328e25f8662994314b464fc5130aa12f3e1678bce81e7063407981ae8e431ccc39047d18fa61f4264ec4c90c0e0e5433747c58f8e1f1264dc7c9192e119264cc7670ca21ef43e447658eca1d0e3e38742992f1ef43b34397872e05c46044c958f8a324e3e387d48d931d943e386c8992314b433d46df8f0a1b7a367c7c70d9d323e25f868d099d323631586509917059c60441d7807a075a2cbc0a70b2d1bbe37787bf0d45184e31e86130cf914de280854483f7072c29b81fa98ef072c645832d090e14dc63b4c8b839607dc630c60d18c1322602380d8990f170c15e46cd8f0a1b32642c0a701a1320e38a86e298cb144c2c940db839e319206bc0d7001a036a640c55b0542028410e4c7f8a5e30d2395c7a50e5531f60dd885898f7028414d821c98f312ec2364c7780d607e263ac0a9045131ce1d18409076931c637d86e298df073c18285d905c51cf63c1873c98db30bc3714c498b763122635c3a308be0eca634c1cf09da13cc0fe801705cd0a7e2ad829e98cf06846314c65802a00740fe84ef05cd318e04e8109018107ee03581fa98c314dc2434467809e119a3cac7bb0f290d060e28341184d1ab63e086ac98bf1bf434a86d698bb045415d468f8d1e002262dc065045213b40fe4c5982120aea62bc6ef0f7e1c2c15d46918d22002262ac51d0b2106b60d680f898a7149c628c5c30a89108e2b584ac878f0e9c21183c6989f0e8c286845f076931361848c368e2b1efc38a47b98bda052434d87b898971c643dd86fc989315542938c478afa30e6270879b0f7e1e1a334cc390e29198633084a10cd131160ce8370988704540604c41874e0f1a61fc06b090d30f6296855098770e8c1da85ed0e761ede3d287b698731efc3944c378392012413a81e0986b01940fc4c338d5a1f043864c3183ea07dc00a84ed04591e8e29081c90622078a34fc69f0f4530be3df86ee8de70724028852303cd1a5634a86f28f1f138434f878e985b0ea4033843b0a660f5a615c58f0ac3157c2b084ac98531bbc3df870a983f072461481e509c6139460f4c29801600340fc84ed04510b5609782d4984f068404f823f06e2086437d8728984b0e9c028852307851b1e1d380510a460f1234dc69b0d8d1ed63da86fb8f7e1bea611c6f10e2f1f0438b4c21838e001402982d9063207ea60fc1f9002a08a2359c7830d65307635787398f761ce260dc5d905c930660e480510a460792373c7bb0dcd305e285803903b51e2634a878909c1165e2b482288b2b165427285968daf071402c829b03e104063e986d681ff03fc00a8100982b015c29481f0982702a42b1822c8e8f1ec43a34c1188aa121a553c20703fe2a9a607c0a704ba03424e5c5690b651d7e4e584868c8315ac114463f8c8218fc27d4567831a009a233c3a708ce147c1e345658ace1594256454b8f8e1d922a4c54b09a21522350c6a10ebd16de2b4822c8b6b16dc27685b4981b061c1af8346981715642be45898b0a162427d4c09831e06c214fc1c5053e0d0410d4c078382075a602c04701a5) (q (ReplayFast.packedGroup 6 0x342e29a8d0a9ae312ec26740f581ee03d40134d6f809635b605280d29ad7029c0694d69809a014420146db89ca16ca18fc1c3038e0c7a265c6dd0eba1b6c26580e307961a74249842a9a3b0fe42cf84111a3a19b26b3c4bb1acb3294653804f02a5358e00580d29ac331840fe4d5f8726159a648c0470096100a2b3c5a907960fe4648867488fb1d7423e416f9ab606d40d9816f0acd350e0248d429abb029407e4d5b831605b40d84d5985de0c72693cd27076104de0c581369aaf151c03e8d558d4e1e5a392cc0d0e4a324a6a9c03f01a532061fc842c98e705bc63947d387f20f2c3e94c1587f2305464048578992131c42b4d518c5a15d4329476f87961dba699c0eb1a6606a2230c4af075e11823b9c7730f99353e37386ae9a9b15ec3294d479a8e353c6a68ba104a22b9a6a7c231048e09145744d4d847208ec5764d479a8e2d7456f823f16ad351e6a38add04962d626a5c231049209145d34d49847208f45d94d47846a08cc5704d45809a14840f44c41809e31021f4c3e9090d1c86257841118fe119238fc7211a8a1c7c5ea4d4585de0bcc5b9472197021c845f94d438a3a09e40f44d41875e3362676cced191919563e486549a7f0284145821897b70aac5e3472185d62f6a0aec7210fb9055e0ae800f02ad34f600680909a7712246404d39856216842e94d378152009a3c5c0a90f151d9e31587669a6b15a41144c558ac63152699ccef085d34c6072842e8c27179c3094d2f8a5a18e2674c38d19d134b628c8d2b8aba13ea309c62d0c2534a63bc873d0761349e39f86ec8b5f2f0422f8b308b5b16bc2d684fa9a4b146c1e14d23828631ea690c18d01ea06ba67fc59f0c561f4467f867101ba0e0c0da4d1f817215d457d43d787ae121a230c46118fe105268ec7550fb5346e28f83be880310042124d19814a034268bc497082134561fc87709a27012c1e04d118096343e28f83c49a1b0f2c5534d0b80ca07f2684c6870c62341e305867a9a0b10bc08685d29a07181c62d4d018a46310267fc7d10eae18ac2cf866d08f210ba67ec75d0fb219ca67dcced0c991a5e26481610c0e1a5c3ed866c99f310a465b866c99ef029406a4cf5896205042f3846499e30e6c6784cf38122005c0a94cf18c7a19f2677c75d0db933a62d0867099cb18ac3364ce3808e0342670c4970cd9336e2aa84ff0a8e15fc66ac77f0f251d9600e81528acb1d9423044398aca10e41d54ccd879610aa64dc04507810ffe1ff84ac992332dc2144c81875e33642058c7f8ea61da263ec42f196e19c263dc4af075e338c66c4c758852173c350c6a10f651d0e1ef8743081531ce0b6802698b718ac3374c4f835e063c1cf4c3b8aea174261ac51f078530c61e5842e984f168c2174c2187f210aa09bc16d026d1dbe3b78762983f1a643bc4c1b99060b6260bc515078530562dd84288ca312e431683670ca1304e028852303d12a9e1fc84289247013c1e149218f8e030a448c5a1072619ca3e9c59f08511f1e19386ae88c7118c44847c18082011420147bf80c2121a3dec3bb19491eee30d84868f6315d43d3c40b08521d5c3a643b788aa0eda3d2c50d18751e760e58c208f33071461343418c0e33320dec1bd18f90a26144834083af14440eb478d839a30c23c5c1cd18b51e1e0e18c7a8f0b14246394783840a2a9a16ac1c705a91e061048c148e67070460b42d9838e0b6216bc1c705ad0b6e0e382da83e3070c0f8421d838a087210cc1c50431087e0e2821e8437071410d43b187460ec21d9c3a307650ed61d183b483b707040ed442b898e10aa232c45308c9118622984608cdf132433741a9899606a2338c4c90ce119b6264866c8ceb132433a442f898e10ba214c4c7085110b6263842c83b307040ec41d583820752393c7330e4d1dce3c287728d2f1e1434b46d38f0a1b4a3a4c7850e910c9e3dd83268d871eec36146a58f761a92348c7c10d211cde3e087368dcb1f04372477f8f821e723a9c7b10ea51c163d887048d3b1ef434e46f98f7a1be23a5c7c70e951d3e3e3874e8ee31f4c3b847238fa61c8a398c7310f4d1df639887988e7f1cc439f43fd8f060ff235dc7830d751a9e3c186a68d8b1e94362477b8f7e1dea347c7bf0d1d1ade3df86b689c31e2c270477b8f0e13823bcc78d09c112763c0849c8eef1df424e47758ef612723b9c77f09391dc63bb849c8e971de424e447d8ee611f234ec77108f91a5e3ba847c87fb1d2c1fe40098d3a0022349c69700110c9e349800883e714a40e181f2826b0c142ec8135064e0b8a48fc167036119ce2648672923b00ec627491b838a320248cc1cd18e9245e0e58c348b2f07342cb4913839a304a42fc1cf1835190629a89ca8b6f0734320446b839a16da0f4c1c903d1079e0e481e6877f0e9c1df43c5874e0f1209bc45b026d078e0e481e283cb07240f241e1839207820fec1cb03f908960e6822483f3072c0fc41f7839607da0fac1cb03e9100e22a846a87570eac20143c1874e0f021e1c3a707850f5e1d483d6845b07341164227839a089a115c1cd045508a60e6822885cb073c17242e7839e0b9a171c1cf05c50b7e0e782de85c3073c170483d839631fa308c25b183d0f4e1e9848688db00fc04744698c223242231c46311d212ec267891f19c21a2c48b89230a821324234885f091a01dc0df883d089a) (ReplayFast.packedGroup 6 0x386608d8e2298d3062c70c456d8ada392206dc32f06a2036c634822c99ff1a1467f4d5f8c0e357a691c4891a453a762a686268ceb11e433a4abb8c962aea183c3070bb317643004e9b8502391c13d4ae1849e2b82739c5e71ce53a6631586529d2f116c22c82e29d2b15dc32940e781ce169c60f4e6d809239b21c5c38b12a91cee362873a9cf718b42bb8e7a877b0ef42014ab7857201d455b4e9386d235ca748c94706be25a21b1c36308c53a3e2cf88b69d1b04fc2324e8b827e2522744c0110046054a24ac7d30b3e0fe41e5875b19f2125434e4e87827205e20e9c85d03a6218a742c04d02b50dce38a8372986b100c61a8ca69d0708146dc4cc18bfe3302740c4a10cf933160b18391198939fe28d8519194939f61e580eb0d43168c35046cb82f21b2c66b4c278796309a739c36b1ce539ee1b28652993312c464c4e7980b6009a689c41d1a2539de28281da9ceb0b6c26a81da9ce715dc32740f980ca03e2732c40b1cca1932248c6d10daa1d4c3e7849087770eec5c546a18ba61a842174e719cca193a737c7af0f95185630a83d29cdb098406a4e6b8a360efa734c6950d5d337613e827b0ade33721d5c56d0755104e73284129ccf11e45534c91875a103a583cc911c9502ee05d8b069ccb0eb42ee8b8a9933050464c4e638c5618b44b84cef81d606a46778d169cc30fe43ab87711cbf11d45534e5d886a04b272dc0491c71390e2718e429cb3029402d80f89a030144680447d8fa60f2c23e477587f20f2c34e87749caf147c1df4e55861e394e02681e6869707140e3834a83d301340f44e51814a03e2727c4eb09ee164a0fac1f503ee01a46304e4d97da2f241228b7a9c9731e461a8e089c9302b4116448f8ac608aa20ac1c9039a09ea207c40f091e105260bc3ef182d0c0e099830305c5391e28e81e69c8b158c2c74e4389da163a215c0e30855390602d808e8cd319a41b84e3f865e0b9a71ec2730b2938ee27384f30b1d07a628e81e881ab029c06a4e398a42079a71bc3d1182138d63e187d11975310628d8c409c671f040c04e318b46345c35085d09c5f168c68b86a11875345e2d18c8089231244329466f8f521eac3e8874f0cde12462488d169c5b1d543d94e2b96c635245d14e29949a2a042e18a8a87530ea422b84868193032406580269c4f120c0c04b5f975e2d7c1298bbc9c4b2ebc5db845f1655388e02d803f012515963ea8cbf068d0f7e22984af0e95020e2b283de8103020400080829c43167c70fc673196e320270ec1690112060270dc59f0ba135062578d409b2b081c6ca4d51896a35426c8c2351b21224630388909c3305b40d74d49846235221fec3a507f92ab60538aac9c2f010c0f04cf5891633d20ebc1c103ad1e1601b87849a8b0c546a24439895a02ac21c47a787f21e9a3d8c3f9096a1ec270ac18f035d33361fc8ccc9c27115c1d4860b090d32662f38c9908c938463ea87c50c992fe62ba8d1c971712ec6524b53897a133a558c3af17f12a865508b8b0f062d4c1058ab09c1f07446bc825304710d4e1a984ac97172a8455b8b6104022e2a706c4570752183c0b5848682e705cc2434e0b902a0ebc40c4c7b9b1a163c2af867a982b0f2c25b848d075e04fc66c8c7b0ec61d5c60a4cfb896233ec2324e098976100a32bc2b71c11193e32784910cad38262bb85d09c0f02a469a40d1802a03421e3c04b0a360f1a614c05918511e060e187809907320c16d4e0580be023a701c12701a1380600880d89afb01246be4dff8a2e37f602481e498e331c46cc4dfb865237e629781f69bef175c16d4df5841a37ce12388e89be300d46f24def8a2e37b602181e49bd7117c4644de98622198a492c409124937462878dd098cf00cc6334de787ea024a6f2cd4f03b5378e29781fc9bc306e443a4ddf91c20ebc46d4ddd8332318a6edcc7103b5376662582d89baf14bc6eac05f03f9374e2ac821c9837175c0978c1b03b5374601a81da9b9f14d40fb4dcd86ea0304396c6b30e59372e03281f49b9324d4071883e9b8f017c0fc4dc580be07d26e1c05f1b8314bc0fc42c3822a0b0a6dfc10500aa01e26decc6d0545353e6a780c09b7706640604db980ae36b26dbc53503f136d62ad821c9b67170c6d8c5270a8d36be08180d2854701641518dac91e3017c01348cf919e0e544784dad8a5607c26d5c8e7037622fa6d4c825106606e44164da7815211aa6d2c883120e0d9c47c4da38a8e1df437b4da180b603ea6cfc30106b53676325888a9b3714d448b4d99806a07526cbc035180d365602c852918530a4415f8c2903e1364e26884d90afd1aa639f86a89b23027c143821c9b1f16a43384d6d807e046c6b64d8d8aba163a6c5c4c30be632921f9c3f30a2a01141e24461891211826c4c5130a32189a624c4ff189133a63178ce899fb167c3e9860719f9361e5768b5d04aa2eca113c227045a029c1424d85808a14541f983c2969f158c28e82630b252ab6130804901b1147e28d851f0cc12a86556820d040e08445504aad969e083c1018aac969f2d3c5514d8382fe055a6bccd831af22ba411e8ae09af3090c6bc4d8395f62dbc11d8ba6847308e411f825116b508e6575823915c53606101820716b935fe0218d7d8a3a07926bdc52103c535e612a8b589aef15a41134b4f84122d3a6bac04702b535ce25b80bf0345))) (q (ReplayFast.packedGroup 6 0x2e2c3ec88190eba34c4051442b8856323c410442b9c1a201c0718eb10dba1d7436c81890c5a10bc40a83f9096a10aa217c62d1c1a201c0718eb1097a20742178e231045169e40b87e50fde169c40a81bf0ce9169e2d388190fca1fbc61d81bf0fc530ee40e8c150fbb113c40846e18b3e0f3234ec7e503721fba33ac44d0fc510be37087dd0dba1d742cf838f0cea10ba328c4890d3910ae263874b08ea10aa313c62f0b3e19c22d3c3a7002600947048b8b0bf6054a0a8c5fb02a1155e3078171075114f64c885a3127910b628083dd18d50ff63458626879b0f2c1d787b0874b15d425a83f9074a10b43ac87570e9e1ea420881150ba10e962ba84b5020e043c61d8e2d08210c1e29083068697107406940a38faa1f142588e7b0fb21ebc3ae87d719be32fc31784c90912114c0c38367068e19441a5874b1aa2194c1a485d70bc60e942ab80a3043a1bf4380878907fa0f342d3853d1a0a335a0bcc48902f23502779ceab0c4d3bc655a8a9f821e2a7a6b1c0a51ac6357244ec3af11392b860ad800b15c13bbe02d81c101f93bb6552820516a13bae2cf8e669dd31f643ae8d0c9a470f2c691415182a211ba76ac1511da93b9e2fd8c789dcb399c3e14ee38c5612d42ba83f90b3e39d473381150e9a10423b9c7731aa1132e24480e3099530fe25e8e2287af30fc1eb408389120ebc1e580828cff12c433f434182c20d02679c04119e534be0528c048cff1224232467d8c1619fc697867c9dc312847114b8797122c4414d8ba097072e0c5c48343170d3b7e1948dce9aab013c1e046c9837e213a0bcc6c902f1152634184ce869b01541ee807d1aaa1522170c34d05fe0b8276ec41d182d3b6e243832d1ac131ae01d8c6a9d3f01740be808e9bef04bc6fb407f8f261e5c74f86a700fd3b66279860090f3102422f88788f73117c01d812f0bae0bd43dc443988723502639cc73090d132e0b18607072a132a63ec5a918f91c2638487609a9b16fc2e48a8299b3291c3258a50981312e41b78d4c8c7b04fc66c44398ec61d5c686439b8d0635c20d9cc09073618f4242843903651b46675865288271b4436a87530f9e194c327849708253b5e0c784ac9d1b12cc7464cf18c1633c276ac5fb19513b4e00a80d29da3182c3458cf0996317ec6584ecf8a2a189a766c4e30a5a18043134d6f883a35ba740c4350b69394e2908e528f0f182c7408e228daf30bc37d86d709b21e1a765c5130b1d3b261568eae854b0abc2d182a49d8f351c13d84629c27384c41140198032007c07e4ec582ce06ba350c0e50d413b0e158893a8997132c0d44e959d2a241415b88369d2b0acc15a8850815702ac07e4e0b9c16204254cc10b020e2a620b4c1690f7d379612a850b1bc92b561218b56953b2a740888ad4870f24b4469838712553526307848696b32d646a58d4917412d665ae8b6f046e2d620c6c18d035d30b630581670d16133c24f84a10946121c6838c2d035d31de0bf8041023e39020fac1f5065631da70ac1671c2939d62cf862b18761ea4733c7570fa2399a6dec4790cd935e625c836f1d2934ce020815a9a5332546a84565879634ca167c2cf0aca324a1a3c62d06ce061c1a3443988721a021bcc63706f21992641c6990e01317e25d8bd38f82392a5b4c62b0d0a19b25b3c3a31a512cee62f87868cff182c33f44d389a6137464181da966b19dc2da4b338a2a0f12591c3ef077d2c7e19586928c2b1bf437387191ce905ae0b5861483c709a418481e28d2707ec0fe8069090d0ed617e8732847307fc6de81d88383005400680928293098c6f740b5838202d40a482f905d62cd20e0c1c104722dc417a8b6684730bb417d8b6883832c7c59082ef1645052605a8b3305e62cea05ac2fd05ee0bc45e940b3802a003404740b19af208e412b824115b9002617e845f038214341d180b303b602c400486930e7e1b1448e80bf029102c605880b5076a0522059c45f07461b8c37486eb0d1e1b1439e8149016624720a3c12f028d3b062eb82d899fb028448d80f10d761c0237bc6f70e0607c4001821c97ab0e5467e4b6b80b635723a1c5c10e851cee2ba83f90972167c31584c907961f4c67c875908ee1d3c3e2874b0822065c32943b58e760ed23d2c45f0bae1e9259bc12f02892c965ea8b37164a0bb45b54b3785ee0bac59b4bd596e62cf41788bd49d7f20fc15c89389d7b005c00e80fc9c3b002c00b815b1c393aee2cf8ce0971f08045c74eb983ce145c1fb46a98a060f7404086a907613ade723828103c13ad60218eb38a2e079a112c0a9044938ce22d845502b5053e0a78e329d6306240b183870351394e18a8e529d3f144437287371d3e0762570c00d01f909461288ae08ad715ac1154ce18eae1f446704eaf83da0a92733ce670cd907e600a81f89d5b00cc0d080c09d570c4471c4d97841a365a754c09d01853a9e02c829103e1025602f80949b0f068444942519d4e0944122824715f509467538af104a2361a753c25304aa09245764ae19d4e2b8456f82571b0d2b861268ae09d4f2d8c571824b16dd0f5e63083d69d4b18c425f86890cc50c8630383209d47115422c8600989f059c62781b499c310bc216847919c106d60b381b49d4318f433d4e9f82820eca724c02b09fe10241ee83b09c471a2c26747bd92e2167c4b645f78bee1ef26a0c4891a81) (q (ReplayFast.packedGroup 6 0x76c375873d0dd21b14037845f123a202c1ec840508aa052c427423980de0764117845507e628f401e851104720efc4f98623148a117c42782fd03b61bac39e869b123a202c20283d90297025c0e08175029602e46a989c2877f08e4037817f07ea025a11cc06f03b207446208239025609ea11cc1d103b201bc02089f308aa0fcc51e8511007a04ac1fa8121077e327c51a89db078e14bc2968a451442290c17e82388083115422d817f00820552620c12700dd0efe095812704fd03ee1ec80968103048c164406f93520efc0378a3f010207640e88d051a8a09fa040c9a9077e28d410588fd077e28d44d4820b005e34ec37586a719fa276c037847f089e11241fb8811005e28d41058d3b0dd61a9c35981d9045e074422a89c304fe044c620807d0102213c4f98003027e0302037ca35041601bc6958a431afa110c22780fb1386044c41b40fb805e082c69d86e3185e34ac5218d6f144214bc37586a719fa276c03281fd065212a424180a5036203ea6beca35022e35f2695c20b005e34ec37586a719fa276c6cd8a2100ae045c03e406f946a0f64695805500ae01bc4ed8a211afa366c5214d2b87b228d408b8a35005e082c69d86eb0d4e01e46be8a430a5a327c0ec81d104fa09fc0bb8d2b13e535f6017820b1a761b9438686e3185e07641178d6f144214bc64f8a410b7e0afc14c891713b535be1498e829a8b11541ec83dd147a106c73543bf877e0b2269dc1d9045e301c2878505148a188c51f4d278a5a349a1dfc49f099e04a44e18103135212a42418123089e11340d789db00aa027469d802f03b208bc22a8d450dd6301c0eb84fd077e28f26a2c6b30d4e030403c81b911a134ee1078d3a9a0b1154682492788be10244934d3188aa116c1858d329a570c2c67d41d9858a076268dc33d103131ae2108e3c878f0c3463541d9946a34ac0ec8a45061a31ac520824908c5076651a8463048e09244e18a4103b208340ff820b147e28846e189a883b30f1c0ec45ed88be27ca1e3c2e905fa33ec4f941d988aa0f1c51e8d1b0a1e34ac0ec86e30dd21c543db85ed0c86351417f830b146e34c44f945ed88aa0f1c51e8d6f05fe0c2c51b89f30bae117c2f64d6f88aa0f1c51e8d4599f627cc22f89489a77189451f4d3190320cf41bf4d2b947209142314d2788b2115c2898d2a9a37115401e8035147a0f1c4e14d138aba16ca682c3d907ba344c51e4cfd80aa043403e4cfb808e38ca635c65d18d5134614884d099af00fc22b845b014a39e25d0c6f50d7603c2571c23315f52b7656e8ae315ce09045764ae384ae090c5d04add95e22e8c11f8bb2846308c4123824f046a2d6a118cadd15c608c45754add846e092456e4cbd848e093c50c4cb7984a394c6524c6f891633ea635c5191d4531562448cbc886f11fc21b84ac988725f41d7899486ab12f425f8d8c86a70d541a94c3b877e346c7674c0d8d0a39d25ffc2a119f9002601c8008963f00d46f24b0780663772354c0310d511e9617a87a48fcf0ac43f3470f807a1c3a553c02b1b7d100e11984028f7314343dc4083895e020a31ec48b0c79217e1238d968c2f08dc30b482384c631521fec60b07f9206617a8df685c30c8c17048178d161e1a408c11d1add203e08d8e58901b122c746480b8a1a31aa04ac04301292026223801a900f010c75547ff84d637fa1d5c2791af902b605683aa8bef13042fb42a98552118a2d2c91709da2462073c5a501cd125626484948d97123436547f5898e39823f3c0e51c5d1f962578d3a8c2712c430947dd89762c1a3bbc66d0ee732dc618473b807e3462393c03f014e380a2c0c559013e1cd439e873f0df61e8435a821f0b020d9c062470f8a22349c0eb46d980be36da34ecbff16fa083c56841e1809a0c3c0f04617851602846e943bd89820ef22d7c5af1799169e5a984508aaf139476c44d183fe043c15d870f0dce1a5460384d11d4d13c60cc8c4288f331bc1cb885e88070a342ad834304350f7e60183df17f50c56652831508050f7e22f8b4a832b34343ac874f096e0fe426383af08720f7c0ca840c8037006c3fa861708f213c441144798aae12ec40c87ef030a205c26384bf104218ac25e881507f20f7c3ea8759103a167c553847916d1155e40b84cf0d0620742d3869d1c1a113c226880710222f5440a44f189ea13c4305868b0b663a8200dc55700350ea63428ee280371fbc3f183a9101e006c0df87e48aaf0ea42ab88231da2203a2abc44d102e20543ff8c8f0aae113c36c880b101a1f9c40486dd8d0a1cea36cc8111abe18ac4104485890a2c7a33ac59f0c0e19b230bc3a9101d17fe2a08cd68037008400d80fd1c2900961d38013004a38245c585ff02a517ee31684c707f21dca217c42f0fc5169e3f181bb0fdd12767048d45171510be3f281bf0fdd02c670780b088570d9c6a843a9902e131c2d38e0d100e0ea43f1844d191e205440e882107f215d43f7862d074e061c2158819171612ec2fd8d711c4620143418725104510ae25a84530eee1d4c20583af0fb90ea67068807098e10ac3fa81670fde384c64781870c5e208425c83a9102a0fe421784bb1032114c24e8727181a0ce4402442f991e2084267881d0d063b8a1d4c42b0fea323c4108e0d100e059c709838907521fbc1d384bd0892133c40e88110d06185c2cf83cb0c4e) (ReplayFast.packedGroup 6 0x102422f8879123a254439f813d0d6a031a0acc041141601bc18489a9018a28d451f821102aa270c08981d9045e09dc52084ff0b92056451e83dd1c92102439e87a10f2e364c2a341598082282c22a845b1a021b1c0288159089627cc41388430282213a0ecca3f02aa0104505806f061226a423f8c13147a0fdc1ee8269078e07a452281d913e509a651e89c3018a28d4252849f14821094127892483b326a40208a0b00de0c246098a3d07ba031451a821108aa117c48541558082282c626806f8082282c037830f0082282c0378a3902aa127c25383110cce29141808a3703b227ca11cc4051a0107ce19f896e82ab055402083ab1415078e33482d483b3066c0628a35147205540208a0b07562904126864b08c6141c03782e908aa1ee41ba8a3d0e5e340434f8405019a160c41782b9111506c66b78293040a315a0aac0c5146a28e44e1824b00de0104505815503ba118a0aac45508b606c40aa8a39138627cc0d0806f0082282c22a8311148a076451e86c707e211540208a0b147227cc4e181a100de0c0451b8311148a076451e8d01080a00cc0628a3504960ba44d48113018e1abc3618177166d076622f88b88363031451a8a391386092c03782e90082282c2418175036227cc01981a1060228dc59b86c50d62318c4ed81810066031451a80411416072422b845b00b6009c04d84f0836301bc020830f141501be25484a708b2116c037835906b60c8c171406f9472116422d82e5146e06c451d833f03b201bc4d48041141601240628a351d6628fc11c82111a0a23ea0ecc45b0082282c22a8e85138628e422c845b05ca28dc0d88a3b067e27cc0d082ed114906c622c845b05ca28dc51c80c5146a010450581b103b2270c1948a2103c6010c02689a913e608140d082ed10fd078e06280411d6e282a0ecca3700de26a40208a0b1a8629040248319018a28d47598329147e288410885c909fe341402b85291b4607ca0d8c45908b60b9451b8a390362116422d82e5146e07644e1806f135201045058049018a28d47598a3f0422078a11cc45508fe0fdc20e8d0080df28e40208a0b1a8606c45208a390082282c2538455093e201c03786f3148a199c4f98a3d0c96078622f895283b303140208a0b015e07644d480431d6d0766057845908b60b9451b8a39018a010450581d9144206c411c804d1d36078211cc0c5146a28e412580af13e60684447887f1d3608440058de3147d076651c845908b60b9451b81b1018a28d410281d903c728fc0368041141611fc3798a3d07ee0f7447a41d98082282c22a851703b2188c72a8a3d11ee17b452241d980821bcc505414b87b21b1a062c0411416052c13484a9094e116422d80c506020b94171832306b103160208a0b029609b45208269147209ac4e180c51352129c22a849f146e0764187831113e6291433381a10c961ee451e8d010d8e0444225882e83b30104505814b04d228e451b81b104da290413589c3094a127c3798a3d084a10244a241b18082282c17682ef13e6394c522414b8082282c3d18a45029601040f08a0a8297010450584a9094e11544f98c19147a117c0a58a3f0a2e37fc65781e313860c0451c8a3706b606843dc88b106ca22520a5c9f30082282c60c8a3d08be0314241818108fe031429d83f7135228f41ee845502ee21da062c0411416010c25484a708aa127c7558a4500de27cc0628ded1c2e306428e8309060228f45208667147228dc1ad845f0c961ee41b18972818b0104505806f13e6010c7558a45094e115424f826b04d209b44e18a391482199c32581a11192117c51e83f10d8d01be021845508b60c3c0bf8158808303144f9804100dd031611c8a3f0a0a01bc0ec81d10952115c22d84830072052c52280c513b606bc0d88a3505fa0834087803f1a761b8c3768c2f0efa047c51081cb00be009c06481c110620f640d38db314763b7c52141b180de051609582c8823f14a475340c583a20764037814b148a047c02d8239147e03140a28203011e288419b8dc4828b00e469d86eb0e7a1ba436280c50d3628f40e881d900de052c522811f00b608e451f8505011e024c0ba83d90762051466b89c30332102452083c714720bdc43f8b37060a28da0a2c0391a761ba4362814b148a073c51b812f05e21fe40a2830d033628e2062c69b147a07440ec806f0296291408f803f138603142048a41078e0b2413d40c5807207440ec806f0296291408f800d036234ec37586b30dd21b1401f89c30332127c34d822f094a11e41ec80c7018a04540038a35012e22140ba842504e228e417b8144836308e451f806f0952120c1018a2101f2371419481b088f31a6c51e81d103b201bc0a58a45023e00e411c8a3f0a0a08bc22d83b10e1e1cf410186eb1442076c07c82e905e211e451b469b80de052c5228455008a0fc4687411f823e046c17ec27b078e09fa0a5c06f029604840a581d9045e00e411c8a3f0a0a0bf40ed86eb0d6601bc4ed869b146a049c58389c28d37052c08181d9045e00e411c8a3f0a0a0bf40ed86eb0d6601bc09289c3013a36ea0a5c1d9045e00e411c8a3f0a0a0bf40ed86e3185e052c51e8c41144208e451f852904061a6c4ed8ea7059228d234dc06f008a016c34d4c4180de011402f869b87e2024a1dfc3f11935052e0ec822f007208e451f850505fa)))) (q (q (ReplayFast.packedGroup 6 0xd164f08a7105ba081c734811e8627068418989dd067e0c6c4554313851e0684019824b18c61ac4359872b0e220dc462c833f040e2962182ca5314da27e45328a6113be0c1451241df8ad2073422c84570a6a13ec0ef8d76860b04bc18d8207023e308c76042e588b2115c296851709f50b564ea89ff05aa280216eca6113f6319c4f042d983420dc216ac1090b92365215eca01081227f210fc247049628420aace7703b6143c542404180820bfc0aa4217806a00cc4f741598a0a140450e415585aa01060ac89f70082055452981a1006608d404f8217054e02bc08a8ead0d5e087c140846284f710d459a421f8e721b9c4fb821705d2087c13d844b080a106c52b891d14be328452c850303b60c44507427b842e0a9c15e8a591a4e072413d8e4e857b1b9c17482bd1cee283a15ec55d08b2115c0e4851d09f614d451182870513081c43e421f8aba0a9c22c845710561f7c13d81df1a4e13ec4148a590a6a081c5114155806608d404f8155057901060ac8235013e010452e821f13ed01061808235013e01044f78a1b043f00cc10f4041854e02bc10b828905d2056402082ff04f608d422a830505b20b740ff820d041628945188a2b134e06841f9889508be28a216ec23511d1010611a809f14ba288c507804103fe31c2144c2d90512056411a809f05d200cc16e8301060a0bfc5358a1114da01042878dda85bb08d404f8a5d14a6010437e86e7057b0ba4184830d141e0af452f42d982b208d404f82e913ee280c0208301060a1bf44f78a050dce374215ec50f03b50a260ac8235013e0b94297828913ee280c4ff828d0082170c37d870b057a0834166c30113dd0a2611a809f05d200cc14481a105b20cf416e8041059a1c0452a86b318c6277417ec3291b950b7622c845b06250b661ae821705d212a425382d90f320d6c16e828d0516372c4f442e589520d740ac821705d2129c17282fd067a0d6c16e8799051a0a2c0fe806513d10c4e52e8e3f14e50bf611a809f059a297402087010d663ab40898dc713590b961ae815913ee0b5610b82a7015e0c0476342cd88b2116c19282e684331ca4622415982b20d0c254835d094e085c166835b05b208d404f82e905aa27c410c828d0516280c6cd89d485b308d404f82e9034222043cc82ad1d5a0b5e396837085ab0ba411a81590686027c143821984321bfc0ecc72b1889056611a809f05d205641a281d9006a0b544fc89fb061a281428781db0dc61b9437d870d0082280c76f89f103fe0a1c62e42d583b200d411a809f038a0ba409782d500821bf438086e70e3207540ed820d03fe135426b850f05b21a6418c805305ca0c3416b42e5944a378c53242d7950a378c51842d583b20b5c01a8235013e0ba416d8035046a027c10681ff1456188c16a8a3085af076401a8159068a08d404f82e905ae298418682d514e90b5e0ec8edf05ad0b6e0aa8d9885af00d411a809f05d229ac1868a9105ab143c0ed815582aa1baa134c45908ae34b20ecc235013e076413482d50ab6010437e8701013e085c0e282a7015e0ba422a8309062227e45368033025e0b5c5318d011832106c14042d78bae1c641d1850d0d321e24292879c85ab05641a2830914c23b7c535427789be0872134c1d902b20d1419e8235013e284c194839f04d20a341458a1b1a16275a134cdfb142e19ac19482691b9e286a134c55b0082170c29387030e6216aa0ecc159046a027c0ec8a09142227bc1868033143a0cd4134821f143509a6019834514260cf411a809f04d20a1c11a809f1ba6364450c84d904ee1e4c16a8a170ff6349a16ac207073e19dc50f85cd0a6d09de0198235013e1ab42784271840e285a0ecc159068a0cf418489f9066a0c245128033046a027c0ec821f84d201020ecc28714c2072410b82a7015e29ac0ec82811a4e2994103839f0cee23bc2e68a6e83b308d42314159846a027c0ac81d9043e0c2418889f9144a29b414388191896086210fca09142227bc143830d0432287437e87191031076611a809f05d2074401a821f025e07620acc159046a027c17481d9006604bc10f827114221bf4186871910322872138cd3f13ae366c0208a1a843f134c30a821e83b308d404f82e913f227bc1868035140a143c0ed86e30df607640208a0282b3056418489f882b308d404f803302b204bc0198235013e0ba416d84dd043e09a60aa870083d30c244d741d98df61c5410f82191a7e137414382d705b60c6409789d51a1627c20acc71b02ab1acc27840c5944a28c41898a0880df02bc24f83ad094a109422a89b7124e268a020c28d1b6900a60208a0b00de00a406283091d6903160208a0b0052010c03780c5146a129422c845508b6127c51f8159147a05544e18807148a34c418489f31c8e117c5208425081224344a8820705ea288451b832505c5056622a804114161b1c1f8802980de031451a8041141626a4184802902ea056451f81d90422055413b89c31482044c0f486f3147907a620486a882b30104505806f061226a40628a35094a115424f85170c463acc5228c37195e1bcc72a800b138609dc51e842513e62904204845f121a254410282f5144228dc1928de280530104505806f061226a40628a35094a115424f81590a2e188c7598a45186e32bc3798e550052270c1178277147a10944f981131482) (q (ReplayFast.packedGroup 6 0x192c46541dd839a116422b85630a3a13ea04ac15900a6010401484550a4a14bc04a821115060c04188830914b22a1453281c70bae092c0d081d904c6306444a845f14ed07665328a85094e127c3338a810b7e155432585070afa1fc461c40958a5e056402980410052129c24f8095137226d40f4835d049606841808311135a26ec0e385d703b2098c4db86670c961fc462441d988aa306444a845f1365025629784e302b2014c0208029039a0a9c22b845b0086017c0f2802704be098c0548095151629a44f38e2903b10256020802909c6010c0f2845708b6073402f802704421e34054826304be129c24f809513be0c04188832913ba199c4f589e10c9607ca04ac0410052138c02181e504be14bc0ac8053012a2a0c53285bf03b30a640d0889e812b010401484e30086079422b845b039a017c01382210f1a097c04d822f0a4a056402984ff06320ba41808311066602541ec81d914d6294c53685550532071c09785d71d821c743fe878e83b313fc2e481091d5a1abc3ca854282b3014c0208029039a0ba4253845708b6127c501815903a20764271852f13fe084416689a306220c244fb804300be28144fc81c70bae0794013824b04c602a4500866713aa192c14c8801189107661748041005205640e8805314060734253845908ae127c6e389a304220b344ff8311061227dc41e8517140a27e44ea84fb04960a642b18a010cce192c23182231bf624bc19f89fa82b3073422c845708aa085c4f78247041a082c4ff89a3107a14bc1f989d513fa0274084851103b61bac35980c3057a05562b18cd080a7014c0aa89ef02b207fc10589f10db2268a0acc0410052014c10b815513de091c0ac89d505d2075437486e50e561c3414489f103ba086419e8377188a27e20acc05302aa27bc1238217008200a41748e071b4e366c19e837713e227e40ff81d882ab014c020802902aa366c0ac81cd054e381c0578da706ee0a14693819905aa28920acc1550342014c0208029039a0a9c70380af1b4e0ddc1428d27042e08bc19e8d9b02b20b56441827183fe09c2134c621062d05661748159141207660ea81d90dd105666cd82e482ab014c0ac835d0496068416a82d702aa275c4ec820b0a6a371c4d0415580a6085c0208029054e02bc174809d0212318c35786e702aa0a140ee8a09163e28b20aac1cd1a4e0554134853505cb28241068a2a82ab0ba418b815514120c946e742d785aa092c0298217008200a417482d718c61abc35886e70e5636645048219067a0dc216bc2e913ae27640ea82190dd20cf4395837085ab01040148053042e073416a81ff11050b5612582a7015e275c63186af0d2a0b5450b811f840e047a16ac35d1a4e077e142846282b3014c10b8041005211540ac822f03be070c16a89d714220bfc507809d02120164132812f14320b5c1028207134a285c1f98a150746102449042d7813a0b5c3558b0685af01640e18c2f0d1e136c75342d5845e0ba40ff81d50dc61ba437287150f6e1c3414489df04ca0ddc17f830d13ce27744f5850b025e175c7608319063627841cf867713da19142f44289852231620efc159045e014c10b804100520a9c05781df04ca0ddc2b4830d0432282451889d9145a027408483b50dd61acc35380c3080a10245148289001a08b2144c455182e0f0451583d907e2083467e89a6843314d40fc846a83bf073451282850a6a09a418b832503ed05660298041005205640ee8a09048e118a0eec53503f234d20acc053042e010401481cd015e129422a849f02b207fc10282071422285c4d2830d1a4e0fcc50e8cbd03ba28620acc569039a05640ef8df31421077e05784a508b2115c22a849f061a37cc50e8a170a5a349c27d8cbd143214540eec425124e28520acc2e90a52077417f830d02b237d44eb415982b214a475386f10dca1c5c42f8a0f143a206419e8d7683bb28444ef824703aa31b47534053808200a42b481cd05ca0c04188830905ae3b7c0ef8a5314da27e45328a25038e04bc01982070a52014c4ef809d0522016475386f10fee1a42029c033039a15a41728a6508ae115422d80a91c0e369c0ee833d004e2064029805b0e3607a439e86a7022610b40a5c07d0296298a0efc2d7093e0c241888041005207342b482e5094e092c0ef821913fe281410382891c0e098c50086670c9606744454289839a15a417289ff0a52081c4ea82d502120a446148263107617345a78a0708822cd210cc24b06120c4418081cd0ad20b9422a81a104320a24182888d112a0a4422f8c1913c50c16253849f04c6199c182820715022794325829111410c1643e888b0522192c4f3428993d62a141488288843306840e6856905ca0ba4253849f1c0e369c131833d0cce08645468a850b92081c44442198342086452c8a5b040e367210cc24b10321c5410c41df84960b5c76f804100520c4418082e9146227c451181a103be381c6d38263067a28b440c864b06e5077e0d0824b03be0cf40198a311446276440c8c630d661c6a0efc1a10066092c17481df1aee11ac51889d904c6026c0848a2d0c96373216bc30906220c040208029039a15a417282e90952129c240848306ae369c0ef8331060a092c1898a2713e2288c4ec803303420cfc16b8c628627092c25384a906ae0d1418982d513ee098c19f831b1229) (ReplayFast.packedGroup 6 0x55615389050b9638a2089c03300a6286c0aa8a170b8627bc062821700de010401481d1022628440d088888227286c2e1852708aa09941bb8a1909fe15540ac89d703b231443c9877d0efe1c4c04a857f057e28542028113077e26920ecc0a9052608b450484ed122d05662e1819902b10746062806f11d10566084815882ab00cc4f78199006605540298a1b143216fc037888882ab00cc02989ef018a01bc020802902aa14bc504814b1422068450d829310f9052e13288e8818b00cc10b806f00a60104014822f048e32f410f89ef1436052c0e880c5142907460aa852f141211541f989a5022635bc02b86f10dea1c5c353807d07b22ccc17f800d061a283c2478d1b143903162898563143611542c8865b0cba287c50e85c50189052e0198053048e01bc50d8a170b862412062c45f122100ce18480c500de014c0208029006623a4131814b03a227fc0d0888283a3014c03780c506120104014803311d2098c0a581d1110606845018a0103b2149c27f809519aa31420ecc455140628044fe85271a021b1c20283d919b5074615385c91c51052e22a8a6914d629946a685550a4e13fc2a287930efe02542bf823914c500ce23f8481045e092c0a58c1913f229ac532851d03ba298c01985c303ca14e402185a5135e277c089834c82b30a646318c33057d052e125824f14d105265008a8d08be29e2062c309018a086403780530296052415e81a11112056453c8455110e117c1888a8c82b310242df8a7a8293014c03780c50292052e057849f094a08642128a6914d6298c2df8409121d0526057849f018a129410c842500de067444240c5818a010401488230612129c24f8de8818b01040148b4f080a208c0ee852f029201bc02984550cb619640628a25135e27e45358a6d022600ac6b780570de21bd439b86a7123a052a062c0410052098c037824b11d101be0208029018a05640e38159018a01bc0ff804100520744508826508c50746037827103fe014c50d84a7093e0d743128623143e287433185c50c8e26620acc0c500de08140ff8053054e02bc2528455093e05644f782711436269450c83f3084a28542848409012a1e7c39c891d143a0c341428d87142105660ac835d018a01bc10381c300a60c0418881d113fe2a0c52c8a85034214ac2eb81d883a302bc24f84a504321094253835d0cce07445008a5b151a29e40d087b90c8e189454741d18386074450189fd13ee281429585550746142404a85d7187107460d081d1152229f41498409113507460e1864b0a0e1fc4461840914f6295c29585bf0aaa175c623415980de081c0e18053061227e45348a6b14ca0c0418885550a5608645298a6d14c6175c283845f07461de439e8784818b092c12780c5197a0c2453440c5849608bc037820503fe01040148455018a085c4f78271134a087c17f830d141e28741f985130ac628540f987a50c861642062cd7f03d101be0378159018a092c1848a24818b05640378455018a1b1c10c8a2b07e208444d340c580de078c516815903a227c40198053145e28a42848409012a1e7c3d087390d66247406281a1022a031a0f1c159008200a40e3c26308c5056603789f10066014c517804100520ba42538455093e2824123820d041628ac4d383f3145214440ed86ed0d3e025451685630a2605642028ecb0b26189431182650cc505661748a0913e200cc28881db0dd61cf448e8623146102562df8555081215fa037c053008200a4174845502b200cc0378095038e20f42978155197a078c10581f71bae0fcc18c825f0e6607e437589e914f61acc04e81090812030a12fc2e914f20bfc186851114b6306c54641f988aa0fcc174850b0e6616fc2aa86eb0dda1acc34f857f08122c1c4f141f785d226e44d089b702120a6439985bf0dca1c3416041e38a5e055465e883d1436275c084829903c61c4450c85bf058105560e6845908ae05520f1c109013a00cc0e6845908ae1acc39e81e3142a07cc48e80c3143a32f428c856309f507ce20284091432158c1328c6483c71acc084809d039a116422b84550a2a13ec2b18cbd0186101459141c780de071c19a8dc4812b01bc0ac82e9043e025429781f30342071c0f18dc483e728441068a6483c70c640f983250652283c0f18a1283e70c6410683250652296453881e3867e078a0e3c1c7041a082c4da41c7934a084450b409580de05640298dc703ee02540d081f30652071a0f9c1f903e6286a0fcc20b137207ce14b8898812b025450841c79426082c4d84095841626ba037c0951b8e07cc0208029012a077418881c7135e26dc4dd825f049e306403789b2838f07cc1888041005202540ee815904220c240198a6914da2994180883d0432294c4ef8a63038e04bc04e80550746117c34787350f0907ce0208029012a056402981f3062206841ae81dd039a129c24f866703f20a244dc89b71376192c48b88a105322682144c45708b6010c47842238c962a120f9c1dd04220c440d0824b006607cc5428301107a086452f89eb14fa071c097809d00aa318c1d187c683e7127c253835d0cce06840f9883d0432068422a83010446296c52b864b1bd5088e089806d034200cc15380af08aa071c097822308be04b44274223849629e44f1864b013a015463187f10f8d086622a83ef0d8d07ce5418a810b7e))) (q (ReplayFast.packedGroup 6 0x12e42d289890aea02e43f381dd00fe26440d181390286265c25d814f0886392a2d2c99b127a2154224843f12fe264419f8541121105b60c7887310c6218443288750972181c1c9862b18b61f543e28653191a15bc2ee85e710de12ec6b28b8b02da356c43881af0aea2044435844d069d10de4cc899d12c2263c21b89868a73113422a84bb194a113c0568123023a14e2260c0b911fd019e0b384550982019a2c9c62b1af1164637e821c8b0712cc25b89828aff326c6aa81808937126c267456782721f722b2ccf318bd0d2e025834a859f18bc1674485890612120f1c02f03c507ce20481f28ac3046c39d4491896618f2074c04b1db9028e34280a281cf03a40734413896a104a03fc4b5092100e601c807e859f0e2416745558916326224ecc13093906ce0c781b28a8b0c2c1868c78884b16a4212404182ce03cc02044178f6a17aa1a7cb8b0976115420b8353095a0d3c16482808a871154037c44f00dd14ee3468d7086ab1a2c3058d8906a914e6612827e87ff1834304863f07fd14de2d48ee91b1d149e22a8e7f185502c605884628a2b15842c8450b8b3e10e2282c30b030114062638d1489f702dc57644f39dde060220cc41901ad019e033848689e31c944af44ed8a82348a232cced08c9137e3ab8c2089bb15041f24229845200340f241c1807e070406944db8832107c25644d984fa0c1414044d783ce09fa26ac27d1cb60a02269c1430871123e277848e895f18e4683449b894606ba249c6db0aa1123e27985b288f315042e94457897e342434386310bea0ff4650865e88971f0c32940f79a4203dc01344378c0e38821bac3f9096e1684264818719d218bc1ba442d8b4610960728c3087df10ac2d183ee87e730bc3c043ef8fea1f0a1ebc44f12f10f1e364886e867f0f2c19f43bb9ad609f2132c2650fa90ee664a8ce8876b058c2b2438b80163b4a1c3c2b10b420e4c33785d086eb1f543ec874b0eba397a1b9c38d0acd0d963058d8918f50d8e2d480e50ee50d66303832886af35e47378656869b1f0c6bc43458b3e1dda19fc2b10d410cce0758c26862b10741424313862a0c4a056c0ad06a50c566128314866318ac3038163072a32743ea87d70f8a18ec3268d590ca50ca667c84930d2d0c8e2cf862b096a15d41fc8e670e9a1f0c732431b871e189a18cc48d00ee17fa189cd69196e38e465340ab9cfe07e2033c06708fe12b421b80aa85bf0b8c16f8e970bb63b5a184c2e301690c160248eb285ff073c0e480b482ab3a2c431409b82aa026c42c42e5928225341b388a685bb00746ba42db89460d6a16cc17f17a50b5e02b85291aad0b565ac82d505ae08cc1268b5a85af2d8c1208b5685ab2d646a582531c550b362578c548587130c31985f10cc5093e00f8e0084972b74127824b046a2b8a125c24f174e092c575424f849a093c11b8ae8803b007400780d885830a445c24231875e103a10cc23104320b0412a8ad485832b7c11e8ae6857f0fe43f242bd98c2371a14ec16319dd0a5e6b8815a852b247c25184ce8513039463e427199260d9c69442698d0a1d42132ccbf068d097e75e8ae0848f15d40ee423b8c621a1c332418182ce060211ccb69043f332c2e7421984622d8c5d1823b15e1085e1c38217070a0e4446c42178716235a0fccb8b124631e20fbc05b086a04840f441f38a1200dc1d841e9815203f203cc0790dde36e20f1c505041e301a0d6c55b053a0872031c48700c606b20eec49909361b4420841d997160eec1dc845083ab2b0c56286451581074668c800b1ab906de6b8815682ab050c09e886e829700343b241139b5206fc063c1bb10b5031622488b28137050445c40958376214a042c1b911c901be22383d680a7351c2314041810a0602019c68b1ae1002603b85410d95001e2ba889280070ba40378033042e031408981d50dca1c341618041012a0ba40378033042e031408981d50dd61acc0298115000635342df8a0303a206640634003854e11545008e29033213c430f80c70006001c54684050012056453c4041813601bc0628041029600a204dc09500660104014809b03b209a204dc09b05d201bc0198217018a044c0ea86eb0d661ba439580410052055416e8a6112260cf4622415581360ba40378033042e031408981d50dd21cac0298041005206dc14a8297140629ac4f481a102a906de0298481094e1a040ee806f03c60c6425484831b9606dc46741e3866a23aa0eec1dd05d201bc0198217018a044c0ea86e50e1a014c0f18a2f14560a5c64341e3851e01bc47641dd8c4a02520ecc45908b60d4419182e6813701bc01980c5054e02bc0ec409580de00cc06282a7015e025404d81d9850a23a204dc09505d201bc0198217018a044c020802903b20ba40378033042e031408981d50dca1c34029809b03ba280a04dc2e900de00cc10b80c502260754372870d0dd21cac029809b067a0b6453581dd8b8a0b0a04dc0410052158c116809b0066085c174806f018a0b6c08941d983aa1bac35986e90e5629bc50381a118c627b40aac371067a244a04ac2e900de00cc10b80c502260754376877d0d3e014c020802911d209940aa809503b217142e58a8a83b301bc48241d188aa1014204815914f5025622a8a93151e142c2df8555012a15fc53f840502b31454591415582aa2a1c549850518a5) (q (ReplayFast.packedGroup 6 0x2dc05f8855089a2622055c94f0032239c43a80ab066e323c07b40ab82ce08bc70a893d191e266c4ce83810aee0aac05589971ce6179c0a187cd199e19fc4bf84490b2a0b145d940ab8972037411784bb029e14dc68c82c709f6215200cc0190372323c05540bd83762092055c0190156218c4a6894f015b02b419b893e815b18ac25c8cbb03761f5442087c5129611343298575128902ae0558337015a21cc43881bb104a113c226844710d221ac36e886c815b0cdc43a40ab82f602ac056817b017a02ae055899b121206ec42a844d089e111c4c48d7112fe26442768996815726744cd86210c4a24240dd8855089a113c4c4857512fe15045f18be7099a179c055899682f705ec05e80ad837616ac056884512be1134227844712b2255c0f7c6dd12b502b625c833119761f546b884cf0f8a12f40c585e7015a15d44c140bd8c42189429c81bb017a16aa0d3c44d130e0f5c4b0899917aa111c4c740bd897218ac05e884512be11344ac85750ca61f0c3ab87d10b52069c07385a4817b12e40c28163072a181c65d83310faa1f5c3ec87db0d9e1f1437c863b0eba1b7c0c5831f06420c740d485e70bc2179417a82f305a201640d180bd013a15c42ba81ef089a23fc662893283df1f84427884b106e31e42fb844903de05fc72a8849183e1e0c2a0802b042905ee4ce817b1212266c0dd8855089a113c22389891ae225fc4c889970a82179c041417b90ea2674310861b0c4a266c0dd8855089e11344c48575121212e44bf854102f6265c0a18751092e1f920bdc44d121212ec29b82d9194a31e418981f9034e013c692817b09ce2b2c5fe8bf716ee150c17082f3171d16ae4b08853133211342278447130e25f45ea898e8b5318ac338859f0b4b111c4ad40e78b3e320205ec85110361134223844f130a26344bd80bd01ce343229cc87310ca21c425c8331037615d4412844d10d514de2268989088e113c4c8897f07f233343ac874f0f8a39c420544f38376211200ccc8f00310dce4b6897b130a263449c862f06e512560df88508897112c2d0859f1269112e4c685a9127110de3de8968885706fc41943b9827e2cf21c6c7d10ce9006600c838d11aa2394473862b0aaa23840df8833077223744718323088e237a1dcc1bf089a20ca1c6c38d129a253c25c862b037e2104223844d128e25144a5859f0aea399c2254329891a181c194438d871a0ee44ca81bf10a6111c226898f130e266460a83d7889e25f21dcc3850c5615540df884f088e11344c5898313261b741eb438d870a0e341dc81bf10a6111c2268397131e261c4cc896f06ea24ea1dcc96102c2181c0df8853088e1134227898f130e26644be848d09290e361c2843702e2183c0df84f1071a0ee42278e3710960c8c42643b9870a0e341cb84f30a6e111c425884708560ee441f4537930225a421583b9126913ce0b8832319fe25d43a0831911fd0e361c6844f10a10e363158851130a25ec2238397131a25b449c838d0a6d13c6224844d10a205c4424843f109a33fc3a08319106d10de1c2862b037e0f2421b84a3089e212c19184431099128e251884912ea111c1918976894718ac25c84a3088e211442585750ca6135e3e187d1112220fa251c62b09720d644ad89810aea194c3e287d5112224d21acc48d0c56167c36e83cb06b2256221bc95f10a22614223844f131a25ec6af8938879318ac226884510a20e1e30384491092123421f884d0653167c1e58328870b26741c2899719ea179c64b81bf0f922154327844d131215d44cd4385837e35c442a8447089a26744cd8989089e25fc4c883cb127a168c3d883ad0c422e2a1a7c1bf10810066647801885bf0abc75742478b52039470f40198032118a0eec5e7031506d64b7894d0e4a25820c5c4b91919060e22188de80ff18ac25c88e30cea237c223843f1066237405c8575048e194c03f81a30f9a04e43aa8c911c1105b664a86748033006419b886302da219c439886110ea216c316838d02e2183c4388ce90faa1f14309842b10de21ac608844d087e0f24412828910d905b619b839710b5006600c80f781ee05b446b88d911ce1c9446a416d86fa0e7c0da891f0946060c255818b05be3a040b681d903ba16845ef838d072625520eec92b125a0b3c49441d9929613c44b6416d873e24f44a7896312e20e145e740f790ce218c432872510e9019e303857501720e1a00cc01911ae234c47288e70c0e12e41c9862b18b61f543ec87c50eba194c471857511ba1134224843f1066236c21288de803305b46458e150706037400c8447089a10dc25c80670c5616943ea87c5191a194c2ee856f0a7203da033c99b127a26444c4857512120abc71840199c2a0374645838302ce077400c80671332214c49d8961112216843ec87071d92241a033cc8b070612e431585a50faa1f143298c8d0ade177403380f7815a15d44a285e7130502b64a585e71325019e0b38e15191612ec0a78c79194a05341d3881100ce110c07b84eb03f1019e25d814f08aa02b40ec82c909ad006670a80dd19160e0c0b3818f097a112421f801b003213cc12f84550bee0ffc2438067079218a41a7893b18fa263a1a7c3830972169464a8c8d0bba12f41a7841d194916963158d030ce224ac2d0895e869f18ac3298c8d0ade17741a741dd933624f44a7899d10aa) (ReplayFast.packedGroup 6 0x5469e44f3814e32e2140c281148d13b608b8a9a87af10841eb44cd8ae213345c4406980d237e2035c4ed16ba2ad41078bb080d33704035806882d7010c02f850102d6024a068c00b01a1042e77884f302162c422d5c52d05b916a602e87be850f0a1c5c343ed822e20da0b4c61d1d3e0fb40b445a580c231ca2b8c4cd0ae22d72034c0691a91160e5f185bd17c915ee2e085c717d50a0e14d8ba683d301940f440b1850602c22bcc8710d0a21ca2b8c201156915b609783268acf113c22384928aa322f42a5c8bf0d0a22ea2a1c89911060ab44164539920a3afc156885089df13bc76642b390aa1a1442942a985520acc476453784c2165a160c73910150a1e1608b0f050e2c32160c28b058114561ee8cfc8a03010c702428180062722125c2810496118a0e0c3f5038105a60498169012d13ee5368a6308be27e2279c117153d0c76297831c89e309245f143c980be00fc09383c889db13b4552821116d913b6106820b157d1336776820b03fe2aba25bc2931b59108e087883881f3089448c80f9031e108a251c3d90785077e12881de893b0f642a8449b84b615a411443b187ea0ef404b861d02d100063c88793185e1cdc0f8800107610d3602d834c886f0fd4190442b87b2024a214c05f0779104e29a8569086a369c68583990b71101e0178d4f03c50f5e094827301ad079611781e4879f0cb424343c99d3e024c1f58eda877b00fc0938de687730a1c29485470efa1bda1cac5bb1b610e1628e826d1bd90d3e04e811f00b22e821a6c12101250c862968ce6863f080c5f4431d8c3a1a4a189c09d020a0302170c83311a60ac447142dd886a272a16cc22f05950b3e74782ce85a3059c24d40eb85a2372407080eb10990b4641988df01ca234a167c8cd1146168c46240e3905a038c45b42c7896a3a62144c8dd0aea2392132c17b08c5096643d8255837a20b2003c007112e23042bd88ca800f001c23185791185001e2bb8006849f15b42114193896e12e44c340ad8b06111c22585b515122d1409f8193132a260c4c5862b07f202b211ec62b0ea107e66ef88dc83b3111c226898f130e074e1fc859f01590746245813f08a6061c2648c930d2e1f541e583cf0d9e152c3a581a309220fec01b8b66836f111c4c1899313160dd449b41b592d210dc7334175827e114c0c384b91aa21f0c3e687710da6333c0d184070921052e27988d681e7324c1c48264818f23640dd884681470f2c3158c9307120a2405140ad89921d2c3ac87d51b7a10a2055c0c71049007600e8175015a06dc05580ad02da007459e813f1ae22522055c16d015a00740ba80aa815b1a3400cc0ad003205b400e81751ae2055c1dc8948815b00740ba816d003202ae09e81b71679006600e801902da02ac0ba80ad01e6055c4a4813f089a0762079c0ad015625340ba822f129615dc079844d128a16540ec8cab017e2bea079c13903f102b61a780ab82ea0744117813d02ea02ac056817b0b2a07646558afb017e06e446e40ad8156113405640ab836a08bc1c281d302ea07e40a5822f01e6338c11e899910a60adc05b80aa847b06fc27841f98c4231e20dac175036a07460ab813d03a207620eec1bb11cd07461c2844d03a10766117817b049d07460df8853034e213a0dac38503ba07440da81d9037e0f24079844f094507761c280ad0372113c22688e511c6111c46d835911bd07461c2813d02ea08bc0e881d3889a111c0bd8595089616d45f541d1831e08bc24e84bb08aa03cc2fb851503a6052c67181d083a72c8459c83bd0492095411e8b2b15ae303c59341a78c5615520b6c019045e323c1c040ad837210aa055c2c715d901fe64a8c08803b02ac00c801d191e08bc1c080ad0b2a05ec0b681a700fe08bc1c0833703a626544c38143017e2ce416e8afa83a7160c0c2862b0ca60cc43e686d312ba25640a18e92834f218c0ab809b167105b6117838101e605ec2ca8a6702da111c03f8337034e061425c862b0ca60cc43e1895b0a0225620b6c22f070216540bd849d03a62dba079c22f04b102b622680bd00fe06ec4298851097215dc1988337108901fe056894c803b02ac00c81f9191e01fc00e88d511ca2384315876703ba11cc24487c311b61f4433688e30b3e060a00ec22f070203cc19b844d1012111c2ca817b02da02fc00e8afa82db261c4a28983130a26044ac862b02da0772079c22f070203cc12cc0d701ee165457d817b82f615dc2bc898682f726642bd898481e710fc19b817a80ff14ec07988e50c56238c6bc87c30fa201fc19b88d681e708bc1c0849d0976059c19b814f04b21134079859501b20b141284259845e0e040bd843f0b2a035c0e8c2c704a105ee0b3822f0702096405b817b036a398c0ec83570b3e10dc4a3895b030e0b3a0bdce1503a205ea12cc853109a21443158cff069907e6117886303f221bc0ab809b191e21cc1c08767091221a443884490aee093e2ca8b3883f3323c439887103f220942268447042b21ac191886c83f318ac6bc87cb0e0a15dc05b82b703a609620bdc44b0b6a2bf2020c97b075e261200ec24f003a0b7402040f7816e02fc42540ab803202ac64780f7129e0614117899d070212e40bd89970286068c36a87cf1ce6266a0bdc99d097203dc0c2822f133615dc0dd8855089a113c4c4859508262bec2b381a281ef))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0c34588750c56031c1bb833508c621946bc87c30fa2224443040c783b21a2c43a84b90d060d744338187018e111c226886d042a21ac2f881b6818f1a2c43a80a30d060cd4433886504e221ac2248096800b1a340ec868306ba001420b8475114e216434588bf034e22e413281d904a900160ec868306ba00141fd868b117e031c30a88b4818f113412a4005800a1a2c1bb846303b21a0c1ae81bb034a11340638de102f6061431585930f9a1f2c36987af037221ac6b9813910ba3b9c15a886f1c361d44436844310d100160ec868306ba06f400283fb115e20b434588bf089a22d42ed87c30fa20c6c22388b6800b07640de868b03b237841ae868303b206941bf822f06fa0ba422681b910e621ac43385db0f86040439187d1000906960d28da883b30ce4341835d03b2190c344816d07f50766198844d06721a0c1ae837d08ea22f434588bf066e0762198c68d06720df4341835d082e0d8c345816d114e22fc45a8575096a0cc443d839703b10cc645f83310c4d0d8e1ae8339082e0df434183e3198e0e5c21f844902da226445688b7116620b445f83631121105e341841711790f8e19c80a300da1a0c1ae847510f61a2c45f862b117e10fc22482cf116e038c4598ce107961ddc3a0847307c6150444144758d06105e345801c87f71a3445e43e79c12317c1f38c10871306ec41b42d3897632c20ecc8ad116a172c0ec41d1896a35043f28c97092e1f24329417590ea21cc435886d064605d20c4c99d132a25f44c7850b130d05d643a887310d621a443786e110d9037e06f862f0b3e0fe40c440f39cc6111c0ba898912ce204c4ac8981130603cc2cf848b027e0b4c23285e303a10d5e0b888bd117e22ec224843f116622dc67f87410632220a1a4c683115a112421f88b3065222da0eec5410e8a0c620d4c1a915322a720d4c117021e045454b4179889614f2062c07702f1028e34581a9117e077442c80a3114e22ec341835d0d1a0df445e862b0aaa22e40628265889a111c45a8323116d03163418859114e1a3445e862b0aaa22e445d882d04aa21ec1cb88ad02c2031445b843f088622d445985db091a01cc3e686210d9a1702062c62b06460ca406288b483bb028c0d488bb0d060d74345868d117e0df445e862b066e22b430381d90faa1f142ed88b5089a112421f88b3116e0d1406e80e31c2a21ea0ecc60718b632ec1c18c8b10f506a6051868306ba062e345816c810b021443940ab8a022152051c68301461a2c34688bd133a2664055833910e611342238987131e167c1fc80ad12de18bc06f818988ea11dc67c40ad889a0ddc13280ac81bf11340c981870c5e0762063c1b910e502ae051868d10a60f3c34688bd0a0a15c2051c1a9089a1a2c0c4847b03521a0c24a8449087e0cd406f80a310aa2094422884910ae21344198ed50c0e32ec0b183cb109e1f5c22986508147028c1bb846303ba18ac1ab859f0376237a051c1dd037602ac06385ff11b6237c76a80a311c1037e25c82e906ba141443a882510ca21a4436862b0c0e12c42cf83cb0cea1ddc67c886706ae1f5406f80e509320fec0798389014632fc3e282d30692062c74c821d0ae6105a258c62b06ee118c2c987c30fa219d421f886c892b1a2c0c4847b03521a0c224843f066a06fc42a884510921784426418988f606a4226868b117e1a0c1ae882d092a21642828ed510f622e4258818906ee118c2bb86131d31062676a88b90d1622fc4578189089210fc19b88b3116e132c45644958d1622fc3158683117e112421f88b3116e0ca42f5447b917606a423d88e303761134428447b917606a42268505071f21440dac1bf10e106a60da84950d061a2c30e81a9067221aa1a3c1bb109506a630e81a9067221d20d4c35d0bb61f0c3e88cbb066a0ce44324005997618ac0c2838f06360d1c62d8671069211ec30281a917fe246c0028dd88bff17fc05546298bb61f0c3e88cbb0c4f0cdc456461d8c3a06e445a461d83720d7445f86158bb6184e3e187d1197617ae19a88ac892b06d445d81b905970ce443841b5892a06d4341868b059617ac19c885a8bd70d74282844710ea21ac436862b0bb6167c77242cb8d161a0c2f282cb06ee17ac42d88e711ba236413885ff866e052a2f5c35d0a0a21d443588670bb61f0c3e88ce910c106d624a868306ba1a2c2f585ed0c86111c0da83770b6a118c2ca8577015a264449e85a305562f1c4c485fb817e04a458240ad86ee16541858ee7015906d619a8447036a26244c0844f06b225d20dac35d0a8a05d67318447097215d432987c302ea06d44b84175888e12e40c381751322265c2f8c4530bf505d62648175036d17b645a88bf088e15d4163862b116e0b3c77245eb8d161a0c2f282cb06ee0cd42f542cb8c86118c2ca80d70aee03dc74a82cb15e117ae0df85e990aa212c423827110891796345868306ba22d445f85db0f861f4419a88ad1122226224ac8bb11c614144388495088e1a0c3458985133618ac19a895f0c0e0dcc1bb844b08c601fc3364373866a257c3038447089e0dca24ac4951175178631583288bb715d416345cb8aea1f543e282c68b833a1c63c45bd879e214a2dcc8bd0ae306ec4724501837e21d21e7c873037e22f20f8cc5703e10c2600780470611098e19583ce8453158c131851d0451046e08d8b6a802b) (q (ReplayFast.packedGroup 6 0x9bc1588bbc818f05c40b085bd0aea114c05680ab0326001c00284cf0886127c0ba860b018e0d9419a854d0d26211441f88370592062e15780f682eb02e40df885b10da3b4426383f910ce104400a874c82e30e3c055416d8376214205ec1b90179058605580ad02c105664ad843912ad052e4c7843912f902ae64780ab000e3b8405680051a0e166445e88b51176133c223844f0976052a070c0e105622c52055cc8f105a0014056800701560df46788ee1116a21ec68383650a8622f444c88bb01c215d404582c91629052e459810191720f3445b40f783da2e32055cc8f015602ee0028447089e001c063860b1c46128433d8469092502ae0028007018e02b41b28d7103160ce445e88bb0aea02aa04cc0c71a1217d404c865e8157216441688b902b202ac4598073075e025c56340ab905a0fd44418543059201c455c40859a821f9464b84970ca9005631681870ee1001e6478007015a001400a8989133a02144a780ab11ce02ec4bf81bb10aa111c267899b132212ec2ba83f9132e050c3f240bb8176239a055c94f01560b4426780dd0976265c0a180f712fe35043b187690eae1d4c6668991088e21544cd80b90aea08c207bc94f099e12ec4cb814305a2113c2218e1d10aa266c740825f1aba02e40bc8ad8815705c443a80ab088e113c4c8897f182a266a05dc1bb089e2152042c0150a8a265c19c8007002a21d44cd80ad13120214223844f132230544bf4085800e02ac00ac0ad000e064c002835d017605b407b81a504e2052c0428337099e111c25d844f002a040409c40858af202146b88138810b06f42f38084829706940c981a704ca35c40d380b90272052c0dd817482970cdc0a541a3837221aa0c4c1bb11a9025604a88e481ef001c05d837d06ba05b40568005034a09c40d18447089e0e5c22585b51ae204e407b81430af20624168857f0d0a179c0918121120a01044bd898d01062efc1088ac88347001c05d835d02da09c405681a50702064c00281a70172099416884cf09763a0409c82690afe050c14a86850bce01044bd82cd0ed21db43a986d5081a12640d142959332310c49d82b10b422efc1378b0084e32534342894a84d3110c70e844b04be0b246ae8ad915e6050c29c82b911e509960df8578834b06944c342559ae20f1a0f7c84903a306fc4344161909606fc4354101830a13240e8862b03de181c0b181610d0a04020b0c45312f605844c641ef92ae07bc4af41d188a613244be899912c2263c244860702c611f200ac01511c502ee19c80ba82eb239446d88e30c5609a20a5c175012a18ac0dd814b088621440d3860704a905d647288d711c618ac30386850aea34740c1416189121dd2080ce35042902ee19a8007015a00141ae80bb088e113c6b880f710e215e40ba40f781ee04044c58979132a1b744c9410181ee04fc0c4862b02021a142ba821503a21f0c4ab838d12ed040624584530992257c020897b131a181c0b0876f092103de4c28975130e2604342835881770cd400380ad000a03dc4398865104a21ac438857904e2219c1bb80d7017503de00380f70a8a1b2207bc00701ee04040df85bd109221440d3823c81ef0cd405680070326040407b81bf04ca181c4224265837e16f42218851034e18ac12acbf9109903de07b80b908c6214c42881a706ee17a210ac6850bb5040600380ad020107666758410837b122c0dc813f11ca238c3428464827326543428992820306fc42540f3933e000c4d54007991e001c1ae88bd0a96040445d4007991e001a03fc139195a026a003c551105a22fc03f80f303160d7445e800710b222ec314887a800f12d4056800506ba216414a82d102ce133c1c18433093e12ec24386030c1e316c1cf87d50f8a176c64682c7118e179c0038377115101fe0c588bd117601fc1d288b6834f0acc42840f38aa203ca05dc4630b2a05ec05d40f3917e00141ae88bd01e6229c0d38d71117103ce0c588bd105a02b4002835d066a22b445d85db0f861f4464988af06ee035c0798462836f080c55941a58d0a26120c5c0ad116906260c4899882e335c44cb40f3800e165405d40df92fe1a144be40c7861a0ff2056c4bd000a133a051c57910e9024634288be80ff0b3c45d401591ba239c46d88df11c21b844724005800a00543468998802b001445d835d0d060014345801d133618ac00a8871037e2144226844706e60cd44c2898d06ee257c49c8463072601fc6c740158d160d7434183390039001600283fb0d060d740c5868d03b2001404880150d161a0c4ce844d014625bc1bb846302f602b2051c447131e113406f898681231a344394015800a076434685bc800b190c00281d901461a0c1ae80c70fd61fbc42c887b0d1622fc08080f3114e0df40d388b9002a22d42b28323116e0cec30781711c6d005625d87c108aa063c2fb844907fe00542d28090820311342f640f3818e00142f2868b10f6076442c864306ae031c2f2868b117e18ac0ec834910b1031e341835d0316190c06380f306ee118c2bb81010d1602b61bb844d0b2a118c22385b502f202b44c4893d0bf62f6a056c68301590406079837708c6031c0ec8683066a06fc422868b0156135c2c940f3818e040419a868b09721a0c1ae844d0a8a03ca080c0c703b21a0c0df868b01560cd4423862d0bd20e1c42240c783b2) (ReplayFast.packedGroup 6 0x25a2120c99d074e22fa11bc029046e08cc1208a4c846f291c11b8a68876f0dbc1b4894c80330ba400c43a78032253a14ac295141a28641268a10852b0a54122825314990a565348249148d088e25384a5074e088c53241d583aa0edc14a8ad2876f191c3258ad084b30edc1dd825915450eee124824d15490ede55c8aa9048a2b0212cc2531569044e0898258876b02940328026874f2a04256439f909e21241d7884a837b06f442c41598a060f740ac40138d1a004a117c22f0f4509461178250847308e4231426f84de118a1cac22f19ed034611780d0871f08bc279438d845e37f207cc22f01f10e261178418870f08bc671438189b2118a1bfc4d508c50df6117856086f708bc393437999ba118a1bbc22f195d0dce1178d7a86d708bc2b54225845e089206ac22f01a90326064846286c708bc6f7435f845e37fa1aec22f1c0d0d661178d1886af08bc70b434f845e1e2a1a4c22f19110d061178596859708bc60c42c5845e16da161c58708c509e613c846284db09b4231427584ea118a130c26108c509ae135846284e709cc231426784ce118a067c0cf08c5096e12d846284bb097423142bf845e0b1213fc22f0b29036611780d8845708bc115422184fe118a109c58b08c5032e0658462836b08842314041827a01044cc88bb036a06ec1a441b5836a22ea020c643027a010445d8341059606560df88ba8083010405ac1bb1175010647188bb016a1a0c0818005037e323c26788711332127c25e82d102ce261405c8195008206041648d2f09da2bb2020c45d000a0efc6b68af70082084c1fa8905122e2be4572820705922bb20cac36d0672252a05ac6830329004e25d8005195a17cc6c582c3057e02d4330804f0c6a106c6928013076d0afe002851f0bfa2e2a09ec01b0d0621444cd813d032b35c44c9413d889e25ec223898d089a261445d8c8f133218ac2258194804b06e4438401b90a20d3c4388005133622ec1ab894b003a04f400d835f06da118c4b68999097e1a34227844d004a0de4223897b130a264c2b782bf13190d5e1ab8c8f13310d5e19a895f12720574482434f991e266445d833906810d260988cb2819b03342314047807e011c560817716710d1e346868b13320d1c45d4131917604c44718349198e25b21a4c68d13320ce41a3c683068300644a5413191761a2c34183390262252a198c1ed172106360c6802685530c3c188846e8027004c15440f5802603d2191c013095d0c6e0098608862f004c33e40c9802603220b7c01302dd0c5600985ac804f004c013431386262db42788bb086270c4c122825317850c4e5bb824d16c10c365b88b7b049a2d9200dc2e900350bfe1b588bc85ab29243b589f4852f2c2c581845f15b5073e5d68b2908be2ea205ac0051945008e011868b100635c405a40238fd6200c00280230022073c17f8297191e1a0c00c881e839f0c343f58803097617cc40f85490031056e06980b0816b00140e480230022073c0ad830d0169014e0e681c9082a014a13ec27d05aa118a186c4f909d6323c30042478c0e091a185c4e30db5054600981cd1a6d008609480b080370da400e4013901210bc0108c8f0026006c27a84e90fc61fbc410836d000a10fc40a881d0b1e347a010cc8f00260e9c3f187ef100a0544410801b074e13d4274843f102a20742c780b90aea2bfc2218e0a8027004c21f801a8027004c01080d285bf0e2446842d7959a08045cc42cf97762cb422f8bc484a3094464282d4858f0abc23c424f9dd6167c3d485ce848f0e4c12341418bce0504637422d849e08b2159c5a11a72332c5b440bb8726168405d42a583da345c38482a4855316142c486091d3904c61af801c804b115426185f31b1632b416180250cc23594744804f0b121634692813104250a7609f80c4852b19245674285861e329a137c41b062909a600b82e282bb0d041c9815d1a0500661b6801884cb0ae415888ec81af08bc06b425580ea137205dc0bb1121090e1ea84870cf210f211cc3bb0509084e30683d283df0d7c4b741bd90ce0d9c43941a5932a0d9c4b54015897200520c5c109069d061e2448cd2830b08bc154417580560c4a0b8c4ff072905b60028cc082c7001418b4161800a3a920acc20905ad052e342823881ef090c2c040c78d0a0c8a05dccc305bd02b62a08077042502ae5978bbd08be2f2204cc1870c5a12e41f740838a82020a042c85b11c6238446f8c1511b500166478004800f06fc43140058156001c04c8ee1015a00141ae819306fa0e6405d8cf10f0e341c1c18599099e111c22784bb018e061407b814b010a264c4ae8937053a262a042c18502c215d40b685e7028605640b18085126233bc4bb416d928e0f344a14161929625ec269898c829725344ca8143029503de4ac898112ea0ed449940c791ba238c47288e111be0f3446d40bd888e21b205dc005000e02ac04c837d073202b476880bb1dc2341c1b2816d068e373c16481bb10a6211441f88370aea062a05dcee11a0e0d94471828911a60b8446b88d11b9e0b2407b409981760dec0038631097e02b4002809881770ce405d80ab017a02ac002825502c205c40558007015a001422e85bd0aea031c0f783af02ea20943058365187604fc1858b3e82eb02ac0f783af0aea11740568007000a02e40df860b06ca30ec57f886101ae))) (q (ReplayFast.packedGroup 6 0xf344364015991e1134711844f09420c242cc801480131a2c2268009191e0d92004c0050012020625f823a8013000c2238e2309420c24345848f1ae20c2c300849f102e113c094860b000a0c4405889cb0a66121c0af8003091e0c2c3008339066a188c2cc8edf089a002400ac8b3116a22f408088ba8013000c2ee844d010200244c28993120a0a744bd4009800617742268081002a260c47f8975130204fc00440158006177400281b9010a3b44041813f002a25dc06289008107240c49b897912ba06942a08330802b0fe42638453101a30543b1897d002a2592040c87110de21744358869010621b2001c68b07fa000c71184a1061211a42b340218ad2157413e40038592000c1fe868b000a00846168339066e3b841848469187a328419084e509ce077c13e85b3068210fc11c82ff114e062442040218592000c1fe868b000a3b84664830908d2008461e8ca106420e6427281df04fa16cc19d80a706a210fc6028162804300141848c3d19420c84272822680070b241fe854f0a9a004434583170646008476f838302c211241b2800504fa092c040804900060cd419c830102d2388c22182db1ac602cc05f8853107e20b41b38286817f042c0de8da500e207541e740b3908e23e4496896712aa25a41d382a512d9008622189ca8023008c059868b00421124002844f002102ce2fa81608043008c0e681c90d16001422b802100a609f421083648043008c22b81cd03921a2c00280b3089a0d9401040b38046115c3458005187e00460e681c90022007c1b2815a811b294c50882f113f1021e1b0836d115d020672d830507f900ee02d8026806f323c0d3402990a63b0c4cc400388aa000c2248d0080070234187808d062200140e484a908b6120c00180bf005202cc01b8a6d14a208cc01d8087010100ee0598037000602fc0148a51011a0014536823304f22a3453e83a3140a00ec02480c913760c040148a6d0952129c22d835b14be0d0c09780f313d6072c518820511f103ce0e280a10c2e015464140c9816600dc00180bf00522944046800514da072425484a719ae27ac180835b14be043c1a188468167000c224847f0ffe09ac1fb812501ad00de00180bf000a00dc16a80f3000a291c2538455093e09e43338a4d0c96265201bc003017e00a402480050392129c24f803714c608cc13c866714f2141c325844f0192302c3cd86fb0c2e02cc4f140c99d86214a059c45b19ae072c4d980c9145100de00180050952120c05984fb006e049c040403788aa00dc42740f3875608da01bc455006d02ce2868003017e00a402480050392129c24f823304f202cc333814908be192c2ac844f01e6335c4ea86170e061a7c2be85c907ea27fa079c45b1346214c08689d5039627c4064c205120d02fe2248aac8167000c0e4845508b602cc0438037109d021e04380c8816712a422a8483006e213c040c11d1c4e08fa01bc9030572264a001c08d000a11241ec81c908b2116c23f8481090600dc1fb80b3010203cc0a880f7000626fc4e689c5017e202c6938b4f0e6a27440148c2f0df60a342ad8d6f080608d410d89c1138e0a7c19e82e7065e1d7a001c15108aa000c4fa81a1117103de4e9800314a1020601b8080817f115424f84a70cce273c07b89948167023401b80b301020b52059c2a7017d00de0468037070a02cc0d782d5017f02fc00189d28167023401b838502a2112400284a9094e115413a80bf1306051405981c71b3e06920a8c00505010516002849f094e1a3433140bf85aa000c05f4037811a001422484a708aa127c333803704ea051407b8995130e02fc253849f000a199c22a899500060b5405c812b10a503de22a80f70c9613ec4c14145939e29a40d08a00806f115401b88b881ef03dc2048a7d0c96298a07bc9c90c96274a01bc4a7093e02340028667089213ec0a483d9028a00dc32588bc806f001427d8a7d13a600dc0f985090812000c07b82d504b600a20a2c151035e13ec0a4814504ae274a0d7c45511710546253849f0cce115413a81450166260a0a2c4fb0292095c05fc9bf08be2732059c455017e26541b789c8811b088c1ab80050446010c72380b3028a12a411180430392116c241824b03c20234044802702a206d419b81af042e0e7422180eb13c109d650289d3034229b20f0c2230952010c24181e1035e0484720423f835e0782111c47f07ee127c31284ce83cf22ec1578898828b115422d8e85028a020625484831c4e078404081ae83c3113c08940b388fe33ec05987ff04d60d5c1fb40b3809211fc75c8eb5024e112402480d301ae09d473680290392335c6a183d91cb6079c05984fd03c2088c11f8a0514fa2a344f5803b0b92185c37e87390766252c0a188ba847f350c72d81e10092396c6a1845509023bcc19b83471d2e172452d8a0102920bd44a44223894e127c333845513ea291c5268cd905aa08fa0f0c4a7093e199c254845514ca27fc5428a7704460bec0f0423f94a20bec4a94235846a272411989c4846b08fc11a8a4682df356c07a816e85cb229c172801c86d3350463f823086131a2c68342ff80920c22113c22704f90566018815884430da417f418b8522062a0e5c1cb0769086610c822081f302a407c43b1824e0ec21dcc20707710c261748308877714c427742db89420b6a1d3c92d01ca) (q (ReplayFast.packedGroup 6 0x71400d8b19017e2bec04e868f0d321cd438083b312360f641908bea823f001400d8b19053602fc57d830117a21ff409781c50056015404e868f0d5606640ba4077800a03c45f185171caa2ce40e280bf15f600ac00d8b1900aa02741658377045e2f84174830117da0e8c5e8812f0d1e1b0439a814700ee202a08ec00514d201a2078c00504122e4c0028a6903e9036606186af0d560c9c37d8276817f04a4018c00500362c645d9803117d60a6405f80df127102fe002801b16322ecc0188beb053202fc49c40d3800a18943118bef0cc203360018100817f00142e2862517dd00c60028a69017e2e4c034800517c6001406680bf1726034c1258127000a2ecc06680bf1726034c5d38ac101b2092c024830b006203845f04031800a2ecc06680bf1726034c5d38ac10036036429a85b30aa60c2c1088b1900aa092c050828b020600c41ee807d0d461bec1c6821c81b30014108801b16320154050828b0206109c222844101e2309435c8be10d4a00c428a40d38a6a190429b8dc71cb9033600280bf172609f42238640817f00145d9801b163202fc06980d916de077c06684d1005e00f45608d8517c1036600280d3017e006c58c8bb301b22b04096820501d209845f08ba700621b5c3518cfd07b20c8206cc437017d034e00280bf01a62b041b1827d0682077a069c005017e006c036812d06be0d0413e40bf800a006c58c8bb305222f8c08f810301a6081c125827d185e1c2c15d8005024e2b045d98be3040e040c05f814881a700145f180d31582049c0028bb300362c6457d818b084e000c2da40d3800a01b45d9801b025a0014053801b1632047c617870b040e0a4408182bb017e2f8402bc41d01b1006e002810302462ecc090811d1582092c069801b05ba16ac13d835d086a19042928be317ba2e4c1088057051e07c200dc00502422b0408e8afb0056048c0ef8bb3020629a45f5801b01be145c0348b93028a01e61028057052601e200dc01b01a70014091811d0496077c0908ac11766040c5f78d7101a62f840a68beb0b8a000c09e414d800a2fbc2d5841317c62e4c2e6815880371a0c0818003003505261658be0828b05dc72a8b3882870014108820b17c60d7c5b7413f82562b0206cc04b01b104e60028205042204965c9883d17c504060488040800314a40008546807700fc052803a81ef049416c409180c6024403188bc81eb2d245a585bb168503ce0f38882810f021c0f788bc81cf2cbc59582531639035620e804b01a90386227844d0785037e5d98be30b862faa032c0651ca1034e68084490d8d0326726830d04a609245db40c58c361a4a05fc05707ba00c40ac807d05560fcc35140b988be213a059c8ad03da2262058c4c1106d028e031801c812b114c0cb81d2811b18ac2ba824e81170edc11088a6810b02a4052821880c7018c013844f191e018c01380df088e0e6c647808500c6009c226808b075e1224259808d133a26442ba83cd07f20f2c3a1408d875e1a144c787d30796167c3ad87a719be171c0c34063991e018c0df80a280c70e6c64780850672018a042c139132d018e6478063010a323c04680df0892022c0a186850bce15d46d58c8f0d06112404580b909660b4422180dd13220fe4390841108e2137c3a64085991e1a0c031808d01be112404580b902060e6c4ce809505a2110c06e898f120e039c04287610d7e0464036825f030102566478570811b050c6478683011a2d4c045408d891202e46a083af06d21da42ba874704aa241a03fc07f02a9022e4c48685130d021615c8026810707240e6827c8103108413f4037843e19ca013cc8f000600dc41688530032210419c8825105a000c42980370032210419a884510aa00dc41f815d106d009625d84551296229c01389470102113c4208d710d0611244a281bb11aa323c4a680c7004a253a040c4bb099e008c0098027128e250c4a588a7129a020422689450dba000c4a740819286009c4a388a710820cdc49f8189129a1a0c4a58003129e0b9431586071c2a03741a2406384e2253a013c8a7088e21040c48023097611540b384cf088610fc0a78d210d0630d40b7814d01ea009c70a8ec50956090c64782e4804b229c202894b0366250404c8928804301241ca40158c6e0daa008cb7916aa08245554009814e0362001c0090592000a007c08d001e27dc17b8a0e801f0bb417589ee8007002400180110d16001400a8e23093e128425e8309004a17bc2fc83150622182c0ef827d0042089c053838b139633c41cc80d30a66003c19c8172804b388c25083090d16332425d84bd093e005401280090006182c00283bb0102340440383731cb638e41bf800d08d6272c6788063088606a4041809510a22104425839f0aea0db45f04063887602a40314083917622f444c887b105a22d42ba808b01c1020600a80251c46128418484bb0d160eec25e8009000600140ef827d0042029c6a9838b044e33c41cc81fd0c462a8416f888280672ae455a8649157900960028080802b388c250835506110026019868b089a323c1b280090006001400a8ed1088e388c2508309091e0c2c30083110042089a00ac447102e1a2c64780030c16005419b839d1d42123c18583390c0100567708015089a009446e844f01090096226802503460c242cc8c8f0372113c437887310d2) (ReplayFast.packedGroup 6 0x1472b4109800a2d7a082c0050e3d03c60028ec681df00145a840ed800a2992074c0051721037e0028b9481b700145d740d9800a199a069c0051769030e0028be4817f00145f840b9800a09f2058c005165502a60028a46814b001455f40a1800a2ec204ec00517cd02160028bb6810700145b8407d800a2e2203dc00516b901e60028a9a80ef00145764065800a2ad202cc005162d011e0028b10807b00145f4403b800a2e5a01ac00517e500c60028bb8805f15dc0004007800e229a016c0050c461894330402b800a0c7c5b94021800a36045d881ff16d9006e00284cc8003000400d8026800300140188bb3005600140188bb300022fac0168435004100b6002802d005e046c58c402f800a00c40878bb2805b00140188bb300022fac57d824b021207dc58c402b822e2b02010c10f163100060028001158200b45d9802b00360fb2000c005007a2e4c01d805b005a2ecc01a8ba7051a156c125802f008600ac2cc801b069a0ef41ec83f117c6037c5f0850300020ee42028020807b00140168035049629a41e4403b800a00b401a824b14d2030c0028b1917662e9c146855b0056006c295803b167500d6002802d176600bc01a826115f600f402c8b18807b00140218eab17da006c1a68e4107e205fc5f08b3908de045405c403b830a20d201ac005005a2ecc01a8115021e2bec1be8b18806b00ac00d8836805b00140168ac1000a00ac017801b05b209ac57d8111106d00b6002802b005e006c021803d15f600b458c8107106d00b61a68883089202c2015c005003600b401582d9006a2c64017825b174e0a8401e8afb020e20fa015c005005a00bc04e802b04b62e9a015c005005e00b401a8b19007602745608afb0056041402a801b01420a8448d8bff0dfa1c0421386a50d661aec0ba8ea901da101422883d9037201ea01dc01b007500b60028035163200bc00d8bb300ca01dc5608055021a08440a187e117c609841c085171caa2e9c1808b39038a028448d8bd1005a011a03bc005003600bc03280491d3e2ecc534807717c6081c15e8b9280ef001400d802f00ca0124534816880cb001401a8b1917662bec02cc1090532006c41f4035800a00d4560803102722eca023c56d0df900ee16c826a806b001401781c90036016c0218093006a029401d803d1766011c1fa8be2808f001400d80431c82059402d809314d2081c5c982fd1ac2356c13183d11b4100f607b826a806b001457d801b005e010c02d809314d20fd41f58be3006a2ecc1038b9304c6372a01ac005005e006c53482d904b62e9c04f8035122e05ac6e54035800a00bc00d82d904b62e9c02d804301260fc45f083d9172606b44038c770dfa2fb41608b38805f00145b7802f007a011c560805b006a001453483bd17c6080c0614047800a083c1008124807b001401881df04fa2ecc041802f003629a401e8b93008e00ec5608117004d011e0f4843100ca356c06d8077026e107c697403d800a00f401881df005e01645608047101d0166002803103be2ecc5b78d6f18da01f2023c005006200f401780831766077c0238bdd010a09f400d8a69023610c403b841f1aa5011e0028383008e2b0401d8d5b101d011e08b81b0807b00c40028b6f003600bc0ef805917c200f4042827d176629a411282c501a239440c7839709b60d3c1ca838f1726011c560811700f101de05481ab06a608b202cc41d00960e52017c005163200bc02c8ac116de01dc05f8005005e2ecc00d8e94817f00145d9810d04160a6403e86e50e1a0aea03ec00503c6075c03e8be280b3001403b803f005e09f40538bb316322dbc00d80bf172601640ff84b70de21b9406981d706962f82069c005005e006c12840bf800a01dc0178bb316322dbc2cc801b08522f8c06f820d084500be002807716322dbc534802f1582027412e8ba712361bf434a80bf01870f245c940bf800a29a4151820307622f8a04ec01b05b100be002807716322dbc00d82d9000a09745d3891b0dfa1b9c0f18be3005e075c03ec0e917c100be002825d174e246c37e86e703c62f8c017809d03b6143c03e409d800a08045c98a69063a0c945e882f300fb188c5f64077800a00d60ef80318592006e002811d1582006c58c805501b2034c5f180bf15f601dc5b78035013a040c01881e3080e1b8c375819f0d6e1acc3538905018601f455388ed07b60f740dc80ef0b461e9a018c2bf0061036600280d317c601dc5b78031041e04fa03bc077088e03c203bc00501b200145f580770062006c58c8611174e0a8447640f1800a03c459c830b1ca90476095803081e3001403b80bf15f6066444140d99726001403b803100362c6415f88ed04b60a0a03bc005006201dc09f40c18a2e395203bc00500362c6405f8afb013a00c402a802b01e22f8c28b8077174e096c308849b05960ddc0f28b9317d62f84006804d038614ac1d18b39045e0c045f68bd10a1a04bc2eb8c1f0d32154c38d8d1b045501de00280f117c6145c05f8afb0056006c58c8055013a040c08e8b930536395459c807708ba188c5f6845f17c21bcc6808301080a2f4409782cb038a036203bc00501e22f8c03b8623000a04745c985171caa2ce408f86f317c2006c58c829b125202fc57d802b00aa02740818bed0a1a048409d80c10d5e1ce448e83b308de2272090c0050746)))) (q (q (ReplayFast.packedGroup 6 0x4345fa4061889a009a02fc057006e012402f8099004a000c03081b910ea22443ec875d02260ccc05e406180061fcc42d88e7002600740ae8094804b000c29d82d3014600741b6802480bf112401b805f00ae113c01381bb11ba007401387e70305017e01b8049196a0e8402e8443089e05e42da80ff01d62c6a02ec3930722239a01bc03700af000c0314037806e0156647801c806f006c01381bf00aa026422480030036009c024803710ea019c4354037989e037405d8643006d015600d80270c86000c0248055189e04f401b4055800621d43038029056500de19c82408037113c2268447009202640018c8f005200740bc8063003626444c08607072615d401b401b80c6006c3d487570fa2343444889888037018c00d4049991e0074024844712b6015c02a844d12b1015e227804880ab026400186dd12c50126013801d0006040400c893f067206fc432404782f20102016c1490053150404a401d819a000c4ce88bd133200a44c3802d131e24ec1ba896f003a009c0dd8247008d0076227801c808f25841cb88e4805b110c00e40298892007600e898f088e24ec0138999019a000c4ce80290fa22244674896112de0e5c2dc40299332000c4ce85a101320334016401d813226640668003133a22f449d8047004e00a407284251d761d7435e87d91122258419a801d009201cc19b8872809303940ce8118808f2664001893b133a167c066844d130e1f4c01ec757005b1ea400dc2c70129005622180988013022c00d400581720454002837b025d001608a80050172029c02b4005801200545c580c900da006c01e80b9022a029c01383871d2a001419c845f10de01c404a40098012052400a8b8b00da006c05c8115014e11341a4817b012a0ad400280ab033622e200ac06d003600f400a84490091005604c83dd0c4604b2004c06d003602e408a80a7002a05b40238099001200f41ee802d025900260048d1100c1011e0238049822a113c06b40478172045405380150bea018201ec109049a04241228b748073039c01e401b857e006a00fc3f70131006e00d805d191e020200dc01f004e042c02e801b0092007c1ac401b803e009c09781170172017400d834101a6007c06a80db00f6029c09781370002035c1c48387083e03e4058804700aa019402f812d00d600e40b84065803e0174068801b025e04dc013852f012a01d42428de301320cb41f4400980963094004401f80ba000400f844d099e12fc0bd4061898a036202ec06100ba11340008c8f02f50186647805d089a09fa02ec02700c2045c02e802680c3019403c82b7016e22ea02fc06500be028202ec11100ed016618882848043045428c814c8013002405c401f8c4a02540378027014a0084000807d0112016401f8095003e0264049854100ba018200fc089004e06ec01080010892007c3468288811311b404b84490715018603080ed0f75007e0b3803f089202246a98d6d003e054202cc021000202540378027014a01f402c887b02ce1fac01f80a9089202246b681508153025401382b90132150416480a080b30084000809500de009c052807d191e22f42ba88b5089210fc04c8e1901c6150402c40a5832a02d4438407d804e0ae4164810b014216ec03e8d9b01a501be0108001029218940938095025201bc03e80a501d2028203ec5c900ca082403e406f804200040548095024e186c03580e100dd02a607685c9015101be04a80c3065601ba061c1fb07ee1a4c04c85350a82030c2df80a081c3012429180e081d3081407440218c4a0f5c010815480bf0f7406d4021804203dc1394021875604c4093846d012e017c04a83f5004203bc07441598c3616a2098c3ab012a049c013813102b210840e04131857202d605a813082b3008405483c900f9006e00d809482ab0eac035809482a331a40c6414f8376009a0a6c1151c8a03c20a4c0030081051e0a384b5032622d20a3c62b1c2233920a2c4490131050e1fc83cb0a8231d209fc51d0b1d04f606e80bb8176025204cc099191e25f204cc0030c86040400186431166026443480190672250a04cc13f109224c44598c8f12fa050c4ba813d11b6111c4bb814512f2115425d8d7112f61a0c063809912fe06cc4b24145828625d409f8849088e25dc1fc88b3191e25f425c8453000625fc315897b020215d40e98eeb0e9a1f0c20881971d31050e09f844d109104fe4598003027e018c4bd413f800622cc647897d0032250c19c81d0827b06e44594095910604fc41b81bf120a050c2218449120223fc441813d0cd6018c04a8c8f120d050e441813d10ba050c47f88fd0cd6018c64789070c56006447982d30ea2240a0a1c883027a19ac03181430d1a241c00c833911e5050e21f85a7027f323c2268907027e23fa04ac5750c5612e41fc8eeb018e1d343e189030822025410a413f827a220c227844711fa240436e8904827b000c484413b95760192021c03f00860452077c02100fa08340774139864a09a40fe403d800200f42dd80be81cf04e409d4005800a039a09dc0050b0504e6002857a81930014064400f800a003a09bc005052900ce0028032825f001412c412d800a0c4a029c00500a50496002826e80d70014035410b800a042a091c0051c4904860028b82823f001466c411d800a0de208dc0051649045600281de821b) (q (ReplayFast.packedGroup 6 0xc4419a86210c46287c0128095150e287c1018dc51465009654389bd041e0252004c077003a00cc06686230c4200242ab8061004a00e405e82f705da007c015806b060e2f62012c3bb000616c2004c0250066002401b8e0880572de45bf806d16f900960128621019a00cc403861900ee046c09a80b6804b18840668033100e188c2ab8061003a01dc04a811b0bb20094015801f00d62df417b8b48806703343118621010e034422d84551a6600ca068c6211ca60334311809503ea35c46c18010819f01ac00f40618a320182048c09500e600f2006c149001a0242025c04b029100be0178148819709940a44021801a0082064c00d028d031e006814c807300e40a440c3801a04fa05ec0f5029102ee00685268093003402440b9858e0522056c0ad029102de00683e6816b08540a440b386520522058c319029102ae0a581488153003476540a7801a390a050c00d1c75021e006846680f7166c0a440798a7e052203ac5c3029101c62ce814880db16ec0a4406b8aea0522030c00d0b1d014e2e7814880a317440a44045855e0522021c5d5029100ce23f89bd14fe01e4543401f801a01ea007c1fb1baa007a006cc8f001a011400e8061012a0144210804f019e003c75580530085003e04a8051006601ac0078043801a107c2678061012a01440198421028a0564021406b80c2009c030814500d600cc04a4059867a021a009c191002500ce006842100c205140a480750a820ae455b8c8f003a02a430f803280a7047c526404f855a015a006c045001a084c027811500a3009c030404f80c2009c022800d191e007404a85210a2e084c03081450292150415c80a08087009c02180708053000c045400d80c2051400684bd099e18940a480950a82009c55b400d801a2d4a007c45908b605fc19c807d066e0b8c007400d809e10fc030800d00a2009c0a4806104ca05140148a4a80a3052413280a7004e0164527400d80c2051421f804f008a0b0c0a48265012a1894013854100a62bbc18d81070b522c4c038800d00d9013e0a4843f028a12f4022803700c2100404a854105722d4c3128027009e2bbc0838b12808b323c0308145087e052402880030292323c00e80470cae1ea43ab80448077341c0238bca805700ac01d40a78a5a344a01bc003012a323c01b8149007a0ae400a8145003a024603d8097181a022a03ec33900ed016e28d807c8097015c2d0808a806f323c0a483ad00960a9c028803700c210fc04a854100ea02ac66f87ad0ba601660018046809f016c036404580ae10b404b403780a2012c153801d075a00dc022804f0122019c04a854100b215d425a85d50f561d3c20583f9012d0246028804b054e00741d680950a8201d40558cdf0f5a17542ba807a80a3000c0484037806e12ec00e807b0aea01440338097099e025402b86830b46050a028c0270097007402081250162146c08a80b90096029c01b8daf00ce000c02840b18946012c0a640598a8226044998e7d0b4623740ee818110d50146045807b018e025a020c6f30082340425d805880830144291804081570f8423883e481432f0c050864b178901060a280411d56395465440a982762ae2003c0071be1029600380b28147001c0794099800e0dc204bc007116d024e00388ac811f001c45c408d800e2162045c007117d020600387ec80ff001c3f44057800e2262017c01d00ae00ba02ec007114e38cc00740078006001c02e807706da0152003c081000e018401e80670292000c647807f003a24cc36e893c81030ce4040408983b21932040c007037e218203fc007126901f620d84a280f722d4003893280ef229c0038928804b139c27181388037006c2434013802600940df88ae804b00940018970804b0524433807712d60094457407780ee25a421f896700f6323c00e86850c561d44457407790ce01f4303807680fb167c009807b191e0074342862b16d21ddc3ec810f0f5e00a42e9407b991e0074009801512d20ea40a2896680f30f7400f4013812a00f4030896700e6019c0a489690006323c009897080ef0cdc4aa40738a820522037c5a900dd01c6081842a80df040c047406d820603f2035c10301f5009e08182c88047008c0134067888e009a032c12b004d018e093802680bf032c0134009991e002202bcc8f01150126647827e80830f641e2403787b20f02011c4450131006e1f5809880330fd404c40138122023400e401180220b5c10781b6800f323c00d83350092001c0a48003003a028c1b681b910c5001e00e800711aa0db402f400780ae012401b8447004e000c02082b100c6001c01180130d1a01fc0ab82c91661001e0248037000601040318447004e007400c800680bf000c02e4037806e006c00183971d220176051804080930cdc00d403d80ca026201bc049006e052422780990006018c2d1803d1a19015e19a801a8093000c0138041000600dc2d18063074a015201bc03700c2000c0208037089202640318029067d00de02a89850036190c001806300320cd44a2401b8292017c02b80370092000c1d0805d0036053a032c44f004d0176001805d11ce22443ec875d0f5e019404c806708922372033c44f0006239c01382470305019600188e711c20194647844d003a08f446e406587b2000c47385a1004e0b8421685d111be10fc14481f90d1a) (ReplayFast.packedGroup 5 0x5c008800300ce011a00bc0170022002c024856f019a0074004801f00fe020404a804f00861ea43d587d10f8a2e2c001808f0116178c2ef85e700f601c405a80770ef60cd439480931926026200bc011012a01cc03a80230039004e00480208023012401b800b0ade007400480110032004c03b401180220a9c005856f019a0074004809500a21eb437c80210bce01dc03e8335011a00f405280ac8023002400e80cd001600440248267018e146c00980770ade005c00cc019012a013c0398023800600aa00cc3350126000c04586070155005e009856f0122014c3d9874900fa023401e8067012a02c404b40138bce0082008c01d003e12d407880af009215bc06680090022004c00b874f023a0fe400a8096802f1eac06580508027004c3a787ab005a014a009c01f0462103c04783ad1715004600f80f1015e01242b780cd0012017c008805b00ae004c3a782310041004e3d580b90129004600e801f096a0334011801f009215bc04b83f9023a1d3c3d580a300a1001e05380cd0152144c2ae855f000e31ac0088625014600ec24e8022802302a40038c6b0aba13dc28980a70022189419140118196033402586251795001e054855d0ac613dc289800b014e0124066849d0c4a0c8c008826d004e00dc011804717562c2405f8b7f17f6027c28882f9000d004605380a90ac6157427b85130c4a0c8c24e80950aa6002c02480cd003a002406380c1008211bc0088013008a023c03f80810116178c2ef83df039e0a5c0388789013e1642009caf500622e945988bc1013e202c60e8eac8023013c2d7808e8017025400f8011014e01240668009001602a4289849d0ac615743128b0b152a00d46018bad00d2027c5cf81ad0e021acc0098b81018209b45a68bcd009e3ab2009c20100322b4a005c0a3000600240058025002e004c03b8335003a12d4024856f019a024c04586070c56032432680470f9a00dc6678b8b011e0b3400a40138ade033400e800905d201640468003011618ac0a0808f1ace12ec00980ba802f15bc0018337002d00960248085013a037c13682030105005e066801d0116024c303804b0191002e05080a7019a0074004800b03d612d42b78003001a0234045862b0c9a1f2437c80ad0029002e19b833900fa07f400580171c8e0b8c082805d0189004600f8009002202bc2b78461009200dc010cb8b011d004600e84b5019a02bc2b78015012e0fe4044862b00510016002802e801303340048311066a18843118619004a008400e809500221a4c05380cf0d39008601280090622186419c8021007e01bc03140218042019401380208057005400640258012))) (q (ReplayFast.packedGroup 3 0x39540a984e7066e0c0a008c009003a0334003802100e601dc00f806b08ba179c6008a8d0c360044567820903ea2e6a008ca8d00ee360c5a3809b02fa006a005c007003a007c035800100120254009845d001601dc2f38b7b17fa083c17b8acf1b062d1a005c007003e007403580950026003c005804f0045003e0398ab080170cd40498339011a033400e8003011618ac0338097016600f2003c0110186154c28e8049008209b411480070016029c00e800900fe020400b808f012a39542f185df0bce028c0918077059e0c0419a807300f2003c270872b0132029409040178022010428e80091caa11ba008c049006e) (q (ReplayFast.packedGroup 2 0x18940668007003a007c0358a8f0006025419a8069014a2e72002cc0105f20bec5be80c11691000e0018041000e000c00282bf006d00160028036800702540058007003a007c03580110552023c0078003007a0054027800c802301dc0058007003a007c0358001001200445fe82ef05f62f5c5a08133009a) (ReplayFast.packedGroup 1 0xaa190c004801d019a001c001800b00ee007c0358001000a1894001400b8006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22708 : (runProg 6 (evenMask 217) (s22708,get4 s22708 0) p22708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6689 := (m.poolC false [53, 54] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h78 h84 h87 h92 h96 h104 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s22708 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4415 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,Z6218,Z992,Z992⟩,⟨(R u109 Z1925 109),Z7851,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2997⟩,⟨⟨Z166,(R (R Z5077 u78 78) u84 84),Z166,Z166⟩,⟨Z1145,Z6674,Z1145,Z1145⟩,(R u107 Z2233 107),(R Z3263 u111 111)⟩,⟨⟨(R Z351 u87 87),(R (R (R Z5375 u32 32) u84 84) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u92 Z1335 92),Z7019,(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u49 Z2524 49),Z3524⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5761 u32 32) u96 96),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R Z1571 u78 78) u96 96),Z7488,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,Z2759,Z3741⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4584 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z6350,Z1076,Z1076⟩,(R u104 Z1985 104),(R u124 (R u92 Z3091 92) 124)⟩,⟨⟨(R u1 Z206 1),(R (R Z5113 u78 78) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1164,Z6779,Z1164,Z1164⟩,(R u109 Z2316 109),Z3337⟩,⟨⟨(R u104 Z386 104),(R (R Z5471 u32 32) u96 96),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1385 u28 28),Z7193,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2557 113),Z3579⟩,⟨⟨Z688,Z5958,Z688,Z688⟩,⟨(R (R Z1623 u87 87) u96 96),Z7569,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,Z2796,Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4828 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1104,Z6434,Z1104,Z1104⟩,(R u104 Z2079 104),(R u109 Z3151 109)⟩,⟨⟨Z268,(R (R Z5168 u78 78) u120 120),Z268,Z268⟩,⟨(R Z1225 u32 32),Z6852,(R Z1225 u32 32),(R Z1225 u32 32)⟩,(R u109 Z2360 109),Z3412⟩,⟨⟨Z475,(R (R Z5598 u32 32) u96 96),Z475,Z475⟩,⟨Z1468,Z7283,Z1468,Z1468⟩,Z2647,Z3652⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6046,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1779,Z7672,Z1779,Z1779⟩,Z2845,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4969 u32 32) u87 87) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,Z6570,Z1127,Z1127⟩,Z2176,Z3206⟩,⟨⟨Z308,(R (R Z5271 u32 32) u96 96),Z308,Z308⟩,⟨Z1302,Z6937,Z1302,Z1302⟩,(R u49 Z2505 49),Z3467⟩,⟨⟨(R u43 Z522 43),(R (R Z5670 u32 32) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1526,Z7429,Z1526,Z1526⟩,(R u113 Z2713 113),Z3688⟩,⟨⟨(R Z930 u84 84),Z6138,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1860 u40 40),Z7778,(R Z1860 u40 40),(R Z1860 u40 40)⟩,Z2953,(R (R Z4011 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4480,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,Z6294,Z999,Z999⟩,Z1962,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z176,(R (R (R Z5084 u78 78) u84 84) u120 120),Z176,Z176⟩,⟨Z1150,Z6689,Z1150,Z1150⟩,(R u43 Z2244 43),(R u112 Z3293 112)⟩,⟨⟨Z356,(R (R (R Z5381 u32 32) u84 84) u96 96),Z356,Z356⟩,⟨(R u92 Z1344 92),Z7035,(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R u49 Z2528 49),Z3543⟩,⟨⟨(R u45 Z634 45),(R (R Z5767 u32 32) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1585,Z7503,Z1585,Z1585⟩,Z2778,Z3769⟩⟩,⟨⟨⟨Z35,(R (R Z4752 u78 78) u84 84),Z35,Z35⟩,⟨(R Z1091 u87 87),Z6374,(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R Z2017 u40 40),Z3105⟩,⟨⟨(R u65 Z232 65),(R (R Z5123 u78 78) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1204,Z6789,Z1204,Z1204⟩,(R u109 Z2324 109),Z3359⟩,⟨⟨(R u104 Z395 104),(R (R (R Z5511 u32 32) u87 87) u96 96),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u92 Z1391 92),Z7226,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u49 Z2579 49),Z3598⟩,⟨⟨Z750,Z5978,Z750,Z750⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7617,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2807,Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4859 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,Z6466,Z1108,Z1108⟩,(R u112 (R u104 Z2086 104) 112),Z3173⟩,⟨⟨Z276,(R Z5181 u78 78),Z276,Z276⟩,⟨(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),Z6866,(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120)⟩,(R u45 (R u43 Z2394 43) 45),Z3433⟩,⟨⟨Z484,(R (R Z5611 u32 32) u96 96),Z484,Z484⟩,⟨Z1490,Z7289,Z1490,Z1490⟩,(R Z2653 u60 60),Z3658⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6066,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,Z7683,Z1784,Z1784⟩,Z2853,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5012 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1132,Z6586,Z1132,Z1132⟩,(R Z2202 u108 108),Z3210⟩,⟨⟨Z318,(R (R (R Z5317 u32 32) u84 84) u96 96),Z318,Z318⟩,⟨Z1307,Z6962,Z1307,Z1307⟩,(R u113 Z2509 113),Z3493⟩,⟨⟨(R u107 Z547 107),(R (R Z5710 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1536,Z7442,Z1536,Z1536⟩,(R u113 Z2720 113),Z3712⟩,⟨⟨Z934,Z6158,Z934,Z934⟩,⟨(R u104 Z1869 104),Z7790,(R u104 Z1869 104),(R u104 Z1869 104)⟩,(R Z2968 u60 60),(R (R (R Z4149 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4556 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1008,Z6314,Z1008,Z1008⟩,(R Z1967 u40 40),(R u107 Z3042 107)⟩,⟨⟨Z189,(R (R (R Z5092 u32 32) u78 78) u96 96),Z189,Z189⟩,⟨Z1154,Z6702,Z1154,Z1154⟩,(R u45 Z2300 45),Z3319⟩,⟨⟨(R u16 Z364 16),(R (R Z5404 u84 84) u120 120),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1348 92),Z7109,(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u49 Z2532 49),Z3550⟩,⟨⟨(R u109 Z663 109),(R (R Z5773 u32 32) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1589,Z7534,Z1589,Z1589⟩,(R Z2782 u120 120),Z3793⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4768 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1096,Z6394,Z1096,Z1096⟩,(R u104 Z2026 104),(R u109 Z3134 109)⟩,⟨⟨Z255,(R Z5142 u78 78),Z255,Z255⟩,⟨Z1211,Z6801,Z1211,Z1211⟩,(R u45 Z2335 45),Z3376⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5542 u32 32) u87 87) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,Z7237,Z1412,Z1412⟩,(R u113 Z2612 113),Z3613⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5998,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1754,Z7655,Z1754,Z1754⟩,(R (R Z2835 u87 87) u120 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4864 u32 32) u96 96) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1112,Z6486,Z1112,Z1112⟩,(R (R u104 Z2098 104) u120 120),Z3181⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5198 u32 32) u84 84) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1257,Z6880,Z1257,Z1257⟩,(R u49 Z2490 49),Z3455⟩,⟨⟨Z501,Z5626,Z501,Z501⟩,⟨Z1503,Z7402,Z1503,Z1503⟩,(R (R Z2677 u84 84) u120 120),Z3674⟩,⟨⟨Z883,Z6090,Z883,Z883⟩,⟨(R u107 Z1815 107),Z7701,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2864 u40 40),Z3880⟩⟩,⟨⟨⟨Z158,(R (R (R Z5017 u32 32) u96 96) u120 120),Z158,Z158⟩,⟨Z1136,Z6610,Z1136,Z1136⟩,(R u43 Z2212 43),Z3235⟩,⟨⟨Z323,(R (R Z5339 u84 84) u87 87),Z323,Z323⟩,⟨Z1315,Z6978,Z1315,Z1315⟩,(R u113 Z2513 113),Z3500⟩,⟨⟨(R u107 Z557 107),(R (R Z5716 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1540 u32 32),Z7459,(R Z1540 u32 32),(R Z1540 u32 32)⟩,Z2736,Z3719⟩,⟨⟨Z959,Z6178,Z959,Z959⟩,⟨(R u104 Z1876 104),Z7795,(R u104 Z1876 104),(R u104 Z1876 104)⟩,Z2978,(R Z4183 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4568 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1063,Z6334,Z1063,Z1063⟩,(R u104 Z1973 104),(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨(R Z193 u84 84),(R (R (R (R Z5105 u32 32) u78 78) u87 87) u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1158,Z6719,Z1158,Z1158⟩,(R u45 Z2310 45),Z3325⟩,⟨⟨(R Z376 u40 40),(R (R Z5465 u32 32) u96 96),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1360,Z7141,Z1360,Z1360⟩,(R u113 Z2553 113),Z3557⟩,⟨⟨(R u16 Z682 16),(R (R (R Z5784 u32 32) u96 96) u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1611,Z7560,Z1611,Z1611⟩,Z2787,Z3800⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4795 u84 84) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1100,Z6414,Z1100,Z1100⟩,Z2038,(R u109 Z3143 109)⟩,⟨⟨Z262,(R (R (R Z5151 u32 32) u78 78) u96 96),Z262,Z262⟩,⟨Z1220,Z6825,Z1220,Z1220⟩,(R u45 Z2339 45),Z3385⟩,⟨⟨Z459,(R (R (R (R Z5547 u32 32) u87 87) u96 96) u120 120),Z459,Z459⟩,⟨(R u124 (R u92 Z1455 92) 124),Z7261,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,Z2626,Z3635⟩,⟨⟨(R u16 Z778 16),Z6018,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1771,Z7659,Z1771,Z1771⟩,(R Z2839 u87 87),Z3848⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1121,Z6514,Z1121,Z1121⟩,(R u109 (R u107 Z2140 107) 109),Z3195⟩,⟨⟨(R Z298 u78 78),(R (R Z5258 u32 32) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1278,Z6914,Z1278,Z1278⟩,(R u49 Z2495 49),Z3462⟩,⟨⟨Z509,(R (R Z5664 u32 32) u96 96),Z509,Z509⟩,⟨Z1516,Z7414,Z1516,Z1516⟩,(R u49 Z2688 49),Z3682⟩,⟨⟨Z907,Z6114,Z907,Z907⟩,⟨Z1837,Z7729,Z1837,Z1837⟩,(R u113 Z2928 113),Z3884⟩⟩,⟨⟨⟨Z162,Z5030,Z162,Z162⟩,⟨Z1140,Z6638,Z1140,Z1140⟩,(R u43 Z2222 43),Z3255⟩,⟨⟨(R Z347 u87 87),(R (R (R Z5363 u32 32) u84 84) u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1325,Z7004,Z1325,Z1325⟩,(R u113 Z2519 113),Z3510⟩,⟨⟨(R Z589 u28 28),(R (R Z5755 u32 32) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1554,Z7482,Z1554,Z1554⟩,Z2750,Z3735⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z6198,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u45 Z1892 45),Z7823,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u124 Z2987 124),(R Z4262 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4430 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z993,Z6222,Z993,Z993⟩,⟨Z1939,Z7852,Z1939,Z1939⟩,Z2999⟩,⟨⟨Z167,(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),Z167,Z167⟩,⟨Z1146,Z6678,Z1146,Z1146⟩,(R u107 Z2234 107),Z3264⟩,⟨⟨Z353,(R (R (R Z5376 u32 32) u84 84) u96 96),Z353,Z353⟩,⟨(R u92 Z1336 92),Z7021,(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R u49 Z2525 49),Z3525⟩,⟨⟨Z618,(R (R Z5762 u32 32) u96 96),Z618,Z618⟩,⟨Z1572,Z7489,Z1572,Z1572⟩,Z2760,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4588 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,Z6358,Z1077,Z1077⟩,Z1988,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨(R u1 Z213 1),(R (R Z5114 u78 78) u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,Z6781,Z1167,Z1167⟩,(R u109 Z2317 109),Z3351⟩,⟨⟨(R u104 Z389 104),(R (R Z5472 u32 32) u96 96),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u92 Z1387 92),Z7200,(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u113 Z2558 113),Z3589⟩,⟨⟨Z696,Z5962,Z696,Z696⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7574,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2797,Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4834 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,Z6438,Z1105,Z1105⟩,(R u112 (R u104 Z2080 104) 112),Z3158⟩,⟨⟨Z270,(R Z5170 u78 78),Z270,Z270⟩,⟨(R Z1227 u32 32),Z6854,(R Z1227 u32 32),(R Z1227 u32 32)⟩,(R u109 Z2361 109),Z3415⟩,⟨⟨Z478,(R (R Z5608 u32 32) u96 96),Z478,Z478⟩,⟨Z1471,Z7286,Z1471,Z1471⟩,(R Z2649 u60 60),Z3653⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6050,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1780,Z7678,Z1780,Z1780⟩,Z2847,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4981 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1128,Z6574,Z1128,Z1128⟩,Z2177,Z3207⟩,⟨⟨Z309,(R (R (R Z5273 u32 32) u96 96) u120 120),Z309,Z309⟩,⟨Z1304,Z6942,Z1304,Z1304⟩,(R u113 Z2506 113),Z3488⟩,⟨⟨(R u43 Z531 43),(R (R Z5671 u32 32) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1527,Z7430,Z1527,Z1527⟩,(R u113 Z2714 113),Z3707⟩,⟨⟨(R Z931 u84 84),Z6142,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1862 u40 40),Z7787,(R Z1862 u40 40),(R Z1862 u40 40)⟩,Z2963,(R (R Z4012 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4500 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1001,Z6298,Z1001,Z1001⟩,(R Z1964 u40 40),(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z178,(R (R Z5086 u78 78) u84 84),Z178,Z178⟩,⟨Z1151,Z6690,Z1151,Z1151⟩,(R u43 Z2246 43),(R u124 (R u112 Z3296 112) 124)⟩,⟨⟨(R u16 Z358 16),(R Z5384 u84 84),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u92 Z1345 92),Z7036,(R u92 Z1345 92),(R u92 Z1345 92)⟩,(R u49 Z2529 49),Z3545⟩,⟨⟨(R u109 Z657 109),(R (R Z5768 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1586,Z7507,Z1586,Z1586⟩,Z2779,Z3771⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4753 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1093,Z6382,Z1093,Z1093⟩,(R Z2018 u40 40),(R u45 Z3108 45)⟩,⟨⟨(R u65 Z233 65),(R Z5127 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1205,Z6792,Z1205,Z1205⟩,(R u109 Z2326 109),Z3372⟩,⟨⟨(R u104 Z398 104),(R (R (R Z5522 u32 32) u87 87) u96 96),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u92 Z1394 92),Z7229,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u49 Z2588 49),Z3602⟩,⟨⟨Z764,Z5982,Z764,Z764⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7631,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2809,Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4860 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1109,Z6474,Z1109,Z1109⟩,(R u104 Z2088 104),Z3176⟩,⟨⟨Z285,(R (R Z5188 u78 78) u120 120),Z285,Z285⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),Z6874,(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,(R u45 (R u43 Z2395 43) 45),Z3436⟩,⟨⟨Z485,(R (R (R Z5613 u32 32) u96 96) u120 120),Z485,Z485⟩,⟨Z1492,Z7291,Z1492,Z1492⟩,(R Z2654 u60 60),Z3668⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6070,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1789 43),Z7686,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2855,Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5013 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1133,Z6590,Z1133,Z1133⟩,(R Z2203 u108 108),Z3211⟩,⟨⟨Z320,(R (R Z5328 u84 84) u87 87),Z320,Z320⟩,⟨Z1312,Z6967,Z1312,Z1312⟩,(R u113 Z2510 113),Z3495⟩,⟨⟨(R u107 Z548 107),(R (R Z5711 u32 32) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1537,Z7443,Z1537,Z1537⟩,(R u113 Z2725 113),Z3713⟩,⟨⟨Z936,Z6162,Z936,Z936⟩,⟨(R u104 Z1870 104),Z7791,(R u104 Z1870 104),(R u104 Z1870 104)⟩,(R Z2970 u60 60),(R (R (R Z4150 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4557 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1014 u28 28),Z6318,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1968,(R u107 Z3044 107)⟩,⟨⟨(R Z190 u84 84),(R Z5094 u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1155,Z6706,Z1155,Z1155⟩,(R u45 Z2306 45),Z3321⟩,⟨⟨Z365,(R (R Z5433 u32 32) u96 96),Z365,Z365⟩,⟨Z1351,Z7113,Z1351,Z1351⟩,(R u113 Z2549 113),Z3551⟩,⟨⟨(R u16 Z672 16),(R (R (R Z5775 u32 32) u96 96) u120 120),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1590,Z7535,Z1590,Z1590⟩,(R Z2783 u120 120),Z3794⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4774 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1097,Z6398,Z1097,Z1097⟩,(R u104 Z2029 104),(R u109 Z3137 109)⟩,⟨⟨Z256,(R (R (R Z5148 u32 32) u78 78) u96 96),Z256,Z256⟩,⟨Z1213,Z6805,Z1213,Z1213⟩,(R u45 Z2336 45),Z3378⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5543 u32 32) u87 87) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1442 92),Z7239,(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u113 Z2613 113),Z3620⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z6002,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1755,Z7656,Z1755,Z1755⟩,(R (R Z2836 u87 87) u120 120),Z3831⟩⟩,⟨⟨⟨Z88,(R (R Z4866 u32 32) u96 96),Z88,Z88⟩,⟨Z1113,Z6498,Z1113,Z1113⟩,(R u45 (R u43 Z2103 43) 45),Z3182⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5225 u32 32) u87 87) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1267,Z6883,Z1267,Z1267⟩,(R u49 Z2491 49),Z3456⟩,⟨⟨(R Z506 u78 78),Z5641,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1506,Z7406,Z1506,Z1506⟩,Z2681,Z3675⟩,⟨⟨Z894,Z6094,Z894,Z894⟩,⟨(R u107 Z1818 107),Z7703,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2865 u40 40),Z3881⟩⟩,⟨⟨⟨Z159,(R (R Z5019 u32 32) u96 96),Z159,Z159⟩,⟨Z1137,Z6618,Z1137,Z1137⟩,(R u43 Z2213 43),Z3236⟩,⟨⟨Z328,(R (R (R Z5342 u32 32) u84 84) u96 96),Z328,Z328⟩,⟨Z1316,Z6979,Z1316,Z1316⟩,(R u113 Z2515 113),Z3501⟩,⟨⟨Z559,Z5741,Z559,Z559⟩,⟨Z1544,Z7460,Z1544,Z1544⟩,Z2745,Z3721⟩,⟨⟨Z960,Z6182,Z960,Z960⟩,⟨Z1879,Z7796,Z1879,Z1879⟩,(R u124 Z2984 124),(R (R Z4214 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4575 u32 32) u96 96) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1064,Z6338,Z1064,Z1064⟩,(R u104 Z1981 104),(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨Z194,(R (R Z5107 u78 78) u87 87),Z194,Z194⟩,⟨Z1160,Z6722,Z1160,Z1160⟩,(R u45 Z2311 45),Z3326⟩,⟨⟨Z380,(R (R Z5466 u32 32) u96 96),Z380,Z380⟩,⟨Z1371,Z7149,Z1371,Z1371⟩,(R u113 Z2554 113),Z3560⟩,⟨⟨(R u16 Z683 16),(R (R (R Z5785 u32 32) u96 96) u120 120),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1614,Z7562,Z1614,Z1614⟩,Z2789,Z3810⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4799 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1101,Z6418,Z1101,Z1101⟩,Z2041,(R u109 Z3145 109)⟩,⟨⟨Z263,(R (R (R (R Z5153 u32 32) u78 78) u96 96) u120 120),Z263,Z263⟩,⟨(R Z1222 u32 32),Z6827,(R Z1222 u32 32),(R Z1222 u32 32)⟩,(R u112 (R u109 Z2356 109) 112),Z3388⟩,⟨⟨Z465,(R (R (R Z5549 u32 32) u87 87) u96 96),Z465,Z465⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),Z7263,(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,Z2628,Z3637⟩,⟨⟨(R u16 Z779 16),Z6022,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1774,Z7668,Z1774,Z1774⟩,Z2841,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4927 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1122,Z6518,Z1122,Z1122⟩,(R u109 (R u107 Z2141 107) 109),Z3199⟩,⟨⟨(R Z299 u78 78),(R (R Z5268 u32 32) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1279,Z6916,Z1279,Z1279⟩,(R u49 Z2497 49),Z3463⟩,⟨⟨(R Z510 u78 78),(R (R Z5665 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1517,Z7419,Z1517,Z1517⟩,(R u49 Z2694 49),Z3683⟩,⟨⟨Z908,Z6118,Z908,Z908⟩,⟨Z1847,Z7732,Z1847,Z1847⟩,(R u113 Z2937 113),Z3885⟩⟩,⟨⟨⟨Z163,(R (R (R Z5063 u32 32) u78 78) u96 96),Z163,Z163⟩,⟨Z1142,Z6642,Z1142,Z1142⟩,(R u43 Z2224 43),(R Z3258 u111 111)⟩,⟨⟨Z348,(R Z5364 u84 84),Z348,Z348⟩,⟨Z1326,Z7005,Z1326,Z1326⟩,(R u113 Z2521 113),Z3517⟩,⟨⟨(R u92 Z594 92),(R (R (R Z5757 u32 32) u96 96) u120 120),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1563,Z7484,Z1563,Z1563⟩,Z2754,Z3737⟩,⟨⟨(R Z986 u84 84),Z6202,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1904 45),Z7831,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u124 Z2988 124),(R (R (R Z4382 u32 32) u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4432 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z995,Z6226,Z995,Z995⟩,Z1943,(R u43 Z3011 43)⟩,⟨⟨Z172,(R (R Z5080 u78 78) u84 84),Z172,Z172⟩,⟨Z1147,Z6682,Z1147,Z1147⟩,(R u107 Z2240 107),Z3266⟩,⟨⟨Z354,(R (R (R (R Z5378 u32 32) u84 84) u96 96) u120 120),Z354,Z354⟩,⟨(R u92 Z1337 92),Z7031,(R u92 Z1337 92),(R u92 Z1337 92)⟩,(R u49 Z2526 49),Z3531⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5764 u32 32) u96 96) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1583,Z7492,Z1583,Z1583⟩,Z2769,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4741 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1089 u87 87),Z6366,(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z1994,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨(R u65 Z221 65),(R Z5116 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1173,Z6784,Z1173,Z1173⟩,(R u109 Z2322 109),Z3353⟩,⟨⟨Z391,Z5473,Z391,Z391⟩,⟨(R u92 Z1388 92),Z7201,(R u92 Z1388 92),(R u92 Z1388 92)⟩,Z2575,Z3591⟩,⟨⟨Z724,Z5970,Z724,Z724⟩,⟨(R u49 (R u1 Z1697 1) 49),Z7577,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2801,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4839 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1106,Z6442,Z1106,Z1106⟩,(R u104 Z2082 104),Z3169⟩,⟨⟨Z272,(R Z5177 u78 78),Z272,Z272⟩,⟨(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),Z6855,(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120)⟩,(R u109 Z2363 109),Z3417⟩,⟨⟨Z480,(R (R Z5609 u32 32) u96 96),Z480,Z480⟩,⟨Z1477,Z7287,Z1477,Z1477⟩,(R Z2650 u60 60),Z3654⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6054,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1781,Z7680,Z1781,Z1781⟩,Z2849,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4992 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1130,Z6582,Z1130,Z1130⟩,Z2178,Z3208⟩,⟨⟨Z310,(R (R Z5275 u32 32) u96 96),Z310,Z310⟩,⟨Z1305,Z6950,Z1305,Z1305⟩,(R u113 Z2507 113),Z3489⟩,⟨⟨(R u107 Z542 107),(R (R Z5708 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1528,Z7432,Z1528,Z1528⟩,(R u113 Z2718 113),Z3708⟩,⟨⟨(R Z932 u84 84),Z6150,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1863 u40 40),Z7788,(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z2964,(R (R Z4084 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4508,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1002,Z6302,Z1002,Z1002⟩,(R Z1965 u40 40),(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z185,(R (R Z5088 u78 78) u87 87),Z185,Z185⟩,⟨Z1152,Z6694,Z1152,Z1152⟩,(R u43 Z2251 43),(R u124 (R u112 Z3302 112) 124)⟩,⟨⟨Z359,(R Z5391 u84 84),Z359,Z359⟩,⟨(R u92 Z1346 92),Z7086,(R u92 Z1346 92),(R u92 Z1346 92)⟩,(R u49 Z2530 49),Z3546⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5770 u32 32) u96 96) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1587,Z7508,Z1587,Z1587⟩,Z2780,Z3773⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1094 u87 87),Z6386,(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R Z2020 u40 40),(R u45 Z3115 45)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5128 u32 32) u78 78) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1207,Z6794,Z1207,Z1207⟩,(R (R u109 Z2328 109) u111 111),Z3373⟩,⟨⟨(R Z400 u80 80),(R (R (R Z5532 u32 32) u87 87) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u92 Z1395 92),Z7233,(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u113 Z2602 113),Z3603⟩,⟨⟨Z767,Z5986,Z767,Z767⟩,⟨Z1731,Z7632,Z1731,Z1731⟩,Z2827,Z3828⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4861 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1110,Z6478,Z1110,Z1110⟩,(R u112 (R u104 Z2090 104) 112),Z3179⟩,⟨⟨Z289,(R (R Z5189 u78 78) u120 120),Z289,Z289⟩,⟨Z1254,Z6877,Z1254,Z1254⟩,(R u112 (R u104 Z2475 104) 112),Z3437⟩,⟨⟨Z489,(R (R Z5615 u32 32) u96 96),Z489,Z489⟩,⟨Z1493,Z7292,Z1493,Z1493⟩,(R u124 Z2662 124),Z3671⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6074,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1792 43),Z7687,(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2858,Z3878⟩⟩,⟨⟨⟨Z141,(R (R Z5014 u32 32) u96 96),Z141,Z141⟩,⟨Z1134,Z6594,Z1134,Z1134⟩,(R Z2204 u108 108),Z3232⟩,⟨⟨Z321,(R (R (R (R Z5330 u32 32) u84 84) u87 87) u96 96),Z321,Z321⟩,⟨Z1313,Z6973,Z1313,Z1313⟩,(R u113 Z2511 113),Z3496⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5713 u32 32) u96 96) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1538,Z7456,Z1538,Z1538⟩,(R u113 Z2726 113),Z3715⟩,⟨⟨Z941,Z6166,Z941,Z941⟩,⟨Z1873,Z7792,Z1873,Z1873⟩,Z2971,(R (R (R Z4151 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4560 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1015 u28 28),Z6322,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R Z1969 u40 40),(R u107 Z3045 107)⟩,⟨⟨(R Z191 u84 84),(R Z5096 u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1156,Z6710,Z1156,Z1156⟩,(R u45 Z2307 45),Z3322⟩,⟨⟨(R u16 Z367 16),Z5443,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1353,Z7114,Z1353,Z1353⟩,(R u113 Z2551 113),Z3553⟩,⟨⟨Z676,(R (R Z5777 u32 32) u96 96),Z676,Z676⟩,⟨Z1591,Z7537,Z1591,Z1591⟩,(R Z2784 u120 120),Z3795⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4785 u84 84) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1098,Z6402,Z1098,Z1098⟩,(R u104 Z2032 104),(R u109 Z3139 109)⟩,⟨⟨Z257,(R (R (R Z5149 u32 32) u78 78) u96 96),Z257,Z257⟩,⟨Z1214,Z6820,Z1214,Z1214⟩,(R u45 Z2337 45),Z3380⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5544 u32 32) u87 87) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 (R u92 Z1443 92) 124),Z7246,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,(R u113 Z2614 113),Z3632⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z6010,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1756,Z7657,Z1756,Z1756⟩,(R (R Z2837 u87 87) u120 120),Z3842⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4867 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,Z6502,Z1114,Z1114⟩,(R u109 (R u107 Z2129 107) 109),Z3183⟩,⟨⟨Z296,(R (R Z5237 u32 32) u96 96),Z296,Z296⟩,⟨Z1275,Z6889,Z1275,Z1275⟩,(R u49 Z2492 49),Z3458⟩,⟨⟨(R Z507 u78 78),(R (R Z5653 u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1507,Z7410,Z1507,Z1507⟩,(R u49 Z2682 49),Z3677⟩,⟨⟨Z904,Z6102,Z904,Z904⟩,⟨(R u107 Z1828 107),Z7704,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2866 u40 40),Z3882⟩⟩,⟨⟨⟨Z160,(R (R Z5020 u32 32) u96 96),Z160,Z160⟩,⟨Z1138,Z6622,Z1138,Z1138⟩,(R u43 Z2216 43),Z3237⟩,⟨⟨Z341,(R Z5343 u84 84),Z341,Z341⟩,⟨Z1317,Z6981,Z1317,Z1317⟩,(R u113 Z2516 113),Z3505⟩,⟨⟨Z565,(R (R Z5753 u32 32) u96 96),Z565,Z565⟩,⟨(R Z1545 u32 32),Z7470,(R Z1545 u32 32),(R Z1545 u32 32)⟩,Z2748,Z3722⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z6186,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u104 Z1882 104),Z7802,(R u104 Z1882 104),(R u104 Z1882 104)⟩,(R u124 Z2985 124),(R (R Z4216 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4576 u32 32) u96 96) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1065,Z6342,Z1065,Z1065⟩,(R u104 Z1982 104),(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R u1 Z195 1),(R (R Z5109 u78 78) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1161,Z6736,Z1161,Z1161⟩,(R u45 Z2312 45),Z3327⟩,⟨⟨(R u104 Z383 104),(R (R Z5467 u32 32) u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1383 u28 28),Z7190,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2555 113),Z3561⟩,⟨⟨(R u16 Z685 16),(R (R Z5788 u32 32) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R (R Z1619 u87 87) u96 96),Z7563,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,Z2792,Z3811⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4803 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1102,Z6422,Z1102,Z1102⟩,(R Z2048 u111 111),(R u109 Z3147 109)⟩,⟨⟨Z265,(R (R (R Z5155 u32 32) u78 78) u96 96),Z265,Z265⟩,⟨(R Z1223 u32 32),Z6828,(R Z1223 u32 32),(R Z1223 u32 32)⟩,(R u112 (R u109 Z2357 109) 112),Z3392⟩,⟨⟨Z471,(R (R (R Z5550 u32 32) u87 87) u96 96),Z471,Z471⟩,⟨Z1466,Z7264,Z1466,Z1466⟩,Z2634,Z3639⟩,⟨⟨(R u16 Z782 16),Z6026,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1775,Z7669,Z1775,Z1775⟩,Z2842,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4942 u32 32) u84 84) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1124,Z6522,Z1124,Z1124⟩,Z2155,Z3202⟩,⟨⟨Z300,(R (R Z5269 u32 32) u96 96),Z300,Z300⟩,⟨Z1281,Z6933,Z1281,Z1281⟩,(R u49 Z2499 49),Z3464⟩,⟨⟨(R Z511 u78 78),(R (R Z5666 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1519,Z7425,Z1519,Z1519⟩,(R u113 Z2708 113),Z3684⟩,⟨⟨Z926,Z6126,Z926,Z926⟩,⟨Z1853,Z7772,Z1853,Z1853⟩,Z2946,Z3886⟩⟩,⟨⟨⟨Z164,(R (R (R Z5074 u78 78) u84 84) u87 87),Z164,Z164⟩,⟨Z1143,Z6646,Z1143,Z1143⟩,(R u43 Z2225 43),(R Z3260 u111 111)⟩,⟨⟨(R Z349 u87 87),(R (R (R Z5373 u32 32) u84 84) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1327,Z7006,Z1327,Z1327⟩,Z2522,Z3521⟩,⟨⟨(R u92 Z599 92),(R (R Z5759 u32 32) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R (R Z1568 u78 78) u96 96),Z7485,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,Z2756,Z3738⟩,⟨⟨(R Z988 u87 87),Z6206,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1913,Z7844,Z1913,Z1913⟩,Z2989,(R (R (R Z4383 u32 32) u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4476 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z996,Z6230,Z996,Z996⟩,Z1950,(R u43 Z3018 43)⟩,⟨⟨Z174,(R (R Z5082 u78 78) u84 84),Z174,Z174⟩,⟨Z1149,Z6686,Z1149,Z1149⟩,(R (R (R u107 Z2241 107) u108 108) u111 111),(R u124 Z3291 124)⟩,⟨⟨(R u16 Z355 16),(R (R (R Z5380 u32 32) u84 84) u96 96),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1342,Z7033,Z1342,Z1342⟩,(R u49 Z2527 49),Z3540⟩,⟨⟨(R u45 Z628 45),(R (R Z5766 u32 32) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1584,Z7501,Z1584,Z1584⟩,Z2770,Z3765⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4747 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1090 u87 87),Z6370,(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z1996,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,Z6788,Z1201,Z1201⟩,(R u109 Z2323 109),Z3357⟩,⟨⟨(R u104 Z392 104),Z5482,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u92 Z1389 92),Z7218,(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u49 Z2576 49),Z3596⟩,⟨⟨(R u16 Z732 16),Z5974,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7601,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2804,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4849 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1107,Z6458,Z1107,Z1107⟩,(R u112 (R u104 Z2084 104) 112),Z3171⟩,⟨⟨Z273,(R (R Z5179 u78 78) u120 120),Z273,Z273⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),Z6865,(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,(R u45 (R u43 Z2393 43) 45),Z3418⟩,⟨⟨Z483,(R (R Z5610 u32 32) u96 96),Z483,Z483⟩,⟨Z1489,Z7288,Z1489,Z1489⟩,Z2651,Z3656⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6058,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1782,Z7682,Z1782,Z1782⟩,Z2851,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5002 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1131,Z6585,Z1131,Z1131⟩,Z2201,Z3209⟩,⟨⟨Z315,(R (R Z5276 u32 32) u96 96),Z315,Z315⟩,⟨Z1306,Z6959,Z1306,Z1306⟩,(R u113 Z2508 113),Z3491⟩,⟨⟨(R u107 Z545 107),(R (R Z5709 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1529,Z7435,Z1529,Z1529⟩,(R u113 Z2719 113),Z3710⟩,⟨⟨(R Z933 u84 84),Z6154,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1867,Z7789,Z1867,Z1867⟩,Z2965,(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4516 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,Z6306,Z1005,Z1005⟩,(R Z1966 u40 40),(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R Z188 u84 84),(R Z5089 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1153,Z6698,Z1153,Z1153⟩,(R u45 Z2299 45),Z3317⟩,⟨⟨(R u16 Z361 16),(R (R Z5393 u84 84) u120 120),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u92 Z1347 92),Z7098,(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u49 Z2531 49),Z3547⟩,⟨⟨(R u109 Z660 109),(R (R Z5772 u32 32) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1588,Z7518,Z1588,Z1588⟩,(R Z2781 u120 120),Z3774⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4766 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z6390,Z1095,Z1095⟩,(R Z2021 u40 40),(R u45 Z3121 45)⟩,⟨⟨Z247,(R (R (R Z5138 u32 32) u78 78) u96 96),Z247,Z247⟩,⟨Z1208,Z6797,Z1208,Z1208⟩,(R u45 Z2334 45),Z3375⟩,⟨⟨(R u1 Z414 1),(R Z5540 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,Z7234,Z1397,Z1397⟩,(R u113 Z2605 113),Z3604⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5994,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1742,Z7653,Z1742,Z1742⟩,Z2830,Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4862 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1111,Z6482,Z1111,Z1111⟩,(R u112 (R u104 Z2093 104) 112),Z3180⟩,⟨⟨Z292,(R (R Z5194 u84 84) u87 87),Z292,Z292⟩,⟨Z1255,Z6879,Z1255,Z1255⟩,(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112),Z3452⟩,⟨⟨Z500,(R (R Z5616 u32 32) u96 96),Z500,Z500⟩,⟨Z1496,Z7399,Z1496,Z1496⟩,(R u124 Z2668 124),Z3672⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6086,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1801 43),Z7697,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R Z2861 u40 40),Z3879⟩⟩,⟨⟨⟨Z148,(R (R Z5015 u32 32) u96 96),Z148,Z148⟩,⟨Z1135,Z6598,Z1135,Z1135⟩,(R Z2205 u108 108),Z3234⟩,⟨⟨Z322,(R (R (R Z5336 u84 84) u87 87) u120 120),Z322,Z322⟩,⟨Z1314,Z6977,Z1314,Z1314⟩,(R u113 Z2512 113),Z3498⟩,⟨⟨(R u107 Z556 107),(R (R Z5715 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1539,Z7457,Z1539,Z1539⟩,Z2734,Z3716⟩,⟨⟨Z945,Z6174,Z945,Z945⟩,⟨(R u104 Z1875 104),Z7793,(R u104 Z1875 104),(R u104 Z1875 104)⟩,(R u124 Z2976 124),(R (R (R Z4152 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4564 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,Z6330,Z1042,Z1042⟩,(R u104 Z1970 104),(R u124 Z3079 124)⟩,⟨⟨(R Z192 u84 84),(R (R Z5098 u78 78) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1157,Z6713,Z1157,Z1157⟩,(R u45 Z2309 45),Z3323⟩,⟨⟨(R u16 Z370 16),(R (R Z5464 u32 32) u96 96),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1358,Z7140,Z1358,Z1358⟩,(R u113 Z2552 113),Z3555⟩,⟨⟨Z679,(R (R Z5778 u32 32) u96 96),Z679,Z679⟩,⟨Z1610,Z7538,Z1610,Z1610⟩,(R Z2786 u120 120),Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4789 u32 32) u84 84) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1099,Z6406,Z1099,Z1099⟩,Z2035,(R u109 Z3141 109)⟩,⟨⟨Z261,(R (R (R Z5150 u32 32) u78 78) u96 96),Z261,Z261⟩,⟨Z1217,Z6824,Z1217,Z1217⟩,(R u45 Z2338 45),Z3382⟩,⟨⟨Z455,(R (R (R Z5545 u32 32) u87 87) u96 96),Z455,Z455⟩,⟨(R u124 (R u92 Z1449 92) 124),Z7247,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,(R u113 Z2617 113),Z3633⟩,⟨⟨(R Z776 u111 111),Z6014,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1768,Z7658,Z1768,Z1768⟩,(R (R Z2838 u87 87) u120 120),Z3847⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4888,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1115,Z6506,Z1115,Z1115⟩,(R u109 (R u107 Z2139 107) 109),Z3184⟩,⟨⟨(R Z297 u78 78),(R (R Z5248 u32 32) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1276,Z6908,Z1276,Z1276⟩,(R u49 Z2493 49),Z3460⟩,⟨⟨(R Z508 u78 78),(R (R Z5663 u32 32) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1515,Z7411,Z1515,Z1515⟩,(R u49 Z2687 49),Z3680⟩,⟨⟨Z906,Z6110,Z906,Z906⟩,⟨Z1833,Z7723,Z1833,Z1833⟩,(R u49 Z2902 49),Z3883⟩⟩,⟨⟨⟨Z161,Z5023,Z161,Z161⟩,⟨Z1139,Z6634,Z1139,Z1139⟩,(R u43 Z2217 43),Z3246⟩,⟨⟨Z344,(R Z5346 u84 84),Z344,Z344⟩,⟨Z1324,Z7002,Z1324,Z1324⟩,(R u113 Z2517 113),Z3506⟩,⟨⟨(R u16 Z576 16),(R (R Z5754 u32 32) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1550,Z7479,Z1550,Z1550⟩,Z2749,Z3733⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z6190,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R Z1887 u108 108),Z7808,(R Z1887 u108 108),(R Z1887 u108 108)⟩,(R u124 Z2986 124),(R (R Z4259 u84 84) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4582 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1067,Z6346,Z1067,Z1067⟩,(R u104 Z1984 104),(R u124 Z3089 124)⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5111 u78 78) u87 87) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1163,Z6739,Z1163,Z1163⟩,(R u109 Z2314 109),Z3328⟩,⟨⟨Z385,(R (R (R Z5469 u32 32) u96 96) u120 120),Z385,Z385⟩,⟨(R Z1384 u28 28),Z7191,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u113 Z2556 113),Z3575⟩,⟨⟨(R u16 Z686 16),Z5954,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R (R Z1620 u87 87) u96 96),Z7566,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,Z2795,Z3813⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4816 u32 32) u87 87) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,Z6430,Z1103,Z1103⟩,(R u112 (R u104 Z2077 104) 112),(R u109 Z3150 109)⟩,⟨⟨Z267,(R (R (R Z5156 u32 32) u78 78) u96 96),Z267,Z267⟩,⟨Z1224,Z6851,Z1224,Z1224⟩,(R u112 (R u109 Z2358 109) 112),Z3399⟩,⟨⟨Z472,(R (R Z5588 u32 32) u96 96),Z472,Z472⟩,⟨Z1467,Z7274,Z1467,Z1467⟩,Z2635,Z3641⟩,⟨⟨(R u16 Z788 16),Z6034,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1778,Z7670,Z1778,Z1778⟩,Z2844,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4956 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1126,Z6526,Z1126,Z1126⟩,Z2175,Z3205⟩,⟨⟨Z304,(R (R Z5270 u32 32) u96 96),Z304,Z304⟩,⟨Z1301,Z6934,Z1301,Z1301⟩,(R u49 Z2500 49),Z3465⟩,⟨⟨Z512,(R (R (R Z5668 u32 32) u96 96) u120 120),Z512,Z512⟩,⟨Z1525,Z7427,Z1525,Z1525⟩,(R u113 Z2712 113),Z3686⟩,⟨⟨Z927,Z6134,Z927,Z927⟩,⟨(R Z1858 u40 40),Z7773,(R Z1858 u40 40),(R Z1858 u40 40)⟩,Z2952,(R Z3978 u78 78)⟩⟩,⟨⟨⟨Z165,(R (R Z5075 u78 78) u84 84),Z165,Z165⟩,⟨Z1144,Z6650,Z1144,Z1144⟩,(R u107 Z2232 107),(R Z3262 u111 111)⟩,⟨⟨(R Z350 u87 87),(R (R (R Z5374 u32 32) u84 84) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u92 Z1334 92),Z7018,(R u92 Z1334 92),(R u92 Z1334 92)⟩,(R u49 Z2523 49),Z3522⟩,⟨⟨(R u92 Z605 92),(R (R Z5760 u32 32) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R Z1569 u78 78) u96 96),Z7487,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,Z2757,Z3739⟩,⟨⟨Z990,Z6214,Z990,Z990⟩,⟨(R u109 Z1924 109),Z7845,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2991,(R (R (R Z4384 u32 32) u87 87) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22708 ok22708)
