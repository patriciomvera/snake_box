import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s30932 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 218397) (lf 14319978842148) (lf 3589)) (node (lf 15829951136902) (lf 7047339124469776) (lf 15829951136902) (lf 15829951136902)) (node (lf 30789702341) (lf 27669322792) (lf 30789702341) (lf 30789702341)) (node (lf 28627557) (lf 13487288883208) (lf 28627557) (lf 28627557))) (node (node (lf 10464723799172) (lf 218447) (lf 6626779413372970) (lf 10464723799172)) (node (lf 14911036967) (lf 7472850127589392) (lf 14911036967) (lf 14911036967)) (node (lf 29717011141) (lf 7893830477048884) (lf 29717011141) (lf 29717011141)) (node (lf 62248653) (lf 8317823746088968) (lf 62248653) (lf 62248653))) (node (node (lf 21258769) (lf 21915258896) (lf 8597929972496434) (lf 21258769)) (node (lf 64322229) (lf 8952244107526168) (lf 64322229) (lf 64322229)) (node (lf 15725791765) (lf 29976715276) (lf 15725791765) (lf 15725791765)) (node (lf 13097123365570612) (lf 17616110380044) (lf 13097123365570612) (lf 13097123365570612))) (node (node (lf 15481371) (lf 34134096924) (lf 15481371) (lf 15481371)) (node (lf 16013853) (lf 13768878748700) (lf 16013853) (lf 16013853)) (node (lf 114379) (lf 14527771484202) (lf 114379) (lf 114379)) (node (lf 34560404157) (lf 9019313780449300) (lf 34560404157) (lf 34560404157)))) (node (node (node (lf 83595) (lf 208171) (lf 7330054006658086) (lf 83595)) (node (lf 5372024290913567754) (lf 14175560022032) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 52792967) (lf 17484844941352) (lf 52792967) (lf 52792967)) (node (lf 118375) (lf 12112894117896) (lf 118375) (lf 118375))) (node (node (lf 6047408653) (lf 207763) (lf 9020141366966314) (lf 6047408653)) (node (lf 90673) (lf 8952243033784336) (lf 90673) (lf 90673)) (node (lf 32132931215) (lf 8881879389356086) (lf 32132931215) (lf 32132931215)) (node (lf 17074789935) (lf 17611278523404) (lf 17074789935) (lf 17074789935))) (node (node (lf 7400970914441363) (lf 11841667356696) (lf 8176268602279996) (lf 7400970914441363)) (node (lf 64843431) (lf 24172843036) (lf 64843431) (lf 64843431)) (node (lf 42519) (lf 14525348215822) (lf 42519) (lf 42519)) (node (lf 33353331) (lf 16245742149644) (lf 33353331) (lf 33353331))) (node (node (lf 16530959) (lf 30107549742) (lf 16530959) (lf 16530959)) (node (lf 16545335) (lf 17344721098780) (lf 16545335) (lf 16545335)) (node (lf 32815701) (lf 16385212210224) (lf 32815701) (lf 32815701)) (node (lf 6886012573489609790) (lf 11704602217508) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 51712645) (lf 220469) (lf 6908391294264358) (lf 51712645)) (node (lf 14641550885) (lf 13763241594896) (lf 14641550885) (lf 14641550885)) (node (lf 29180138181) (lf 7894104281216044) (lf 29180138181) (lf 29180138181)) (node (lf 12673603213496360) (lf 8596412506852360) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 10615537167) (lf 209257) (lf 8175030041076784) (lf 10615537167)) (node (lf 5516420680164066322) (lf 6062590089247768) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 10891858449) (lf 8952251086848076) (lf 10891858449) (lf 10891858449)) (node (lf 67493553) (lf 32779552780) (lf 67493553) (lf 67493553))) (node (node (lf 28635902613) (lf 15419375140888) (lf 8600955240108094) (lf 28635902613)) (node (lf 5660817894048289818) (lf 14179318126620) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 126663) (lf 28366627876) (lf 126663) (lf 126663)) (node (lf 131829) (lf 8174475721856014) (lf 131829) (lf 131829))) (node (node (lf 14865) (lf 15418170064954) (lf 14865) (lf 14865)) (node (lf 17062194719) (lf 15414394376222) (lf 17062194719) (lf 17062194719)) (node (lf 115423) (lf 15972899016766) (lf 115423) (lf 115423)) (node (lf 67501821) (lf 15965762901028) (lf 67501821) (lf 67501821)))) (node (node (node (lf 70153) (lf 222127) (lf 9020278269049894) (lf 70153)) (node (lf 25413638827) (lf 17474107497488) (lf 25413638827) (lf 25413638827)) (node (lf 61709003) (lf 15417347172398) (lf 61709003) (lf 61709003)) (node (lf 65919723) (lf 8175024672367624) (lf 65919723) (lf 65919723))) (node (node (lf 6581132813) (lf 213919) (lf 8176266991667248) (lf 6581132813)) (node (lf 7126927893) (lf 12802238995480) (lf 7126927893) (lf 7126927893)) (node (lf 59089613) (lf 15349711927304) (lf 59089613) (lf 59089613)) (node (lf 17624190787760) (lf 15965762901004) (lf 17624190787760) (lf 17624190787760))) (node (node (lf 41758355) (lf 26886311964) (lf 41758355) (lf 41758355)) (node (lf 8809175004832922) (lf 12805997094940) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 59093657) (lf 15348109172774) (lf 59093657) (lf 59093657)) (node (lf 66975475) (lf 12939141597204) (lf 66975475) (lf 66975475))) (node (node (lf 5263726381306497570) (lf 15421659725908) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 33848881) (lf 8949358694788126) (lf 33848881) (lf 33848881)) (node (lf 6381115388755739682) (lf 16798749354088) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 220075) (lf 16791473513508) (lf 220075) (lf 220075))))) (node (node (node (node (lf 34323) (lf 199973) (lf 16245742149668) (lf 34323)) (node (lf 6587436553) (lf 7891764060893200) (lf 6587436553) (lf 6587436553)) (node (lf 30791801541) (lf 15417347172392) (lf 30791801541) (lf 30791801541)) (node (lf 30726757) (lf 17610473216008) (lf 30726757) (lf 30726757))) (node (node (lf 13764334260870) (lf 209233) (lf 8315629286219818) (lf 13764334260870)) (node (lf 8468059687) (lf 7262018771392528) (lf 8468059687) (lf 8468059687)) (node (lf 15146256012484) (lf 7895342305548340) (lf 15146256012484) (lf 15146256012484)) (node (lf 62245581) (lf 8319473013542920) (lf 62245581) (lf 62245581))) (node (node (lf 28097979017) (lf 15412515325456) (lf 9020279879662642) (lf 28097979017)) (node (lf 8470160935) (lf 12390725860380) (lf 8470160935) (lf 8470160935)) (node (lf 32940337813) (lf 29980392460) (lf 32940337813) (lf 32940337813)) (node (lf 64349877) (lf 15968178829324) (lf 64349877) (lf 64349877))) (node (node (lf 41760395) (lf 15419376713758) (lf 41760395) (lf 41760395)) (node (lf 16793233949) (lf 15418152481820) (lf 16793233949) (lf 16793233949)) (node (lf 128723) (lf 16383600024618) (lf 128723) (lf 128723)) (node (lf 34021431997) (lf 9019451219403796) (lf 34021431997) (lf 34021431997)))) (node (node (node (lf 6836920372497540) (lf 219439) (lf 6274935152992294) (lf 6836920372497540)) (node (lf 12804953031818) (lf 17474107488272) (lf 12804953031818) (lf 12804953031818)) (node (lf 102985) (lf 14041878649900) (lf 102985) (lf 102985)) (node (lf 62771943) (lf 15961199495176) (lf 62771943) (lf 62771943))) (node (node (lf 4829408839209325572) (lf 217441) (lf 8176266186360874) (lf 4829408839209325572)) (node (lf 6589010449) (lf 20413167640) (lf 6589010449) (lf 6589010449)) (node (lf 7825252091006094) (lf 8881879926227002) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 62772943) (lf 12939141589004) (lf 62772943) (lf 62772943))) (node (node (lf 11416121877) (lf 12391423174680) (lf 8177093236006972) (lf 11416121877)) (node (lf 48065177) (lf 27400359964) (lf 48065177) (lf 48065177)) (node (lf 6165082517612825622) (lf 28358756372) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 130807) (lf 16798721298444) (lf 130807) (lf 130807))) (node (node (lf 15281266963598) (lf 14182431890484) (lf 15281266963598) (lf 15281266963598)) (node (lf 16543279) (lf 17344989535260) (lf 16543279) (lf 16543279)) (node (lf 32815645) (lf 15349991373874) (lf 32815645) (lf 32815645)) (node (lf 34560925375) (lf 13491315428388) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 10228231) (lf 217399) (lf 9019453635322918) (lf 10228231)) (node (lf 8200149541) (lf 17336668016656) (lf 8200149541) (lf 8200149541)) (node (lf 29178038921) (lf 8950597524426796) (lf 29178038921) (lf 29178038921)) (node (lf 119527) (lf 6696731277808648) (lf 119527) (lf 119527))) (node (node (lf 21378702983) (lf 209261) (lf 6697973597108272) (lf 21378702983)) (node (lf 32664021683) (lf 7258858749180952) (lf 32664021683) (lf 32664021683)) (node (lf 11828556983210000) (lf 8881883415887956) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 62247601) (lf 12941557517324) (lf 62247601) (lf 62247601))) (node (node (lf 14592728181394) (lf 26213891100) (lf 9023443391535172) (lf 14592728181394)) (node (lf 33738816187) (lf 17477865592860) (lf 33738816187) (lf 33738816187)) (node (lf 25473621) (lf 29980392484) (lf 25473621) (lf 25473621)) (node (lf 131817) (lf 6697969033705486) (lf 131817) (lf 131817))) (node (node (lf 49689) (lf 14045667956808) (lf 49689) (lf 49689)) (node (lf 34275686047) (lf 8878302755313694) (lf 34275686047) (lf 34275686047)) (node (lf 115297) (lf 16797532743742) (lf 115297) (lf 115297)) (node (lf 67501793) (lf 12942899699748) (lf 67501793) (lf 67501793)))) (node (node (node (lf 9808654857) (lf 206149) (lf 8177090283216934) (lf 9808654857)) (node (lf 25279158954) (lf 7260369503938576) (lf 25279158954) (lf 25279158954)) (node (lf 8247326714725514) (lf 15418152481838) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62772939) (lf 7331286930716680) (lf 62772939) (lf 62772939))) (node (node (lf 10876100105) (lf 211867) (lf 8317829114798128) (lf 10876100105)) (node (lf 15719492133) (lf 7893689279997976) (lf 15719492133) (lf 15719492133)) (node (lf 30253879953) (lf 15352396292104) (lf 30253879953) (lf 30253879953)) (node (lf 65923827) (lf 12255702310924) (lf 65923827) (lf 65923827))) (node (node (lf 48049799) (lf 27669317148) (lf 48049799) (lf 48049799)) (node (lf 96829) (lf 14592710305820) (lf 96829) (lf 96829)) (node (lf 47691) (lf 15971282112550) (lf 47691) (lf 47691)) (node (lf 65918651) (lf 17612083841044) (lf 65918651) (lf 65918651))) (node (node (lf 85543) (lf 17347424090208) (lf 85543) (lf 85543)) (node (lf 22007428708400) (lf 7895339352758302) (lf 22007428708400) (lf 22007428708400)) (node (lf 117443) (lf 17623919951980) (lf 117443) (lf 117443)) (node (lf 198925) (lf 14318905096228) (lf 198925) (lf 198925))))) (node (node (node (node (lf 75397) (lf 208165) (lf 17623358165028) (lf 75397)) (node (lf 14105727525) (lf 19337852944) (lf 14105727525) (lf 14105727525)) (node (lf 7473132551373956) (lf 14045636759592) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 30722597) (lf 7328125834763272) (lf 30722597) (lf 30722597))) (node (node (lf 11278859) (lf 217429) (lf 8175029235770410) (lf 11278859)) (node (lf 14914706987) (lf 8950868644239376) (lf 14914706987) (lf 14914706987)) (node (lf 16247379040964) (lf 8952247865622580) (lf 16247379040964) (lf 16247379040964)) (node (lf 62233261) (lf 8601222870259720) (lf 62233261) (lf 62233261))) (node (node (lf 27963499150) (lf 17343518406672) (lf 8389847395389490) (lf 27963499150)) (node (lf 10915272581729302) (lf 14039999593500) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 32939281045) (lf 31197024268) (lf 32939281045) (lf 32939281045)) (node (lf 66448053) (lf 17617452562444) (lf 66448053) (lf 66448053))) (node (node (lf 12803069781130) (lf 12392634017836) (lf 12803069781130) (lf 12803069781130)) (node (lf 34006726317) (lf 14183076237340) (lf 34006726317) (lf 34006726317)) (node (lf 128667) (lf 17622161227818) (lf 128667) (lf 128667)) (node (lf 9024618898766012) (lf 8597925945964564) (lf 9024618898766012) (lf 9024618898766012)))) (node (node (node (lf 18092549) (lf 203057) (lf 7330466323521574) (lf 18092549)) (node (lf 16105366963338) (lf 6344063994313744) (lf 16105366963338) (lf 16105366963338)) (node (lf 14114132489) (lf 17340426116140) (lf 14114132489) (lf 14114132489)) (node (lf 62770887) (lf 6203875186985992) (lf 62770887) (lf 62770887))) (node (node (lf 4830535840238408708) (lf 197987) (lf 8600952555753514) (lf 4830535840238408708)) (node (lf 12868113) (lf 13764315330584) (lf 12868113) (lf 12868113)) (node (lf 107089) (lf 8880507415730248) (lf 107089) (lf 107089)) (node (lf 17486886587598) (lf 23634921484) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 4973805503337735172) (lf 13425302336536) (lf 8319479992864828) (lf 4973805503337735172)) (node (lf 47802520) (lf 33855393820) (lf 47802520) (lf 47802520)) (node (lf 126681) (lf 14525081352212) (lf 126681) (lf 126681)) (node (lf 64874167) (lf 17624968783884) (lf 64874167) (lf 64874167))) (node (node (lf 15901) (lf 14044993460278) (lf 15901) (lf 15901)) (node (lf 33324591) (lf 17483234322460) (lf 33324591) (lf 33324591)) (node (lf 58043085) (lf 17622163324978) (lf 58043085) (lf 58043085)) (node (lf 9024756338244798) (lf 16377544461348) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 43848327) (lf 219451) (lf 8175715893671974) (lf 43848327)) (node (lf 14645748269) (lf 7189451003418640) (lf 14645748269) (lf 14645748269)) (node (lf 8177645701663940) (lf 7895478670761004) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61197001) (lf 6626774849970184) (lf 61197001) (lf 61197001))) (node (node (lf 10877042234502) (lf 209263) (lf 8316454725253168) (lf 10877042234502)) (node (lf 8527424343074466) (lf 11840163174424) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 54894281) (lf 28364553770) (lf 54894281) (lf 54894281)) (node (lf 67490513) (lf 16789862894604) (lf 67490513) (lf 67490513))) (node (node (lf 14430743) (lf 42753052) (lf 9023445002147920) (lf 14430743)) (node (lf 25684698795) (lf 26862443548) (lf 25684698795) (lf 25684698795)) (node (lf 25473561) (lf 31193878564) (lf 25473561) (lf 25473561)) (node (lf 128635) (lf 8316450161850382) (lf 128635) (lf 128635))) (node (node (lf 22051) (lf 14183643782220) (lf 22051) (lf 22051)) (node (lf 17480431529118) (lf 15414394379294) (lf 17480431529118) (lf 17480431529118)) (node (lf 15491736383696) (lf 15971289976900) (lf 15491736383696) (lf 15491736383696)) (node (lf 67500769) (lf 15966568210468) (lf 67500769) (lf 67500769)))) (node (node (node (lf 4758337233298133510) (lf 214345) (lf 8389845784776742) (lf 4758337233298133510)) (node (lf 31724755626) (lf 8949219376785424) (lf 31724755626) (lf 31724755626)) (node (lf 10891856397) (lf 14183613110318) (lf 10891856397) (lf 10891856397)) (node (lf 8812479994762410) (lf 8597924335351816) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 6581131785) (lf 219519) (lf 8600953361059888) (lf 6581131785)) (node (lf 10844766129644564) (lf 7471889128649752) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 108115) (lf 17620541702152) (lf 108115) (lf 108115)) (node (lf 8813030826419378) (lf 15966568210444) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 9857674860046344) (lf 28496930844) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 32799291) (lf 12806265531420) (lf 32799291) (lf 32799291)) (node (lf 38427) (lf 17622160179238) (lf 38427) (lf 38427)) (node (lf 17346914877) (lf 9018626585676820) (lf 17346914877) (lf 17346914877))) (node (node (lf 5299825684777029154) (lf 17488612752508) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 102083) (lf 12392604915752) (lf 102083) (lf 102083)) (node (lf 118467) (lf 17624993693812) (lf 118467) (lf 118467)) (node (lf 208141) (lf 16792815695908) (lf 208141) (lf 208141))))) (node (node (node (node (lf 75399) (lf 208167) (lf 6204154091426854) (lf 75399)) (node (lf 7931189803) (lf 12526286288912) (lf 7931189803) (lf 7931189803)) (node (lf 101959) (lf 15420568410152) (lf 101959) (lf 101959)) (node (lf 61196997) (lf 8313700577454088) (lf 61196997) (lf 61196997))) (node (node (lf 53288587) (lf 214359) (lf 7331291494119466) (lf 53288587)) (node (lf 14914706959) (lf 7895887229528080) (lf 14914706959) (lf 14914706959)) (node (lf 6020685853485732878) (lf 7262023871666230) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 122479) (lf 12113699413004) (lf 122479) (lf 122479))) (node (node (lf 13380115) (lf 20418672664) (lf 8175856285416508) (lf 13380115)) (node (lf 64843443) (lf 17338547059740) (lf 64843443) (lf 64843443)) (node (lf 8599858840176788) (lf 34418262028) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34021427925) (lf 16381571008524) (lf 34021427925) (lf 34021427925))) (node (node (lf 16005645) (lf 17343525746732) (lf 16005645) (lf 16005645)) (node (lf 33872508084) (lf 17481623703580) (lf 33872508084) (lf 33872508084)) (node (lf 25475661) (lf 15349990849584) (lf 25475661) (lf 25475661)) (node (lf 17347436095) (lf 9020275853130772) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 9710085) (lf 208179) (lf 8597103728156710) (lf 9710085)) (node (lf 6588487181) (lf 8877338803584016) (lf 6588487181) (lf 6588487181)) (node (lf 31325523653) (lf 8878854390179884) (lf 31325523653) (lf 31325523653)) (node (lf 8671741968485542) (lf 7329775102217224) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 10611335695) (lf 199017) (lf 6626917657633840) (lf 10611335695)) (node (lf 46487696) (lf 15413589063704) (lf 46487696) (lf 46487696)) (node (lf 13040393801) (lf 8954174695340104) (lf 13040393801) (lf 13040393801)) (node (lf 62773937) (lf 27938277388) (lf 62773937) (lf 62773937))) (node (node (lf 28628560531) (lf 14182424550424) (lf 9023442317793340) (lf 28628560531)) (node (lf 8202774059) (lf 12530044393500) (lf 8202774059) (lf 8202774059)) (node (lf 108183) (lf 28364526628) (lf 108183) (lf 108183)) (node (lf 67497717) (lf 6203875992292366) (lf 67497717) (lf 67497717))) (node (node (lf 15889) (lf 15419383005238) (lf 15889) (lf 15889)) (node (lf 17062196791) (lf 11840967954462) (lf 17062196791) (lf 17062196791)) (node (lf 49759) (lf 16246165788732) (lf 49759) (lf 49759)) (node (lf 17347443297) (lf 12942094390308) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 52240007) (lf 213313) (lf 9020140830095398) (lf 52240007)) (node (lf 14641547789) (lf 12526286298128) (lf 14641547789) (lf 14641547789)) (node (lf 8177645701663880) (lf 8951422158153772) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 28628523) (lf 8385993467518984) (lf 28628523) (lf 28628523))) (node (node (lf 14177456166022) (lf 215971) (lf 8175854674803760) (lf 14177456166022)) (node (lf 92725) (lf 7893139524179992) (lf 92725) (lf 92725)) (node (lf 54894225) (lf 14522662278152) (lf 54894225) (lf 54894225)) (node (lf 17624191848656) (lf 12942094390284) (lf 17624191848656) (lf 17624191848656))) (node (node (lf 40185491) (lf 24470383644) (lf 8601373194116200) (lf 40185491)) (node (lf 25145726619) (lf 30089960476) (lf 25145726619) (lf 25145726619)) (node (lf 111317) (lf 31999188004) (lf 111317) (lf 111317)) (node (lf 66976507) (lf 9020687364687886) (lf 66976507) (lf 66976507))) (node (node (lf 91811) (lf 14596229081166) (lf 91811) (lf 91811)) (node (lf 16546353) (lf 8878852511131678) (lf 16546353) (lf 16546353)) (node (lf 52837) (lf 16246171031632) (lf 52837) (lf 52837)) (node (lf 203659) (lf 17615841943588) (lf 203659) (lf 203659)))) (node (node (node (lf 20573393541) (lf 210255) (lf 9023439365003302) (lf 20573393541)) (node (lf 6589011471) (lf 8949356815739920) (lf 6589011471) (lf 6589011471)) (node (lf 5984022775292528652) (lf 17347405463598) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 12815647313020972) (lf 8386955540200456) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 10884489741) (lf 21915252752) (lf 9023990462998576) (lf 10884489741)) (node (lf 64318131) (lf 7895338547451928) (lf 64318131) (lf 64318131)) (node (lf 124627) (lf 29974088716) (lf 124627) (lf 124627)) (node (lf 15733664309) (lf 12943168136204) (lf 15733664309) (lf 15733664309))) (node (node (lf 56963733) (lf 30089971228) (lf 56963733) (lf 56963733)) (node (lf 16793237021) (lf 14592978742300) (lf 16793237021) (lf 16793237021)) (node (lf 113363) (lf 14525087119402) (lf 113363) (lf 113363)) (node (lf 6849983639570135100) (lf 6697145205284884) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 24471487622) (lf 10464698314768) (lf 24471487622) (lf 24471487622)) (node (lf 5840188786643076100) (lf 17340426115112) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 124611) (lf 12112894105608) (lf 124611) (lf 124611)) (node (lf 202005) (lf 15968447265828) (lf 202005) (lf 202005)))))) (node (node (node (node (node (lf 5637) (lf 220445) (lf 16244131530788) (lf 5637)) (node (lf 6587436581) (lf 7188076613873680) (lf 6587436581) (lf 6587436581)) (node (lf 27567426181) (lf 30089960488) (lf 27567426181) (lf 27567426181)) (node (lf 30724709) (lf 14311925749768) (lf 30724709) (lf 30724709))) (node (node (lf 7047339141565572) (lf 221519) (lf 6697148158074922) (lf 7047339141565572)) (node (lf 8468585999) (lf 7895062595801104) (lf 8468585999) (lf 8468585999)) (node (lf 31864494789) (lf 7894105354957876) (lf 31864494789) (lf 31864494789)) (node (lf 62248621) (lf 8388192490790920) (lf 62248621) (lf 62248621))) (node (node (lf 23794622089) (lf 13424763366416) (lf 9020142440708146) (lf 23794622089)) (node (lf 64318101) (lf 21216902172) (lf 64318101) (lf 64318101)) (node (lf 6128983214411523140) (lf 28369254412) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 6705727163172169780) (lf 13081949796364) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 15482395) (lf 34142485532) (lf 15482395) (lf 15482395)) (node (lf 32799277) (lf 14043757704220) (lf 32799277) (lf 32799277)) (node (lf 128735) (lf 15971283161130) (lf 128735) (lf 128735)) (node (lf 34560400061) (lf 6626913899537428) (lf 34560400061) (lf 34560400061)))) (node (node (node (lf 99979) (lf 216365) (lf 8174478943081510) (lf 99979)) (node (lf 25144153739) (lf 14587878455312) (lf 25144153739) (lf 25144153739)) (node (lf 60661447) (lf 17488603052072) (lf 60661447) (lf 60661447)) (node (lf 29151847) (lf 12937530984456) (lf 29151847) (lf 29151847))) (node (node (lf 10342375949) (lf 211297) (lf 8175853869497386) (lf 10342375949)) (node (lf 6589012521) (lf 10878086297624) (lf 6589012521) (lf 6589012521)) (node (lf 27836386959) (lf 8952248134058038) (lf 27836386959) (lf 27836386959)) (node (lf 12886153764588590) (lf 19873671180) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 76309) (lf 13423423281176) (lf 8317006091683900) (lf 76309)) (node (lf 25683644055) (lf 24441802780) (lf 25683644055) (lf 25683644055)) (node (lf 60999) (lf 15349981936654) (lf 60999) (lf 60999)) (node (lf 33353319) (lf 17620136927244) (lf 33353319) (lf 33353319))) (node (node (lf 5155429569463331854) (lf 30115938350) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16545327) (lf 17482160576540) (lf 16545327) (lf 16545327)) (node (lf 24422941) (lf 16797529073712) (lf 24422941) (lf 24422941)) (node (lf 6885977045520137278) (lf 12116920650788) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 51718789) (lf 210231) (lf 7330603762476070) (lf 51718789)) (node (lf 8199099917) (lf 14038120550416) (lf 8199099917) (lf 8199099917)) (node (lf 31327621829) (lf 8879266707043372) (lf 31327621829) (lf 31327621829)) (node (lf 12673603213496360) (lf 9018624975064072) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 4866635141830415366) (lf 199021) (lf 8386136275182640) (lf 4866635141830415366)) (node (lf 5516420955041973266) (lf 6344065068055576) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 13040392721) (lf 8954175232211020) (lf 13040392721) (lf 13040392721)) (node (lf 62759601) (lf 34393311244) (lf 62759601) (lf 62759601))) (node (node (lf 28635900549) (lf 17343520503832) (lf 9023167708319806) (lf 28635900549)) (node (lf 25685227187) (lf 14591636559900) (lf 25685227187) (lf 25685227187)) (node (lf 102039) (lf 28369254436) (lf 102039) (lf 102039)) (node (lf 64344793) (lf 6626775655276558) (lf 64344793) (lf 64344793))) (node (node (lf 25442833) (lf 15419384053818) (lf 25442833) (lf 25442833)) (node (lf 17062190623) (lf 17475986542622) (lf 17062190623) (lf 17062190623)) (node (lf 114383) (lf 16247776925758) (lf 114383) (lf 114383)) (node (lf 67501821) (lf 16240641856548) (lf 67501821) (lf 67501821)))) (node (node (node (lf 5509489161) (lf 198981) (lf 8176265649489958) (lf 5509489161)) (node (lf 31856089771) (lf 6415944567515152) (lf 31856089771) (lf 31856089771)) (node (lf 53843595) (lf 12806265531438) (lf 53843595) (lf 53843595)) (node (lf 62248651) (lf 9019449608791048) (lf 62248651) (lf 62248651))) (node (node (lf 10876100109) (lf 215421) (lf 8598479459878960) (lf 10876100109)) (node (lf 15717393957) (lf 15413589072920) (lf 15717393957) (lf 15717393957)) (node (lf 30253882001) (lf 15349980363784) (lf 30253882001) (lf 30253882001)) (node (lf 17623922352304) (lf 16240641856524) (lf 17623922352304) (lf 17623922352304))) (node (node (lf 48049811) (lf 26894700572) (lf 48049811) (lf 48049811)) (node (lf 8809175004828826) (lf 13768073439260) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 111305) (lf 14525086070822) (lf 111305) (lf 111305)) (node (lf 66975467) (lf 13076581074964) (lf 66975467) (lf 66975467))) (node (node (lf 5263725831013024772) (lf 15421642156099) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 66111) (lf 7894102402167838) (lf 66111) (lf 66111)) (node (lf 118501) (lf 17623379935336) (lf 118501) (lf 118501)) (node (lf 200969) (lf 17616110380068) (lf 200969) (lf 200969))))) (node (node (node (node (lf 4650039322884967428) (lf 202021) (lf 17620136927268) (lf 4650039322884967428)) (node (lf 14105727527) (lf 8876926486720528) (lf 14105727527) (lf 14105727527)) (node (lf 28642216581) (lf 15417615608872) (lf 28642216581) (lf 28642216581)) (node (lf 28625477) (lf 5850382196022280) (lf 28625477) (lf 28625477))) (node (node (lf 13764334260868) (lf 211285) (lf 8597104265027626) (lf 13764334260868)) (node (lf 6319525391) (lf 7473125005498384) (lf 6319525391) (lf 6319525391)) (node (lf 16245767640260) (lf 7895479744502836) (lf 16245767640260) (lf 16245767640260)) (node (lf 62245549) (lf 8389841758244872) (lf 62245549) (lf 62245549))) (node (node (lf 23660403848) (lf 15415078076432) (lf 8176267260102706) (lf 23660403848)) (node (lf 10911423350197270) (lf 12528165338140) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 32941386437) (lf 28371355660) (lf 32941386437) (lf 32941386437)) (node (lf 34021435093) (lf 16243057784844) (lf 34021435093) (lf 34021435093))) (node (node (lf 49102491) (lf 42753064) (lf 49102491) (lf 49102491)) (node (lf 5696916990821685276) (lf 17342305170460) (lf 5696916990821685276) (lf 5696916990821685276)) (node (lf 108187) (lf 16385210637354) (lf 108187) (lf 108187)) (node (lf 9024618900871388) (lf 6909076073117716) (lf 9024618900871388) (lf 9024618900871388)))) (node (node (node (lf 68101) (lf 220463) (lf 6626778876502054) (lf 68101)) (node (lf 16105367230114) (lf 10877015178256) (lf 16105367230114) (lf 16105367230114)) (node (lf 14114132549) (lf 14179318127660) (lf 14114132549) (lf 14114132549)) (node (lf 64869095) (lf 16236078450696) (lf 64869095) (lf 64869095))) (node (node (lf 4830534739116168196) (lf 218465) (lf 8177090820087850) (lf 4830534739116168196)) (node (lf 12869137) (lf 12389920552984) (lf 12869137) (lf 12869137)) (node (lf 8389164252632206) (lf 8952248670928954) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 66969319) (lf 17612083832844) (lf 66969319) (lf 66969319))) (node (node (lf 11415071237) (lf 12528862129176) (lf 8317830725410876) (lf 11415071237)) (node (lf 93877) (lf 27669319708) (lf 93877) (lf 93877)) (node (lf 111315) (lf 29969369108) (lf 111315) (lf 111315)) (node (lf 126695) (lf 17623358165004) (lf 126695) (lf 126695))) (node (node (lf 15281266961550) (lf 15417364758580) (lf 15281266961550) (lf 15281266961550)) (node (lf 16543263) (lf 17482429013020) (lf 16543263) (lf 16543263)) (node (lf 59095765) (lf 15971285258290) (lf 59095765) (lf 59095765)) (node (lf 34291441343) (lf 14315952294948) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 10231303) (lf 210235) (lf 6697972254930982) (lf 10231303)) (node (lf 6588484109) (lf 17474107494416) (lf 6588484109) (lf 6588484109)) (node (lf 31325522569) (lf 7473128763594796) (lf 31325522569) (lf 31325522569)) (node (lf 61198025) (lf 7330049980126216) (lf 61198025) (lf 61198025))) (node (node (lf 27821153927) (lf 197999) (lf 6909079831214128) (lf 27821153927)) (node (lf 32664022707) (lf 7892177451498520) (lf 32664022707) (lf 32664022707)) (node (lf 28105874121) (lf 8952252160589908) (lf 28105874121) (lf 28105874121)) (node (lf 67492561) (lf 15965226028044) (lf 67492561) (lf 67492561))) (node (node (lf 7471476828873860) (lf 42749980) (lf 8389851421921360) (lf 7471476828873860)) (node (lf 25416263339) (lf 24172846108) (lf 25416263339) (lf 25416263339)) (node (lf 23374409) (lf 28371355684) (lf 23374409) (lf 23374409)) (node (lf 131801) (lf 6909075267811342) (lf 131801) (lf 131801))) (node (node (lf 49681) (lf 14183106911304) (lf 49681) (lf 49681)) (node (lf 34275683999) (lf 12390725868574) (lf 34275683999) (lf 34275683999)) (node (lf 33866321) (lf 17620555857982) (lf 33866321) (lf 33866321)) (node (lf 67501793) (lf 13080339177508) (lf 67501793) (lf 67501793)))) (node (node (node (lf 4757210232804084740) (lf 209221) (lf 8317827772620838) (lf 4757210232804084740)) (node (lf 16243075668650) (lf 7471475738044432) (lf 16243075668650) (lf 16243075668650)) (node (lf 105037) (lf 17479744648238) (lf 105037) (lf 105037)) (node (lf 62772907) (lf 8175711867140104) (lf 62772907) (lf 62772907))) (node (node (lf 12853775) (lf 213375) (lf 8599304093605936) (lf 12853775)) (node (lf 15719492117) (lf 6556820569615384) (lf 15719492117) (lf 15719492117)) (node (lf 54891153) (lf 15971274248200) (lf 54891153) (lf 54891153)) (node (lf 64349875) (lf 12942899699724) (lf 64349875) (lf 64349875))) (node (node (lf 6414433838244998) (lf 27691621404) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16021045) (lf 15417347172380) (lf 16021045) (lf 16021045)) (node (lf 63069) (lf 15972892725286) (lf 63069) (lf 63069)) (node (lf 8954181570909370) (lf 6203876797598740) (lf 8954181570909370) (lf 8954181570909370))) (node (node (lf 7394316839) (lf 17484854656096) (lf 7394316839) (lf 7394316839)) (node (lf 35395) (lf 7895889108576286) (lf 35395) (lf 35395)) (node (lf 117411) (lf 17624185241710) (lf 117411) (lf 117411)) (node (lf 199949) (lf 15968178829348) (lf 199949) (lf 199949))))) (node (node (node (node (lf 83589) (lf 197927) (lf 16386939738148) (lf 83589)) (node (lf 14103628297) (lf 11839088900112) (lf 14103628297) (lf 14103628297)) (node (lf 8036082504795268) (lf 14183076237352) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 26511909) (lf 8383657005292552) (lf 26511909) (lf 26511909))) (node (node (lf 19667467) (lf 218453) (lf 9019454172193834) (lf 19667467)) (node (lf 14910510607) (lf 7473262444452880) (lf 14910510607) (lf 14910510607)) (node (lf 14919441935) (lf 7894105623393334) (lf 14919441935) (lf 14919441935)) (node (lf 31869737645) (lf 9023435338471432) (lf 31869737645) (lf 31869737645))) (node (node (lf 14317311564936) (lf 17480957361168) (lf 8600953629495346) (lf 14317311564936)) (node (lf 50163379) (lf 14177439071260) (lf 50163379) (lf 50163379)) (node (lf 8600134121530564) (lf 31730751500) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 64342741) (lf 16243326221324) (lf 64342741) (lf 64342741))) (node (node (lf 3899402765) (lf 15416291016748) (lf 3899402765) (lf 3899402765)) (node (lf 34006723245) (lf 14595394670620) (lf 34006723245) (lf 34006723245)) (node (lf 8811378329097370) (lf 15348380230704) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 8918858818762940) (lf 9020138414176276) (lf 8918858818762940) (lf 8918858818762940)))) (node (node (node (lf 5511685) (lf 197939) (lf 8174891259944998) (lf 5511685)) (node (lf 88621) (lf 6414432739015696) (lf 88621) (lf 88621)) (node (lf 5912387943877872708) (lf 17477865593900) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62770855) (lf 6274243931687944) (lf 62770855) (lf 62770855))) (node (node (lf 4830535840239196676) (lf 200035) (lf 9023165023965226) (lf 4830535840239196676)) (node (lf 12866065) (lf 14039194286104) (lf 12866065) (lf 12866065)) (node (lf 10892384841) (lf 8950876160432200) (lf 10892384841) (lf 10892384841)) (node (lf 62773993) (lf 23903881228) (lf 62773993) (lf 62773993))) (node (node (lf 4974933053048890372) (lf 13765812719640) (lf 8389848737566780) (lf 4974933053048890372)) (node (lf 95803) (lf 34124353564) (lf 95803) (lf 95803)) (node (lf 111255) (lf 15349983509524) (lf 111255) (lf 111255)) (node (lf 66973415) (lf 12938336290830) (lf 66973415) (lf 66973415))) (node (node (lf 25443869) (lf 14182432414774) (lf 25443869) (lf 25443869)) (node (lf 33324575) (lf 17347405463580) (lf 33324575) (lf 33324575)) (node (lf 66435797) (lf 15349993995324) (lf 66435797) (lf 66435797)) (node (lf 9024755801373886) (lf 17614499761188) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 52236935) (lf 203069) (lf 8316453383075878) (lf 52236935)) (node (lf 14642600461) (lf 7893138450438160) (lf 14642600461) (lf 14642600461)) (node (lf 7614145052117128) (lf 8880641096588332) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 119497) (lf 6697143594672136) (lf 119497) (lf 119497))) (node (node (lf 14175577117830) (lf 218023) (lf 8386823469955120) (lf 14175577117830)) (node (lf 8527149196461202) (lf 6415395885439000) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 28105872017) (lf 28355598344) (lf 28105872017) (lf 28105872017)) (node (lf 67490481) (lf 17614499761164) (lf 67490481) (lf 67490481))) (node (node (lf 14429715) (lf 51141660) (lf 9023582441102416) (lf 14429715)) (node (lf 25684698779) (lf 27400363036) (lf 25684698779) (lf 25684698779)) (node (lf 23368217) (lf 31197024292) (lf 23368217) (lf 23368217)) (node (lf 33356411) (lf 8386818906552334) (lf 33356411) (lf 33356411))) (node (node (lf 26147) (lf 15420594372684) (lf 26147) (lf 26147)) (node (lf 34141467806) (lf 17475986545694) (lf 34141467806) (lf 34141467806)) (node (lf 17622443342040) (lf 16246167885892) (lf 17622443342040) (lf 17622443342040)) (node (lf 131809) (lf 16241447165988) (lf 131809) (lf 131809)))) (node (node (node (lf 4758337233298133508) (lf 211277) (lf 8600952018882598) (lf 4758337233298133508)) (node (lf 31724757165) (lf 6556819495873552) (lf 31724757165) (lf 31724757165)) (node (lf 14651005453) (lf 15420568410158) (lf 14651005453) (lf 14651005453)) (node (lf 121453) (lf 9020136803563528) (lf 121453) (lf 121453))) (node (node (lf 10876099081) (lf 221567) (lf 9023165829271600) (lf 10876099081)) (node (lf 10844766129637396) (lf 7894101596861464) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 43603) (lf 17622152314888) (lf 43603) (lf 43603)) (node (lf 125557) (lf 16241447165964) (lf 125557) (lf 125557))) (node (node (lf 40185493) (lf 28505319452) (lf 40185493) (lf 40185493)) (node (lf 8202775069) (lf 13768341875740) (lf 8202775069) (lf 8202775069)) (node (lf 63003) (lf 14523476500522) (lf 63003) (lf 63003)) (node (lf 17346910781) (lf 6626364143719444) (lf 17346910781) (lf 17346910781))) (node (node (lf 5299825134215644166) (lf 17488621141116) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 104131) (lf 12530044393512) (lf 104131) (lf 104131)) (node (lf 124651) (lf 9776422983688) (lf 124651) (lf 124651)) (node (lf 200975) (lf 17617452562468) (lf 200975) (lf 200975))))) (node (node (node (node (lf 83591) (lf 197931) (lf 6274522836128806) (lf 83591)) (node (lf 5370334616419582986) (lf 12801165244432) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 20746823) (lf 15420836846632) (lf 20746823) (lf 20746823)) (node (lf 64346853) (lf 9017388024473608) (lf 64346853) (lf 64346853))) (node (node (lf 44906123) (lf 210267) (lf 8175716430542890) (lf 44906123)) (node (lf 5442533085787212814) (lf 8881049655355408) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 6020685853485730830) (lf 7895342573983798) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17074804303) (lf 12251138890764) (lf 17074804303) (lf 17074804303))) (node (node (lf 47000211) (lf 26212317208) (lf 8316593774820412) (lf 47000211)) (node (lf 50163367) (lf 17475986537500) (lf 50163367) (lf 50163367)) (node (lf 45639) (lf 14522663851022) (lf 45639) (lf 45639)) (node (lf 34021427893) (lf 16793889441804) (lf 34021427893) (lf 34021427893))) (node (node (lf 8194894349) (lf 26220194862) (lf 8194894349) (lf 8194894349)) (node (lf 33872508076) (lf 14183613110300) (lf 33872508076) (lf 33872508076)) (node (lf 32817757) (lf 15971284734000) (lf 32817757) (lf 32817757)) (node (lf 6886012574028586078) (lf 9020688169994260) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 18098693) (lf 211253) (lf 9019316196368422) (lf 18098693)) (node (lf 14642600491) (lf 8947707548285968) (lf 14642600491) (lf 14642600491)) (node (lf 27030030985) (lf 8949223134881836) (lf 27030030985) (lf 27030030985)) (node (lf 119401) (lf 8174200038640648) (lf 119401) (lf 119401))) (node (node (lf 10615529999) (lf 201065) (lf 6697286402335792) (lf 10615529999)) (node (lf 91699) (lf 17337741752344) (lf 91699) (lf 91699)) (node (lf 10892382737) (lf 7895482965728332) (lf 10892382737) (lf 10892382737)) (node (lf 62771921) (lf 31165794316) (lf 62771921) (lf 62771921))) (node (node (lf 28635900563) (lf 14594741413912) (lf 9023579756747836) (lf 28635900563)) (node (lf 5658706694147429402) (lf 12804923349020) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 114375) (lf 29975139364) (lf 114375) (lf 114375)) (node (lf 126709) (lf 6626088460504078) (lf 126709) (lf 126709))) (node (node (lf 49695) (lf 17343528368182) (lf 49695) (lf 49695)) (node (lf 17062196783) (lf 21218480158) (lf 17062196783) (lf 17062196783)) (node (lf 48719) (lf 16247776401468) (lf 48719) (lf 48719)) (node (lf 33881725) (lf 13079533868068) (lf 33881725) (lf 33881725)))) (node (node (node (lf 43855495) (lf 217409) (lf 6909215927991334) (lf 43855495)) (node (lf 14645746189) (lf 14587878464528) (lf 14645746189) (lf 14645746189)) (node (lf 8177645701662856) (lf 8881878047178796) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 29152843) (lf 8597099701624840) (lf 29152843) (lf 29152843))) (node (node (lf 74257) (lf 199555) (lf 8316592164207664) (lf 74257)) (node (lf 8201201189) (lf 8878301950007320) (lf 8201201189) (lf 8201201189)) (node (lf 30253882057) (lf 14523467587592) (lf 30253882057) (lf 30253882057)) (node (lf 17624191848624) (lf 13079533868044) (lf 17624191848624) (lf 17624191848624))) (node (node (lf 41759383) (lf 26220194844) (lf 9023585662327912) (lf 41759383)) (node (lf 33737762475) (lf 33855396892) (lf 33737762475) (lf 33737762475)) (node (lf 56994457) (lf 34415116324) (lf 56994457) (lf 56994457)) (node (lf 66451187) (lf 8389842563551246) (lf 66451187) (lf 66451187))) (node (node (lf 7125357093) (lf 15420862808142) (lf 7125357093) (lf 7125357093)) (node (lf 32317) (lf 6556821374921758) (lf 32317) (lf 32317)) (node (lf 54885) (lf 17620560576592) (lf 54885) (lf 54885)) (node (lf 206083) (lf 12943168136228) (lf 206083) (lf 206083)))) (node (node (node (lf 27015844485) (lf 213327) (lf 8601364335746086) (lf 27015844485)) (node (lf 14911036971) (lf 7471888054907920) (lf 14911036971) (lf 14911036971)) (node (lf 5984586550283113484) (lf 17484844941358) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 12814616116631596) (lf 7331836686534664) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 12853769) (lf 19344930832) (lf 6697973865543730) (lf 12853769)) (node (lf 32932981427) (lf 7895475986406424) (lf 32932981427) (lf 32932981427)) (node (lf 108179) (lf 28364526604) (lf 108179) (lf 108179)) (node (lf 16807938645) (lf 13080607613964) (lf 16807938645) (lf 16807938645))) (node (node (lf 56963721) (lf 30115938332) (lf 56963721) (lf 56963721)) (node (lf 16017965) (lf 15417615608860) (lf 16017965) (lf 16017965)) (node (lf 113355) (lf 14525355555882) (lf 113355) (lf 113355)) (node (lf 6849983639568037948) (lf 6908251439390740) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 30917873314) (lf 10464699887632) (lf 30917873314) (lf 30917873314)) (node (lf 5840189336398889988) (lf 17477865592872) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124579) (lf 12250333583368) (lf 124579) (lf 124579)) (node (lf 205077) (lf 16243326221348) (lf 205077) (lf 205077)))))) (node (node (node (node (node (lf 5639) (lf 218399) (lf 16793889441828) (lf 5639)) (node (lf 5513169417) (lf 7258445358575632) (lf 5513169417) (lf 5513169417)) (node (lf 30791799493) (lf 33855396904) (lf 30791799493) (lf 30791799493)) (node (lf 27576901) (lf 16236078438408) (lf 27576901) (lf 27576901))) (node (node (lf 13763258682500) (lf 201041) (lf 7330466860392490) (lf 13763258682500)) (node (lf 14914708015) (lf 8880225021628432) (lf 14914708015) (lf 14914708015)) (node (lf 31867640517) (lf 8879267780785204) (lf 31867640517) (lf 31867640517)) (node (lf 31871310509) (lf 8599298724896776) (lf 31871310509) (lf 31871310509))) (node (node (lf 28089589385) (lf 13425300239376) (lf 8175854943239218) (lf 28089589385)) (node (lf 16792832795796) (lf 11840967949340) (lf 16792832795796) (lf 16792832795796)) (node (lf 6128138514200037396) (lf 29979867148) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66448115) (lf 13494268229644) (lf 66448115) (lf 66448115))) (node (node (lf 15480339) (lf 14182426123294) (lf 15480339) (lf 15480339)) (node (lf 32799261) (lf 14181197181980) (lf 32799261) (lf 32799261)) (node (lf 114331) (lf 16246161070122) (lf 114331) (lf 114331)) (node (lf 34560391869) (lf 6697282644239380) (lf 34560391869) (lf 34560391869)))) (node (node (node (lf 83603) (lf 215343) (lf 8596691411293222) (lf 83603)) (node (lf 31590275755) (lf 15412515321872) (lf 31590275755) (lf 31590275755)) (node (lf 54365831) (lf 12392604916780) (lf 54365831) (lf 54365831)) (node (lf 27577895) (lf 13074970462216) (lf 27577895) (lf 27577895))) (node (node (lf 10346570253) (lf 213345) (lf 8316591358901290) (lf 10346570253)) (node (lf 12869165) (lf 20411594776) (lf 12869165) (lf 12869165)) (node (lf 32132402831) (lf 8880230658773050) (lf 32132402831) (lf 32132402831)) (node (lf 12885122300288046) (lf 11427307333644) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 11415071251) (lf 21917359128) (lf 8387374836385852) (lf 11415071251)) (node (lf 33201942183) (lf 24979722268) (lf 33201942183) (lf 33201942183)) (node (lf 36375) (lf 16385203297294) (lf 36375) (lf 36375)) (node (lf 33353271) (lf 16248963387404) (lf 33353271) (lf 33353271))) (node (node (lf 15277104901262) (lf 33865660462) (lf 15277104901262) (lf 15277104901262)) (node (lf 16545311) (lf 14596199980060) (lf 16545311) (lf 16545311)) (node (lf 32815693) (lf 17622162800688) (lf 32815693) (lf 32815693)) (node (lf 34560931567) (lf 12941557517348) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 26345541765) (lf 213303) (lf 8175028698899494) (lf 26345541765)) (node (lf 14645746219) (lf 14175560028176) (lf 14645746219) (lf 14645746219)) (node (lf 28104297097) (lf 7191378906877996) (lf 28104297097) (lf 28104297097)) (node (lf 24753131261992) (lf 6204150064894984) (lf 24753131261992) (lf 24753131261992))) (node (node (lf 21378702987) (lf 203117) (lf 8597242509288496) (lf 21378702987)) (node (lf 25146780339) (lf 7047752515075096) (lf 25146780339) (lf 25146780339)) (node (lf 13040390673) (lf 7895895551027278) (lf 13040390673) (lf 13040390673)) (node (lf 67492585) (lf 12116920650764) (lf 67492585) (lf 67492585))) (node (node (lf 12389946041476) (lf 17480959458328) (lf 9021519246172228) (lf 12389946041476)) (node (lf 25685227179) (lf 15416273426460) (lf 25685227179) (lf 25685227179)) (node (lf 126615) (lf 29979867172) (lf 126615) (lf 126615)) (node (lf 125673) (lf 9019312975142926) (lf 125673) (lf 125673))) (node (node (lf 49693) (lf 17342315427898) (lf 49693) (lf 49693)) (node (lf 25684700831) (lf 6556134180149278) (lf 25684700831) (lf 25684700831)) (node (lf 130783) (lf 16383605267518) (lf 130783) (lf 130783)) (node (lf 34560932577) (lf 17615036634148) (lf 34560932577) (lf 34560932577)))) (node (node (node (lf 9804456457) (lf 200005) (lf 8598478117701670) (lf 9804456457)) (node (lf 31859235499) (lf 7049263269832720) (lf 31859235499) (lf 31859235499)) (node (lf 61710027) (lf 15417615608878) (lf 61710027) (lf 61710027)) (node (lf 62248619) (lf 6697968228399112) (lf 62248619) (lf 62248619))) (node (node (lf 4464137) (lf 219517) (lf 9020691928090672) (lf 4464137)) (node (lf 15717393941) (lf 17337741761560) (lf 15717393941) (lf 15717393941)) (node (lf 54893201) (lf 14526151952392) (lf 54893201) (lf 54893201)) (node (lf 124531) (lf 16790399767564) (lf 124531) (lf 124531))) (node (node (lf 41758343) (lf 27423184924) (lf 41758343) (lf 41758343)) (node (lf 8809037429298330) (lf 14042952394780) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 56988313) (lf 15349719791654) (lf 56988313) (lf 56988313)) (node (lf 66975419) (lf 13488899508244) (lf 66975419) (lf 66975419))) (node (node (lf 5263726380768838660) (lf 15421668114516) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 66109) (lf 8949633572697118) (lf 66109) (lf 66109)) (node (lf 120549) (lf 17623383081064) (lf 120549) (lf 120549)) (node (lf 206089) (lf 13081949796388) (lf 206089) (lf 206089))))) (node (node (node (node (lf 69253) (lf 204069) (lf 16248963387428) (lf 69253)) (node (lf 14103629321) (lf 8947295231422480) (lf 14103629321) (lf 14103629321)) (node (lf 30789700229) (lf 17479207775272) (lf 30789700229) (lf 30789700229)) (node (lf 28625445) (lf 6202225919532040) (lf 28625445) (lf 28625445))) (node (node (lf 71179) (lf 212309) (lf 9019316733239338) (lf 71179)) (node (lf 14910510631) (lf 7895337473710096) (lf 14910510631) (lf 14910510631)) (node (lf 16247379040970) (lf 7895892061366324) (lf 16247379040970) (lf 16247379040970)) (node (lf 66443981) (lf 8600947992350728) (lf 66443981) (lf 66443981))) (node (node (lf 27955371144) (lf 15412515341840) (lf 8177091893829682) (lf 27955371144)) (node (lf 10915272581735462) (lf 12803044293660) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 29718055573) (lf 28374507532) (lf 29718055573) (lf 29718055573)) (node (lf 66448101) (lf 16380497262604) (lf 66448101) (lf 66448101))) (node (node (lf 49100435) (lf 30107549736) (lf 49100435) (lf 49100435)) (node (lf 25416264365) (lf 17479744648220) (lf 25416264365) (lf 25416264365)) (node (lf 128715) (lf 16795916888106) (lf 128715) (lf 128715)) (node (lf 9024618900871356) (lf 8175713477752852) (lf 9024618900871356) (lf 9024618900871356)))) (node (node (node (lf 3412485) (lf 198961) (lf 6697147621204006) (lf 3412485)) (node (lf 16103487915146) (lf 6062589015505936) (lf 16103487915146) (lf 16103487915146)) (node (lf 10890807817) (lf 14591636560940) (lf 10890807817) (lf 10890807817)) (node (lf 61198023) (lf 16373517928456) (lf 61198023) (lf 61198023))) (node (node (lf 4830535838627795972) (lf 220075) (lf 9021515756511274) (lf 4830535838627795972)) (node (lf 12868137) (lf 12527360030744) (lf 12868137) (lf 12868137)) (node (lf 8389164252630158) (lf 7473132521691208) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 62770895) (lf 22290122764) (lf 62770895) (lf 62770895))) (node (node (lf 11422413333) (lf 13424765463576) (lf 8388199470112828) (lf 11422413333)) (node (lf 93849) (lf 28476198940) (lf 93849) (lf 93849)) (node (lf 114393) (lf 14522665423892) (lf 114393) (lf 114393)) (node (lf 126647) (lf 16386939738124) (lf 126647) (lf 126647))) (node (node (lf 7824008685366414) (lf 15417347180084) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 33324599) (lf 15421642156060) (lf 33324599) (lf 33324599)) (node (lf 59095757) (lf 15972895871026) (lf 59095757) (lf 59095757)) (node (lf 9024756340350174) (lf 15965226028068) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 37556871) (lf 212283) (lf 6909078489036838) (lf 37556871)) (node (lf 14642600485) (lf 11839089432592) (lf 14642600485) (lf 14642600485)) (node (lf 31329723081) (lf 7895341231806508) (lf 31329723081) (lf 31329723081)) (node (lf 61198025) (lf 8385581150655496) (lf 61198025) (lf 61198025))) (node (node (lf 27824824975) (lf 201071) (lf 7331292299425840) (lf 27824824975)) (node (lf 32664020627) (lf 11840162648088) (lf 32664020627) (lf 32664020627)) (node (lf 54894285) (lf 8954176305952852) (lf 54894285) (lf 54894285)) (node (lf 67492529) (lf 16240104983564) (lf 67492529) (lf 67492529))) (node (node (lf 14592727393412) (lf 23128201244) (lf 8600957656027216) (lf 14592727393412)) (node (lf 25416263323) (lf 24441805852) (lf 25416263323) (lf 25416263323)) (node (lf 23374361) (lf 28374507556) (lf 23374361) (lf 23374361)) (node (lf 119513) (lf 7331287736023054) (lf 119513) (lf 119513))) (node (node (lf 18979) (lf 14595423774792) (lf 18979) (lf 18979)) (node (lf 25684438174) (lf 12528165346334) (lf 25684438174) (lf 25684438174)) (node (lf 6345578553394901072) (lf 17622166470718) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 131837) (lf 13492657610788) (lf 131837) (lf 131837)))) (node (node (node (lf 4758336132710927364) (lf 211273) (lf 8599302751428646) (lf 4758336132710927364)) (node (lf 31721609898) (lf 7893688206256144) (lf 31721609898) (lf 31721609898)) (node (lf 14649955853) (lf 14183076237358) (lf 14649955853) (lf 14649955853)) (node (lf 65918635) (lf 8316449356544008) (lf 65918635) (lf 65918635))) (node (node (lf 10884489743) (lf 215423) (lf 8319478382252080) (lf 10884489743)) (node (lf 15717386773) (lf 7893826718952472) (lf 15717386773) (lf 15717386773)) (node (lf 59089553) (lf 15972884860936) (lf 59089553) (lf 59089553)) (node (lf 64874163) (lf 13080339177484) (lf 64874163) (lf 64874163))) (node (node (lf 78361) (lf 27669333532) (lf 78361) (lf 78361)) (node (lf 16021037) (lf 17341499861020) (lf 16021037) (lf 16021037)) (node (lf 63059) (lf 16247770634278) (lf 63059) (lf 63059)) (node (lf 129661) (lf 6626089265810452) (lf 129661) (lf 129661))) (node (node (lf 13838864935) (lf 17484844941379) (lf 13838864935) (lf 13838864935)) (node (lf 36419) (lf 8881876168130590) (lf 36419) (lf 36419)) (node (lf 120551) (lf 17624188387438) (lf 120551) (lf 120551)) (node (lf 203021) (lf 16243057784868) (lf 203021) (lf 203021))))) (node (node (node (node (lf 99973) (lf 200999) (lf 17623895037988) (lf 99973)) (node (lf 14105727497) (lf 19339425808) (lf 14105727497) (lf 14105727497)) (node (lf 8036632260609156) (lf 15420031537192) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62247653) (lf 9016975707610120) (lf 62247653) (lf 62247653))) (node (node (lf 11279883) (lf 221525) (lf 6697972791801898) (lf 11279883)) (node (lf 14914706983) (lf 8880637338491920) (lf 14914706983) (lf 14914706983)) (node (lf 6020685853485732934) (lf 8949636793922614) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34019318445) (lf 9023985094289416) (lf 34019318445) (lf 34019318445))) (node (node (lf 27963499144) (lf 20410284056) (lf 9023166097707058) (lf 27963499144)) (node (lf 48064167) (lf 14589757504540) (lf 48064167) (lf 48064167)) (node (lf 7755433910044820) (lf 31733897228) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 64342709) (lf 17617720998924) (lf 64342709) (lf 64342709))) (node (node (lf 7612941) (lf 15419380383788) (lf 7612941) (lf 7612941)) (node (lf 25416001708) (lf 15420031537180) (lf 25416001708) (lf 25416001708)) (node (lf 113245) (lf 14525088692272) (lf 113245) (lf 113245)) (node (lf 9024618093459644) (lf 8175850916707348) (lf 9024618093459644) (lf 9024618093459644)))) (node (node (node (lf 9705989) (lf 202035) (lf 8315628749348902) (lf 9705989)) (node (lf 6588487205) (lf 7469963909544976) (lf 6588487205) (lf 6588487205)) (node (lf 5911824443228325896) (lf 6556685815015468) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64868007) (lf 6626087655197704) (lf 64868007) (lf 64868007))) (node (node (lf 73231) (lf 207203) (lf 9023439901874218) (lf 73231)) (node (lf 10699422554935312) (lf 14176633763864) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 13040393805) (lf 8881881805275208) (lf 13040393805) (lf 13040393805)) (node (lf 67493613) (lf 25248679948) (lf 67493613) (lf 67493613))) (node (node (lf 4974933053049678340) (lf 14044985595928) (lf 9023167439884348) (lf 4974933053049678340)) (node (lf 8471737907) (lf 23097530396) (lf 8471737907) (lf 8471737907)) (node (lf 108231) (lf 17622155460628) (lf 108231) (lf 108231)) (node (lf 66973367) (lf 16236883757070) (lf 66973367) (lf 66973367))) (node (node (lf 15897) (lf 15417633194038) (lf 15897) (lf 15897)) (node (lf 8471211567) (lf 17484844941340) (lf 8471211567) (lf 8471211567)) (node (lf 66435789) (lf 15971287879740) (lf 66435789) (lf 66435789)) (node (lf 8989227831901374) (lf 12117457523748) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 39657095) (lf 209815) (lf 8386822127777830) (lf 39657095)) (node (lf 8199096845) (lf 8878300876265488) (lf 8199096845) (lf 8199096845)) (node (lf 8177095005538440) (lf 8951009841290284) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 120427) (lf 7330462296989704) (lf 120427) (lf 120427))) (node (node (lf 14177456430730) (lf 205173) (lf 8597929704060976) (lf 14177456430730)) (node (lf 8527424074368146) (lf 6556133374842904) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 59089615) (lf 28355610632) (lf 59089615) (lf 59089615)) (node (lf 61186737) (lf 12117457523724) (lf 61186737) (lf 61186737))) (node (node (lf 14433815) (lf 24201947164) (lf 9023994757965904) (lf 14433815)) (node (lf 25684694683) (lf 27669322780) (lf 25684694683) (lf 25684694683)) (node (lf 59093717) (lf 31730751524) (lf 59093717) (lf 59093717)) (node (lf 32831035) (lf 9020137608869902) (lf 32831035) (lf 32831035))) (node (node (lf 85667) (lf 17344739735628) (lf 85667) (lf 85667)) (node (lf 34141465758) (lf 6556683935967262) (lf 34141465758) (lf 34141465758)) (node (lf 17622443342032) (lf 17620557430852) (lf 17622443342032) (lf 17622443342032)) (node (lf 199555) (lf 16378886643748) (lf 199555) (lf 199555)))) (node (node (node (lf 20573393543) (lf 212301) (lf 9023164487094310) (lf 20573393543)) (node (lf 6589011495) (lf 7471613176998928) (lf 6589011495) (lf 6589011495)) (node (lf 14649952781) (lf 15420836846638) (lf 14649952781) (lf 14649952781)) (node (lf 16805844525) (lf 7331424369671176) (lf 16805844525) (lf 16805844525))) (node (node (lf 12853773) (lf 11221713563664) (lf 9023440707180592) (lf 12853773)) (node (lf 49638067) (lf 8879264022688792) (lf 49638067) (lf 49638067)) (node (lf 109267) (lf 55330828) (lf 109267) (lf 109267)) (node (lf 16807945813) (lf 16791205077004) (lf 16807945813) (lf 16807945813))) (node (node (lf 40185481) (lf 30089954844) (lf 40185481) (lf 40185481)) (node (lf 16793237045) (lf 14043220831260) (lf 16793237045) (lf 16793237045)) (node (lf 6237280849675981850) (lf 15348110221354) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 16807942717) (lf 6274932737073172) (lf 16807942717) (lf 16807942717))) (node (node (lf 5299825683971458054) (lf 10464695169040) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 100933) (lf 14591636559912) (lf 100933) (lf 100933)) (node (lf 120515) (lf 18263054344) (lf 120515) (lf 120515)) (node (lf 203023) (lf 13494536666148) (lf 203023) (lf 203023))))) (node (node (node (node (lf 99975) (lf 199979) (lf 6626366559638566) (lf 99975)) (node (lf 5372024291182269986) (lf 13763241588752) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 54366919) (lf 15421642156072) (lf 54366919) (lf 54366919)) (node (lf 62245573) (lf 11425696729096) (lf 62245573) (lf 62245573))) (node (node (lf 53302923) (lf 212315) (lf 8316453919946794) (lf 53302923)) (node (lf 5444222897855681550) (lf 8951418400057360) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 6020685853350202382) (lf 7895480012938294) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 17074804271) (lf 12938336279564) (lf 17074804271) (lf 17074804271))) (node (node (lf 47001235) (lf 11222520970264) (lf 9020281221839932) (lf 47001235)) (node (lf 50163351) (lf 23097004060) (lf 50163351) (lf 50163351)) (node (lf 61017) (lf 15347297571854) (lf 61017) (lf 61017)) (node (lf 8883330578753716) (lf 17618526308364) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 5119330265992800268) (lf 26894700590) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 33872505004) (lf 14595931543580) (lf 33872505004) (lf 33872505004)) (node (lf 25475613) (lf 15972895346736) (lf 25475613) (lf 25475613)) (node (lf 6886012574028577854) (lf 9023162071175188) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 18106885) (lf 214325) (lf 6626916315456550) (lf 18106885)) (node (lf 8199099941) (lf 11839088906256) (lf 8199099941) (lf 8199099941)) (node (lf 31327621831) (lf 7893829403307052) (lf 31327621831) (lf 31327621831)) (node (lf 24753131276360) (lf 8314937528044552) (lf 24753131276360) (lf 24753131276360))) (node (node (lf 10615528971) (lf 202089) (lf 6908392636441648) (lf 10615528971)) (node (lf 7933291059) (lf 17475181230104) (lf 7933291059) (lf 7933291059)) (node (lf 13040393745) (lf 7895895282591820) (lf 13040393745) (lf 13040393745)) (node (lf 62771889) (lf 31703713804) (lf 62771889) (lf 62771889))) (node (node (lf 24333593221) (lf 15415080173592) (lf 9023992073611324) (lf 24333593221)) (node (lf 5660817894048293930) (lf 13766999693340) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 126687) (lf 28366102564) (lf 126687) (lf 126687)) (node (lf 131831) (lf 8314938333350926) (lf 131831) (lf 131831))) (node (node (lf 14873) (lf 17480967322678) (lf 14873) (lf 14873)) (node (lf 8470158879) (lf 12528165343262) (lf 8470158879) (lf 8470158879)) (node (lf 65119) (lf 17620555333692) (lf 65119) (lf 65119)) (node (lf 33881697) (lf 13491852301348) (lf 33881697) (lf 33881697)))) (node (node (node (lf 52252295) (lf 219457) (lf 8175853332626470) (lf 52252295)) (node (lf 5406433919755634700) (lf 15412515331088) (lf 5406433919755634700) (lf 5406433919755634700)) (node (lf 20748875) (lf 8952246791880748) (lf 20748875) (lf 20748875)) (node (lf 29152811) (lf 9019312169836552) (lf 29152811) (lf 29152811))) (node (node (lf 2285640201) (lf 201607) (lf 8598067143015472) (lf 2285640201)) (node (lf 8201201173) (lf 8948670694709272) (lf 8201201173) (lf 8201201173)) (node (lf 54893257) (lf 15348101308424) (lf 54893257) (lf 54893257)) (node (lf 16386971771056) (lf 13491852301324) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 40185479) (lf 25007256604) (lf 9023997979191400) (lf 40185479)) (node (lf 6697975103968410) (lf 34124356636) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 59093705) (lf 34418262052) (lf 59093705) (lf 59093705)) (node (lf 66451179) (lf 12114504730644) (lf 66451179) (lf 66451179))) (node (node (lf 7124306437) (lf 17345008171086) (lf 7124306437) (lf 7124306437)) (node (lf 33848893) (lf 7190140077239326) (lf 33848893) (lf 33848893)) (node (lf 54887) (lf 16248993536104) (lf 54887) (lf 54887)) (node (lf 207763) (lf 13080607613988) (lf 207763) (lf 207763)))) (node (node (node (lf 27017941637) (lf 215375) (lf 9023989120821286) (lf 27017941637)) (node (lf 8468586023) (lf 7894100523119632) (lf 8468586023) (lf 8468586023)) (node (lf 28105348805) (lf 17488603052078) (lf 28105348805) (lf 28105348805)) (node (lf 6561611424266754092) (lf 8316999112361992) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 21242377) (lf 26210220048) (lf 7331292567861298) (lf 21242377)) (node (lf 32930883221) (lf 7895888303269912) (lf 32930883221) (lf 32930883221)) (node (lf 109141) (lf 29975139340) (lf 109141) (lf 109141)) (node (lf 16807930421) (lf 15966836646924) (lf 16807930421) (lf 16807930421))) (node (node (lf 14863981684872) (lf 33865660444) (lf 14863981684872) (lf 14863981684872)) (node (lf 16017949) (lf 17341768297500) (lf 16017949) (lf 16017949)) (node (lf 128733) (lf 15349989276714) (lf 128733) (lf 128733)) (node (lf 6849983638762731580) (lf 8315626333429780) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 30913938566) (lf 6414020422152208) (lf 30913938566) (lf 30913938566)) (node (lf 5840189336935760900) (lf 24172846120) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 8530729332999330) (lf 12937530972168) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 206101) (lf 16793084132388) (lf 206101) (lf 206101)))))) (node (node (node (node (node (lf 9739) (lf 198949) (lf 15970863194148) (lf 9739)) (node (lf 14103629349) (lf 7469551592681488) (lf 14103629349) (lf 14103629349)) (node (lf 28641168005) (lf 34124356648) (lf 28641168005) (lf 28641168005)) (node (lf 27576869) (lf 16785836349448) (lf 27576869) (lf 27576869))) (node (node (lf 13764332424324) (lf 206161) (lf 8174891796815914) (lf 13764332424324)) (node (lf 14911036943) (lf 8950593766330384) (lf 14911036943) (lf 14911036943)) (node (lf 8318658068976836) (lf 7473129837336628) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 66444005) (lf 9021511193108488) (lf 66444005) (lf 66444005))) (node (node (lf 28097979023) (lf 14044983498768) (lf 8598067411450930) (lf 28097979023)) (node (lf 93751) (lf 21218475036) (lf 93751) (lf 93751)) (node (lf 6128983214411523092) (lf 28369779724) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64349909) (lf 14318905096204) (lf 64349909) (lf 64349909))) (node (node (lf 41760403) (lf 15415081746462) (lf 41760403) (lf 41760403)) (node (lf 8201198109) (lf 14593515615260) (lf 8201198109) (lf 8201198109)) (node (lf 108235) (lf 16247771682858) (lf 108235) (lf 108235)) (node (lf 34021432029) (lf 8597238751192084) (lf 34021432029) (lf 34021432029)))) (node (node (node (lf 99987) (lf 216367) (lf 9018903879504934) (lf 99987)) (node (lf 31590274699) (lf 17336668010512) (lf 31590274699) (lf 31590274699)) (node (lf 8106588688450694) (lf 13766999694380) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29150759) (lf 14311925762056) (lf 29150759) (lf 29150759))) (node (node (lf 10346576397) (lf 215393) (lf 9020278805920810) (lf 10346576397)) (node (lf 12869161) (lf 11840162641944) (lf 12869161) (lf 12869161)) (node (lf 8389164252632262) (lf 7895892866672698) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 66969323) (lf 12114504722444) (lf 66969323) (lf 66969323))) (node (node (lf 11416119827) (lf 26212326424) (lf 9020693538703420) (lf 11416119827)) (node (lf 8668436843023510) (lf 26862440476) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 60951) (lf 17622153887758) (lf 60951) (lf 60951)) (node (lf 126707) (lf 16386402865164) (lf 126707) (lf 126707))) (node (node (lf 15281266963606) (lf 33874049070) (lf 15281266963606) (lf 15281266963606)) (node (lf 33324603) (lf 15420836846620) (lf 33324603) (lf 33324603)) (node (lf 24418845) (lf 14525089216562) (lf 24418845) (lf 24418845)) (node (lf 34560931519) (lf 13078996995108) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 3936775) (lf 214327) (lf 8386134933005350) (lf 3936775)) (node (lf 14641550861) (lf 15412515328016) (lf 14641550861) (lf 14641550861)) (node (lf 31329718981) (lf 8880228779724844) (lf 31329718981) (lf 31329718981)) (node (lf 24753130737704) (lf 6626362533106696) (lf 24753130737704) (lf 24753130737704))) (node (node (lf 27821153931) (lf 207213) (lf 9019454977500208) (lf 27821153931)) (node (lf 25146254995) (lf 7188490004479000) (lf 25146254995) (lf 25146254995)) (node (lf 11827525788405776) (lf 8881882610581582) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 62247633) (lf 12254360128524) (lf 62247633) (lf 62247633))) (node (node (lf 14588969297028) (lf 21918923804) (lf 8600956045414468) (lf 14588969297028)) (node (lf 25685227163) (lf 17340426115100) (lf 25685227163) (lf 25685227163)) (node (lf 8670640303869078) (lf 28369779748) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 125657) (lf 6626913094231054) (lf 125657) (lf 125657))) (node (node (lf 12817) (lf 17480968371258) (lf 12817) (lf 12817)) (node (lf 34275686071) (lf 7893140329486366) (lf 34275686071) (lf 34275686071)) (node (lf 114335) (lf 16385215880254) (lf 114335) (lf 114335)) (node (lf 131839) (lf 12255702310948) (lf 131839) (lf 131839)))) (node (node (node (lf 9808650761) (lf 202053) (lf 9020690585913382) (lf 9808650761)) (node (lf 31859237549) (lf 7190000759236624) (lf 31859237549) (lf 31859237549)) (node (lf 54367883) (lf 17479207775278) (lf 54367883) (lf 54367883)) (node (lf 65920747) (lf 6909074462504968) (lf 65920747) (lf 65920747))) (node (node (lf 6581132809) (lf 210303) (lf 8177091625394224) (lf 6581132809)) (node (lf 8201194005) (lf 6556683130660888) (lf 8201194005) (lf 8201194005)) (node (lf 59089609) (lf 14527762571272) (lf 59089609) (lf 59089609)) (node (lf 30729779) (lf 17615036634124) (lf 30729779) (lf 30729779))) (node (node (lf 48053911) (lf 27431573532) (lf 48053911) (lf 48053911)) (node (lf 8809174868251802) (lf 14180391872540) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 111257) (lf 15349988228134) (lf 111257) (lf 111257)) (node (lf 65922747) (lf 16787446974484) (lf 65922747) (lf 65922747))) (node (node (lf 5263726381305709572) (lf 17347415701600) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 66097) (lf 7895064474849310) (lf 66097) (lf 66097)) (node (lf 124645) (lf 17623916806252) (lf 124645) (lf 124645)) (node (lf 208137) (lf 13494268229668) (lf 208137) (lf 208137))))) (node (node (node (node (lf 71301) (lf 207141) (lf 16386402865188) (lf 71301)) (node (lf 6587435529) (lf 10877012555792) (lf 6587435529) (lf 6587435529)) (node (lf 8036632798268098) (lf 15418152481832) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 30722629) (lf 6624438387743752) (lf 30722629) (lf 30722629))) (node (node (lf 3938827) (lf 214357) (lf 6626916852327466) (lf 3938827)) (node (lf 8468059663) (lf 8880499899537424) (lf 8468059663) (lf 8468059663)) (node (lf 16247378252996) (lf 8881879120920628) (lf 16247378252996) (lf 16247378252996)) (node (lf 66443949) (lf 9023160460562440) (lf 66443949) (lf 66443949))) (node (node (lf 14317311564936) (lf 15419373043728) (lf 9021516830253106) (lf 14317311564936)) (node (lf 10915272581735446) (lf 13765120637980) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 32941386389) (lf 31193878540) (lf 32941386389) (lf 32941386389)) (node (lf 66448085) (lf 16792815695884) (lf 66448085) (lf 66448085))) (node (node (lf 49100427) (lf 30115938344) (lf 49100427) (lf 49100427)) (node (lf 34006726325) (lf 14045636759580) (lf 34006726325) (lf 34006726325)) (node (lf 104091) (lf 17620550615082) (lf 104091) (lf 104091)) (node (lf 9024618900863164) (lf 8316450967156756) (lf 9024618900863164) (lf 9024618900863164)))) (node (node (node (lf 9703941) (lf 201009) (lf 6908253855309862) (lf 9703941)) (node (lf 8245948021818506) (lf 10877016751120) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14112033289) (lf 15416273427500) (lf 14112033289) (lf 14112033289)) (node (lf 61197991) (lf 17610473228296) (lf 61197991) (lf 61197991))) (node (node (lf 4830535840239196682) (lf 221537) (lf 8389846321647658) (lf 4830535840239196682)) (node (lf 6588486161) (lf 12802238986264) (lf 6588486161) (lf 6588486161)) (node (lf 8389164117101710) (lf 7895344989902920) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 66969295) (lf 22828042252) (lf 66969295) (lf 66969295))) (node (node (lf 11422415381) (lf 12803740038168) (lf 9021518172430396) (lf 11422415381)) (node (lf 92825) (lf 30089957404) (lf 92825) (lf 92825)) (node (lf 111303) (lf 14523739169812) (lf 111303) (lf 111303)) (node (lf 66973427) (lf 17623895037964) (lf 66973427) (lf 66973427))) (node (node (lf 8141337) (lf 15419382480948) (lf 8141337) (lf 8141337)) (node (lf 16539167) (lf 17345794844700) (lf 16539167) (lf 16539167)) (node (lf 66437853) (lf 17620552712242) (lf 66437853) (lf 66437853)) (node (lf 9024756340341950) (lf 16240104983588) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 39654023) (lf 215355) (lf 7331290957248550) (lf 39654023)) (node (lf 8200149517) (lf 7048713514014736) (lf 8200149517) (lf 8200149517)) (node (lf 31327621769) (lf 8950872402335788) (lf 31327621769) (lf 31327621769)) (node (lf 119525) (lf 6274931126460424) (lf 119525) (lf 119525))) (node (node (lf 27824823943) (lf 205711) (lf 8175717235849264) (lf 27824823943)) (node (lf 6556824359486610) (lf 15413589069848) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 30253883081) (lf 8954177916565600) (lf 30253883081) (lf 30253883081)) (node (lf 62235313) (lf 16377544461324) (lf 62235313) (lf 62235313))) (node (node (lf 14592728181380) (lf 26217568284) (lf 9023170124238928) (lf 14592728181380)) (node (lf 33738290867) (lf 24979725340) (lf 33738290867) (lf 33738290867)) (node (lf 25473609) (lf 29985120292) (lf 25473609) (lf 25473609)) (node (lf 17625267687640) (lf 8175712672446478) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 20003) (lf 17344202864712) (lf 20003) (lf 20003)) (node (lf 34141467830) (lf 12803044301854) (lf 34141467830) (lf 34141467830)) (node (lf 9022690991124688) (lf 14527778299972) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 67500769) (lf 14317294477348) (lf 67500769) (lf 67500769)))) (node (node (node (lf 4758337232222555140) (lf 213321) (lf 9021515219640358) (lf 4758337232222555140)) (node (lf 16243075668650) (lf 8878850632083472) (lf 16243075668650) (lf 16243075668650)) (node (lf 14651005509) (lf 15420031537198) (lf 14651005509) (lf 14651005509)) (node (lf 61707947) (lf 8386818101245960) (lf 61707947) (lf 61707947))) (node (node (lf 4463113) (lf 217471) (lf 8389847126954032) (lf 4463113)) (node (lf 10840916898629652) (lf 8878989144779800) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 7895689420968080) (lf 16246152157192) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 65922739) (lf 13492657610764) (lf 65922739) (lf 65922739))) (node (node (lf 6564361) (lf 27700010012) (lf 6564361) (lf 6564361)) (node (lf 16021021) (lf 17478939338780) (lf 16021021) (lf 16021021)) (node (lf 63051) (lf 17620549566502) (lf 63051) (lf 63051)) (node (lf 17346914925) (lf 6696458010512404) (lf 17346914925) (lf 17346914925))) (node (node (lf 5298136284355380230) (lf 17484863044704) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 101059) (lf 8952244912832542) (lf 101059) (lf 101059)) (node (lf 124647) (lf 17624990548084) (lf 124647) (lf 124647)) (node (lf 206093) (lf 16380497262628) (lf 206093) (lf 206093))))) (node (node (node (node (lf 71303) (lf 202023) (lf 17624968783908) (lf 71303)) (node (lf 87595) (lf 12388846811152) (lf 87595) (lf 87595)) (node (lf 8036632797480068) (lf 17481623703592) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64344805) (lf 7328538151626760) (lf 64344805) (lf 64344805))) (node (node (lf 44899979) (lf 210263) (lf 6909079025907754) (lf 44899979)) (node (lf 14910508559) (lf 8951006083193872) (lf 14910508559) (lf 14910508559)) (node (lf 6020121941324106766) (lf 7895067696074806) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 8882779749193900) (lf 19068361740) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 75283) (lf 21917349912) (lf 9023990731434034) (lf 75283)) (node (lf 48064151) (lf 15414394371100) (lf 48064151) (lf 48064151)) (node (lf 8600134121530516) (lf 34415116300) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64334517) (lf 15969252575244) (lf 64334517) (lf 64334517))) (node (node (lf 16005653) (lf 17340436379692) (lf 16005653) (lf 16005653)) (node (lf 17342724139180) (lf 17344184225820) (lf 17342724139180) (lf 17342724139180)) (node (lf 25475669) (lf 15349722413104) (lf 25475669) (lf 25475669)) (node (lf 130687) (lf 8598063384919060) (lf 130687) (lf 130687)))) (node (node (node (lf 18094597) (lf 207155) (lf 8385997494050854) (lf 18094597)) (node (lf 8200149547) (lf 7892176377756688) (lf 8200149547) (lf 8200149547)) (node (lf 28104298181) (lf 7893691964352556) (lf 28104298181) (lf 28104298181)) (node (lf 60657319) (lf 6696456399899656) (lf 60657319) (lf 60657319))) (node (node (lf 6316368399) (lf 209251) (lf 9023989657692202) (lf 6316368399)) (node (lf 46488209) (lf 14588952197144) (lf 46488209) (lf 46488209)) (node (lf 10892384785) (lf 8952250549977160) (lf 10892384785) (lf 10892384785)) (node (lf 62773969) (lf 25517639692) (lf 62773969) (lf 62773969))) (node (node (lf 24333593235) (lf 14178129583128) (lf 8390123615475772) (lf 24333593235)) (node (lf 8471737899) (lf 12392604915740) (lf 8471737899) (lf 8471737899)) (node (lf 126675) (lf 29974088740) (lf 126675) (lf 126675)) (node (lf 64868023) (lf 16374323234830) (lf 64868023) (lf 64868023))) (node (node (lf 25443865) (lf 15417615615542) (lf 25443865) (lf 25443865)) (node (lf 8471211551) (lf 17488603052060) (lf 8471211551) (lf 8471211551)) (node (lf 17347430951116) (lf 15972898492476) (lf 17347430951116) (lf 17347430951116)) (node (lf 131713) (lf 12254897001508) (lf 131713) (lf 131713)))) (node (node (node (lf 43851399) (lf 211265) (lf 8597928361883686) (lf 43851399)) (node (lf 14645746213) (lf 8948669620967440) (lf 14645746213) (lf 14645746213)) (node (lf 8177644761352328) (lf 7895890987624492) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29153899) (lf 8174887233413128) (lf 29153899) (lf 29153899))) (node (node (lf 14177456430726) (lf 203659) (lf 9020142172272688) (lf 14177456430726)) (node (lf 8527424342803602) (lf 7189452077160472) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 30253883025) (lf 29966223368) (lf 30253883025) (lf 30253883025)) (node (lf 67478193) (lf 12254897001484) (lf 67478193) (lf 67478193))) (node (node (lf 14429703) (lf 26219669532) (lf 9023448223373416) (lf 14429703)) (node (lf 33738815147) (lf 28476202012) (lf 33738815147) (lf 33738815147)) (node (lf 56994505) (lf 31733897252) (lf 56994505) (lf 56994505)) (node (lf 33355323) (lf 8175850111400974) (lf 33355323) (lf 33355323))) (node (node (lf 87715) (lf 17482178690124) (lf 87715) (lf 87715)) (node (lf 17480431529118) (lf 7893690085304350) (lf 17480431529118) (lf 17480431529118)) (node (lf 17622443339984) (lf 15971293122640) (lf 17622443339984) (lf 17622443339984)) (node (lf 201987) (lf 16791205077028) (lf 201987) (lf 201987)))) (node (node (node (lf 27017941639) (lf 216397) (lf 8390120662685734) (lf 27017941639)) (node (lf 8468586027) (lf 7893825645210640) (lf 8468586027) (lf 8468586027)) (node (lf 5984586550283113540) (lf 15421642156078) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16805829165) (lf 8175849306094600) (lf 16805829165) (lf 16805829165))) (node (node (lf 21242381) (lf 13420736819216) (lf 8601365677923376) (lf 21242381)) (node (lf 47539861) (lf 7895063669542936) (lf 47539861) (lf 47539861)) (node (lf 108227) (lf 58476556) (lf 108227) (lf 108227)) (node (lf 16807945781) (lf 17615841943564) (lf 16807945781) (lf 16807945781))) (node (node (lf 40184457) (lf 30107549724) (lf 40184457) (lf 40184457)) (node (lf 16793237037) (lf 14180660309020) (lf 16793237037) (lf 16793237037)) (node (lf 114397) (lf 14523744937002) (lf 114397) (lf 114397)) (node (lf 6849983639570143292) (lf 6626776460582932) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 31052353159) (lf 5569595485728784) (lf 31052353159) (lf 31052353159)) (node (lf 11428729413) (lf 15416273426472) (lf 11428729413) (lf 11428729413)) (node (lf 120483) (lf 11700575672328) (lf 120483) (lf 120483)) (node (lf 208143) (lf 14319173532708) (lf 208143) (lf 208143))))) (node (node (node (node (lf 75403) (lf 203051) (lf 6696735304340518) (lf 75403)) (node (lf 5372023466279846922) (lf 14038120544272) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 60658375) (lf 17347405463592) (lf 60658375) (lf 60658375)) (node (lf 64342725) (lf 11700575684616) (lf 64342725) (lf 64342725))) (node (node (lf 13904191757451) (lf 218459) (lf 8386822664648746) (lf 13904191757451)) (node (lf 5444222897855679502) (lf 8881874289082384) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 28105870991) (lf 7895892329801782) (lf 28105870991) (lf 28105870991)) (node (lf 17074802255) (lf 16236883745804) (lf 17074802255) (lf 17074802255))) (node (node (lf 47003283) (lf 21917356056) (lf 7331843665856572) (lf 47003283)) (node (lf 48058007) (lf 12079132) (lf 48058007) (lf 48058007)) (node (lf 45591) (lf 15348102881294) (lf 45591) (lf 45591)) (node (lf 126583) (lf 15970863194124) (lf 126583) (lf 126583))) (node (node (lf 81439) (lf 27431573550) (lf 81439) (lf 81439)) (node (lf 97855) (lf 15420568410140) (lf 97855) (lf 97855)) (node (lf 24422989) (lf 16247773255728) (lf 24422989) (lf 24422989)) (node (lf 6886012574026480702) (lf 9023986704902164) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 39129733) (lf 219445) (lf 6697285060158502) (lf 39129733)) (node (lf 6051088909) (lf 19339431952) (lf 6051088909) (lf 6051088909)) (node (lf 28104298121) (lf 8878991829134380) (lf 28104298121) (lf 28104298121)) (node (lf 24753131276328) (lf 8385306272746504) (lf 24753131276328) (lf 24753131276328))) (node (node (lf 10615528967) (lf 207209) (lf 7330605104653360) (lf 10615528967)) (node (lf 5514450355327091730) (lf 10878088920088) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 13040392777) (lf 8881882342146124) (lf 13040392777) (lf 13040392777)) (node (lf 67493585) (lf 31972673548) (lf 67493585) (lf 67493585))) (node (node (lf 28628560517) (lf 15413589083672) (lf 9021518440865854) (lf 28628560517)) (node (lf 5660817894048293914) (lf 14041878648860) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 114327) (lf 29976715300) (lf 114327) (lf 114327)) (node (lf 126697) (lf 6626363338413070) (lf 126697) (lf 126697))) (node (node (lf 25442841) (lf 14044994508858) (lf 25442841) (lf 25442841)) (node (lf 17062194735) (lf 12803044298782) (lf 17062194735) (lf 17062194735)) (node (lf 48671) (lf 17622165946428) (lf 48671) (lf 48671)) (node (lf 33880673) (lf 14316489167908) (lf 33880673) (lf 33880673)))) (node (node (node (lf 6977933276680327) (lf 220481) (lf 8598065800838182) (lf 6977933276680327)) (node (lf 5408123594653059084) (lf 17336668019728) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 54368971) (lf 8954170937243692) (lf 54368971) (lf 54368971)) (node (lf 62773995) (lf 7330599735944200) (lf 62773995) (lf 62773995))) (node (node (lf 4464141) (lf 212349) (lf 9020279611227184) (lf 4464141)) (node (lf 15719492147) (lf 12527360039960) (lf 15719492147) (lf 15719492147)) (node (lf 28105347729) (lf 14525078206472) (lf 28105347729) (lf 28105347729)) (node (lf 17624191836336) (lf 14316489167884) (lf 17624191836336) (lf 17624191836336))) (node (node (lf 48050839) (lf 26221245468) (lf 48050839) (lf 48050839)) (node (lf 8809175004832938) (lf 12531118139420) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 115417) (lf 14522670142502) (lf 115417) (lf 115417)) (node (lf 66451131) (lf 12251944208404) (lf 66451131) (lf 66451131))) (node (node (lf 5262036981152760836) (lf 17482447125582) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 32305) (lf 7893827524258846) (lf 32305) (lf 32305)) (node (lf 58987) (lf 16798746208360) (lf 58987) (lf 58987)) (node (lf 209815) (lf 13492926047268) (lf 209815) (lf 209815)))) (node (node (node (lf 27017945737) (lf 216399) (lf 6274935689863210) (lf 27017945737)) (node (lf 6589009423) (lf 7191375148781584) (lf 6589009423) (lf 6589009423)) (node (lf 31863445189) (lf 6556824327711796) (lf 31863445189) (lf 31863445189)) (node (lf 66444011) (lf 8177086256685064) (lf 66444011) (lf 66444011))) (node (node (lf 10884489737) (lf 13421542128656) (lf 8386823738390578) (lf 10884489737)) (node (lf 49638037) (lf 8881875362824216) (lf 49638037) (lf 49638037)) (node (lf 15726848533) (lf 28366102540) (lf 15726848533) (lf 15726848533)) (node (lf 15729994293) (lf 16379155080204) (lf 15729994293) (lf 15729994293))) (node (node (lf 79387) (lf 33874049052) (lf 79387) (lf 79387)) (node (lf 32799285) (lf 17479207775260) (lf 32799285) (lf 32799285)) (node (lf 113307) (lf 14526160865322) (lf 113307) (lf 113307)) (node (lf 34023004861) (lf 8597101312237588) (lf 34023004861) (lf 34023004861))) (node (node (lf 15829951136902) (lf 6554757911556112) (lf 15829951136902) (lf 15829951136902)) (node (lf 28642218693) (lf 24441805864) (lf 28642218693) (lf 28642218693)) (node (lf 117349) (lf 13074970449928) (lf 117349) (lf 117349)) (node (lf 213273) (lf 17617720998948) (lf 213273) (lf 213273)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8c3b218a85ae00c83f10f2dcaa0ec9c720f284fe8bf850213e9c227419cea04b8cd61a884610f2dcaa713839a0f291b6403a3720f783e20f143df4619c4d0efc3b2713839a1b484920f79d0a17c8dd60ef9d0230683c20f19c92015807a8b0823673d8a2219682950efc3b237590c617c9c4e0e699ce6748c3619b83be0f19c923098c0e8b09cf673f86321f78086288887220a466f71383e301a9c050f7c39a30885d20f043cb71c9caa0ec9c4e0e690360f783ca16c85ee17a85f270b9cd274284920f89cf272597fa19b9cea8e08ee2743a3a67418c4e32ea3858e9cf521e76383713839a01c83be406919e46a8c228ec843e2ef8e0173cdc4e0e69caa734849201c83be40591ae4628c2273c8cd6332a3828e95cf3713839a72a9cd212480720ef901646b8fda70183362ee9c2204b9cf211763a77409d068e4ccae33c5cf37139caa734849201c83361398bba8c19c212eec11e07081510f8dc4e0e69caa1249c7219997fa3ca9c950f7d03640983b2713839a18383e218983de2ee8c4e73a800a0259d06708a37210f9c96335812e118869673c6373713849670143cb71c9caa0ec9c4e0f2859e8ea9c4e199839a8e497fb40d902610e84362ee800a0f94f2b1a8a3710f2d03672a83b2713839a00f8022013822e08f823670b80725fea3a61688bce2f98dca3778dd67428c2217683ca405901a46b919e4628ff646aa3ae8ed845e3ca9cd21329d028ef8e063b687318efdc4e30889fa2809cf620b88d633d4f2b71385da308a3be7408eea3ca8cf98efdc4e176807267399d2701833609989fa280a3bb73d88fe20b63b7713839a40d9c9610fa3b30489c058ebdc4e119846a1179c958e9dc4e8e9a3ab124846a8c263a71999c4e0e6843a8e457fb71390364099c7272a839a2ee83e600297fa199a34e8e4dc961a8869673c9ce98d3c39a11a84355fedc4e08d9c2e0ec85a23759d0a17697f973cc7b273443e3713839a183862a71c84060f843ff4039c4e01a839a0ff83ce461cc22303a34e74250c717c862e08e85a50ffc3fe71c9186431900e713806a67399d216c9cf27408cb2306a2be1039cfe8e49d0a17185da40b9cbe70b9cf61f78c320218e7e3a49d0e3b78cfa235882621c862e0b986618e4dc72713900e01a8c1a8e4a2bd73cdc4e73c9d0a8e9a2be303a34d8e9dc4e8e4c40e8d35cf37138c22174a2be73484061339ca90ffd00e713806a67399d20ea9cf273f8c5e8e49cbe8e985b23a29d0a1769c2e18a83fe8b080b602e8dda3a68a8d8e9cc5e0ea9c4e0e683ce2ff8c1a3088c267409d0a73d8dd61f7a3a33418bf98e4dcf273f900e713806a0e6a3a20f38c228e463a373c9cfe71385c68e4ce8a7425cf3461900e713806a0e68c0e8af83ce1089caa8e384ce7408cb216c83aa71399ce6748cf633c9cf22359cf68e49cbe18a86622b3a39a74285da3b79c2e743a2c20b98e7a2f78a8e8e7c0ba0ff639b18a83aa3758e76169803208e83fe8e5cc6e2a3639371385c21719c2e7428cd30218cd18e3c5b20ea9c4e7349c9216d85d272f9d0a18a8dd68b0517b46b91798e2c31e0c680518e1c3a240990360f9800a10f4fd746e8fd5726dd023ba8cf93ecd03e3ec9c998e0ceea740637f3759d098decc4631f63771f58c1e28087f923fc90a23f8b258dcc7b273a506746d90658dbcb1a2464f2b38188d68db4f1b3c68afa3ca636f27e8a0220b9cf58dac7de20b636702e8a8d73cccb20e8812223a9cf18d8c0ae0fe635f3f591ba417635b0fc83f600b8bda1185cf373c843d8d5c0320a64fbf3ef91918d4d1b6409634f3a29cfd40bcc121f5806e23a87fa37e8cf93eacfaa4094fb33ec902d45bcbc23ef916d8d2ce8237063471f880b22528c62213630b8c29c958d0ccb210e633f3308cc62c9633b40991b64166337048847210d633346e90398cbc01a00783fa2f6845915fc23215f4fbb3ee8ff9248d1b640d49172488af6245632b4638fdf4508fdd8c9cfda8c8d1ae433631f37585a98c6d18a8c5d1ae405631330680720f3630f337813a117630b1a59cd13eacfaa45c8c7d73cccf640d91b64615cb32d58aaa2e85c9b0e8809614583e506bcc3a3c541ab06a802e06b5c937139cd21739c2d516c21a7139c227259c0673a81be11f83425165c8b7229c92729852272c5c9313d84ee73c5c8b7229c9a1429c918c1c12e33284618c0cc6632f8d618bfdc7272a84ea7255c53105840671462e72e08abe3e98ba5223cb868b9487322388722a35a0f6839a122a362fb33684598bdcb8a1ea9a913b4ced23b38bf98bcc31201448b720f884210048ab22d8a5e22a4cd31f78a2230f882d333ccd23338b25323d14a322d1c24464bb33238bb232262ef47091498bac8ba23c4fc33f091018b9c83a25662e33b28f618b7c8be24362db33584611b9c3021b9867d1afd0ca46e91091aec6be2c886b98b5ccb233c62d33118cba35262cf0c5834d8b2c74215e861d8b1c57a1b585e18b0c23616962bf0e683c5) (ReplayFast.packedGroup 6 0x2d78f9e2e9503747490ad40bcf76405cea63bc4ffb0ada2cd3fccb8272c43c701e83c53cacb621ff8a2920bceca1eece6a3d747173018c7d1a9c3aa31ba39d0cdc3aa1a986422a38c6e0cd46a70ea83f61a7ce568e5466f2fb8bda02883f9130d066403444306f815510ec1362c94437332845504accba149812a10f43ff317a36102ac0aa2a343e3508837e52343df04a851610f43bf2d58a2d0cdc0ba0fe426704b845908bc22e18990c608b862a71c862673a833619983be0ec83de1a59c9614483e20999d027019c4e0e69cea71c85128d0903a46e919a40f91ae405806a0f1840e3ca9cfd099dc4e0e69c0601a882e10d903e46b90160f1840e09943e308b862673a83361a59c961629c4e1198482740873a3c187c6743422f0cd9c4e0f89d0208b84ae120a30908bc3e27409c4e08b8e067428c220cd86660ef83b20e699ce6749c0601a843a1a99cd217a86961a1869e1699c9673a8bf23768cb204884c2110866e40f904240d85da46b90aa46d9c2e43391920ff902e73d86620218ace0b98a8e8b3945a02c80520a681322868b251a9dc4e701806a0f89d0208b8e067428c220cd86660e687ba3ba83ce40591ae429871510ec3e27409c4e08b8e067428c220cd86660ec839a1a686b21a99cd27259cea1ee8cb213083ce10e8f33248900d381c3b217c8dd616944c314785121309c2202b9c71372d142434482f046812272584c6163ccca11643e30cd86660ef858e0f847170cc87151eec3b271385b2174a37e169458f1319c967018122713806a133846616343e30cd83be0ec9c4e67483e21a586a23329cd273a845a04b9c0670884aa3668d727439d068b885323cc9865166e35240343e37259c060f8833619983be0489c4e01a9cd211e858f0e68d9235c9cfe741858e32e844240f91ae40583ce0f1a38e32a43e30cd86660ef9c4e0e6868673a8d923668d7273f9d0e7418f323118cba1489c06351847e468843a42a904108bc336713822e0f89cd21a59c9611f9c05163dc4e30382673649cfd08bdc4e08d9c2e01c8336166858e08f822e0138022199839a67399d220b9cd272487ba740832e3729d0a30d8e063b68ebe1c590a646b90163fc83ce0998c2627ea3b9381dc4e01c839a38e8e8a27e9cfe0998c0e3fe83ce450901d372dc4e01c839a30883ce406919e3fd82620b6866133ec83e22c47bb08d882e7249cd270b83361999c4e0e6a31240591ae42987ba7428eea0cb87151eec23620b9c92713839a70ba31240591ae4629cd27138c1a0cd8e827438ee68b587ba72586a273a482f713823670b80720cd858e00c86660ef83b20e699ce67483de1a586867259cea130866e1769d0a20b9d028d0903e46b90160f18e8a3a39cfe8e68cab1039c7120bc4ce3c4873919bdc4e0e683ce40391b640da34274084ce61244c314483f271c43370ef83b2713839a0cd8caa46185a21678bce2fc8dca375802208d9d0a70b8c2201c85da0f3901640691ae467918a46a866e734872a1cc84c21338eda7259d023818cb227e8a0233e882e73d466f0ef9c4e0cd83b246185a23759d0a167823670b85da32a866d461ccaa0cd83be713839a189862a73a9c72461872a13084ce7019c96740851232c81220ff892210f518718990c773a87b67344f2b35e8d923699d067409d0e3138cae14a8e033cc8d45321cc4a3214cab0cd84660f8872a73443e30f89c4d0cddc4e17a9cd20cd83e312a9c050cdce02713839a17c9d0a30885b217b9c2e01c83ce406919e3fd901646b8fda46285ea73483b267399d270183360f89c7232a840e73f865616b8022013822e08e826627e8a0273d8f2a30c882a21c90273158bf93cacbca3ca882f235882d32adc0617b9c2e17a9cd20cd8e02713839a17c9d0a30885b201c83ce40591ae3f6900e46d83be0ec8caa409846200f865616b50277019036713839a725812205481b6409843e32c8cba7408d727415027725851a741857235c84e132adc0617b9c2e17a9cd20cd8e02713839a17c9d0a30885b201c83ce406919e3fd901646b8fda462900e46d903640983be32a8f2a23590c605481b64619c9610f851a7418cbe1388571461ccaa7138c223329d023ba8cf1431cbea2f29c4e01c83b20e6800a00381220999c9627e8a023359cf6741882e31380220fa860e16b4f2b32a9c4e30881620489c963329c99380c5f274285b217b9c2e17a9cd219b83bd1fdc842014466f3729c4e0e68c2201c83ce406919e46a8e023b88eea7438d9a74043cb04881610f0c7d628087f50efdcaa71383be1019c7218a83b21089cfe31783f50efdcaa0f2866e18a83b20f083f2199862a0ec9c4e00c80ae1699c2217a9cd20ef900e46d90363ca9c9613c812a8d343c3199862a0ec99ce6748bde1668dda37585921009d0a00680ba02d80ae2a39c220f09c961a586a21aca38e73a835a14183425e543c37138c220e684f211a812a10d903e46b90160f085da70b82f20a2466f0f2862a0ec83e22f783f5)) (q (ReplayFast.packedGroup 6 0x8b6c3ae8b6481f1f7881d20ac7de20a4de327c8de1090c9f609044030ea8401114c3ae1144bab2e08ba92e8cb822e84b9f2e08b9d0fec3aa0fe43f70ea83f50fcc3aa0fc4a2b27a8a2928cc9ea28c48d31f988d1208c7de20848271f78825254cb862544baf2e08bad213c7e221344630eb846172fc3ae115445f0eb845d116c3ae11649572e18955253cb86253495b2e18959257cb862574f6b2e28f693d6cb8a3d64f632e28f6108bc22e72f45ab0ec85a916bc3b216b45a70ec85a5167c3b216745a30ec85a18b0c3b28b043572e383550d2cb8e0d2434f2e3834d3d7cb8a3d74f672e28f6526dcaba26d63bb1e2a3b98fbceb28fb6373397a3710ffc3aa0ff630f0eba30d918c2b20be435b2e38359917c83e2a3645b1fb8869915d45a198645300c8295913c8be246644b2b18f9a911cca63a743532e38351910ccfe8e35cab2e39ca990ec57a81e471337e871126dcb8226d4ef32e08ac63e9a4391c4c9e62d487123bc57eb44991c9471cb825fa50df20da2ea21a90de43a4ef33bc825e471643f0f5a0b1446d11a219643b2738bad90dc18a064805126dcb5a26d8ba190cc9d603f82fa2a188b190bc5fe198642b0f5a055907d0be1f463c340d87d15fcceba3ad8bf93fecffa2b38abe90250e346c90e13fee3c23e68ffa0e2a4323e697f24c9932a9076417343a42d8f0cf9a90d838a3fea43a3e6838290a97f252998ba3ab874e90598a262e82b6210985e1538d42196985e62e8b7a2e3879e61e835639283d605aa3c23d1643b5fe9881401d0c240163cb2d7a3c9726cb5e72664370e2a4330de97f256c642f33f8bf990ad7f247363e70ad80fe0be51cf0d8a3e5433d1ce15390cd909c5fe1ca503b2e09039908d1d22de91ce3ce57f32e097f141ad1ae41a51873ab8b7a1dc8e4a3ce509b4619099907cf9a2b38b8a3ac8e5273c8f5a3a78d66197872a3c6641b3ab87721b964170ad8b8e0668356196879d726cb82726630b2e28d5e3d68f6239a8799269cb8e20e89a68c247bb2e387961ee64132e38d5e0668f5a2a097ed436d0f24364a0b2798a0971fcb8e2d79c7d2e9cb822e94a2f2ac8a2d3fec3623fe4fb700591423ed640f30a8bf920bcb8a20b4ffb5fe8ff9449d15a44964072e09c7f2b08ba5716dd16716840e71f50f347490f18f6cebe1c78e223c7458f0eb858d8f2cfa28e151031dfa3c93fecffa8f9508f3948f8273c90573a7a3724294ffb0e2a3da2e38ffa0ad838a210878a61e985e0f5854e1e498ba3928b7a1cf83162e383820d294a605a819a6288d4214f9052412905645691b2430910242391e69018f462928ade24e4a2f27a8a2d289c9ea2894f2b27a8f29902c38a8f664071cf86220f5985d900cb6a3468f158ffce563248e9d85de1ba7e585c685d63fb2a38e9e329884d8fdcb6a3c563f33af87928fbcb8a3e08e523d763eb1e48b8a3fe63e70e2978d28bce1e28b63e33e68dbd8f7cb8e3fe62cf2e3a2cd8f6c37a56c63d782988e676463d33e69c2d8f3d0c241563cb0f586218f1c9a222363c314f91de413d1a641363bf0a1827601463bb2e382ce0c583598edcb1e2474e173858bf98ecc6ea3bc63af2be8afe1b0545b2e3945920bc78e20b63ab03c80ea01443070c1861e8e9c67e8e7d08a8e6d1c2426639727987ee28158673a99865421d1d2421512f474912e294638f3978e662fe63872e089ce2ae8b9d42fd0c242f638347790ff46990fd72ccd1a2728919726c9da2ea46e715e86e55fdcb8e1e4a2cd5fccb5e2e957ef26c89595facb5a2708b9d5f9cc9e2fe97e333f8eba3c54a2f2d98a2d0efc9ea0ef49c72d689c62e857731749fc558ed1b242350d33958e4e2fe48432109c9a5dc50cf47490cd210d63a2108ace72c484343497ee3e9884140dd03647350cf42b87d1210d63a72c8b8e21097f6197865a5f897e61be838a5fb90ce2e997f22ca8b566128dfa5fa637f3b18ec22fe637327c8ec2378634f149a1a58d0cb8a3b287923da630b06689518bfc9ea2d88a2d46ac9ea28b48432108f9246a4a271ff8a25566c9ea2895157456915551ec23616748432108ace2af959a0e497ed210d1aa2108b8a2768bad210d47a0e09639045c2ca2108a8d044c11200681158bbcb5e3c750a732790a58b5ce1238a8bf973ccf8e3948b8a3828e1a3ac9cf1743ceaa1b88ef1742c57a87d5cf716286c173ccf5a73acd4e3558bf972cc37a5665cab0c4818a0d25c9b0d89639725d146724d1d24735c733af9c2f2da8d1a3c8502f1c2902d708cb7a392875a3ce59d30c58b8e8b386c20b082ce16951ab46a9639619cb7a39287823ce584b392875a46657fb2e090cd5e5c83a22c51bf47091bd471d1c65e58a0d447d11e3bc91b2471511b44690df47090dd5e5d1b2447545b1e282ce8b351ab0e297ed466cb7a3a98f7640b8f3a464d1be461d1c24754fff44691c23ff50d30e29639433cabe40e50c78bb91bd429ce522e28c922fe8ec63538f5940fce0a3868bf9402d15a402503b) (ReplayFast.packedGroup 6 0x12a9dad77cc47a11f9df1759df6e7ed8486759663798d9fd211f9e0d98dc48611e9d7176fe13276f84aa7df4e3398d8e3276c848275a4e331238e3198dde167f6847e84e663398c848612a9f8598cddc611e9d7998bc01e00f828d98ac01a00c828d989c40e1059f91988c03600ea38d987c40e1059f95986de2211fa14138cc4b27dc41af2d98e3206b9599985c5c67cf66133359cbd983c41a7d1660b00f8299981cb4e053833993bcc6693b66032d58aaa2e965ff021805197ecb663438e323c565f72cc8b7197ccb3225f8b7197bcdc62508db5959caae95965e3566a5e246a65eb1688dde3768f5d979d1aa5668236978c0860a265df2a182ca254a5db23380513cacaae3ca4cc733188d1975c77e91fcd4220d88ba91f8f4590de5be90da2f396f83560d482ca8bc65d38e38f65973cc82972d14240865c73aba421970c3160d44197212819625465bf0c382c20d3653394c87f196ec9d608a632f0c3a32d96dcc82037a5b33f2917d96be41a426918596ac8ba24c65a73478f21968c25e7c864730b2a47191ec14691e49d32ae89d22eb659f3478f19966caba2738bad95ac1827a162ab1da843285345e3283a56a178621f8aaa21e171a015965e3163f6659333b8ef5963cd1e1396453914a592963a10212a9da9964c46a125849276c658f11e847e77564539149f9275884867da64539149d5e1279f71962c46a126849284e658711e8482868645311c846e75a5c97006a451316c0868da489b3d09c962dc487b226887a2a34c573168c562a365832cb8a0d95fd7f2957cc2e957657315e94ed0e8c3a211a83c55dce57295f9772881657f16f85c67f9657380ba57289e64239088b711ebcb8e2e287ad95ec7ee28257eb5fa901595dc6c28be86b92eac9aa2ea657316da22d95bc44a2fe656b449907d8e7c57a1dc8e4a906a39e18763338cc905d959c83a26888b138dce363c662df346a2dd908e422451429f2da8d1a24342930a780220a465632b18ca6228655f30a8f191c4cea61c4655b3678b9d955caf62e765533ab87762df654f2668955952c7e62c96547357894d8eccdfa8ec65431fba23d94fcc3694eccbe2fe63b33aaa3b194de3261fc6533435902194be1ca2809f0194ad1aa5668f1609fa52730e8825948c84e2a3647b2cfa2ea91e8a05947c2aa6198a533928a52476651b30f881d945ceca3da65132a088b1943c83a2536443343a441942ce4e37865072988a8a0be650334689ca37164ff2c7891993ecc3e20a64f720d97ed93cc82a30e891993bc0ae10064eb3af871e3c962df266a2dd939cf823aca4e33948f59937c59637864db392a46d454d0fe45464d732988b222a8a82334a449934c7960d364cf24aa3823cd41070268105932c79293064c700c8289930ceca3d764bf47682a229464bb020891592dc8c22fe64b32b78f35468caaa46864af1ad8b2592acc8a28164a70c58359928ccd6116649f8ff97f23c7649b2318911925c83624b513731f913645d64930208821923c8c22c942d32af8fa62eb42c70b482c5922cabe27164872af8ba1920cabe3e78b9d323cc8e281647f8e0892991ed0ee448647724da3823cf511b2cf87ee4468a0991cc2c2014646f3a98b7d91ac35690cc34a0c5879d904c8be253639320d89358d6c8ba24b6337303a2bd8cbc2c2090631305a892d3edcfb644e44c313085818c2cc3220962f73579c533ac8f595fbc8ba24a428756691aa0a188255f9c08620951d330c881d470c0163f651bb4078fde05951b720e88a146cc07e0208a2946bc2d2029c0a62a351a72049599468cb562e742c70b18051467cc925f95197904a309460caca90c51033929101429cf8e4294e033118e0145acb8e8bd51672e197ed0f1cc260f1502f2d4902d045cb8e04544370ea8435458c3ae8d6515b300a3910f7c3ae10d439f0e783dd15fc41271443a70e9857d430c3a28cd4f3b0eba32d115c3aa1154b9b0e6a311160c3a616045870e985850f9c39e0f9443f0e8843d1fcc7d61fc47fb1f587f90f3c39a0f3492f2dd892d283c9e62834a072798a052dccb722e64b7f2de8f390d1cb7e0d14f3f2de8f3d3cdcb7a3cd4f472de8f4524ecb7624e49372dd893524acb7624a49332dd8931420d0c24204aeb4568ae9400d15a400401746b801544dd1ba44d50cb46e90c9404d1ba40450ef46990ed411d1a64114a5346c8a5141ed1b241e4faf4708fad43ad1c243a51334749131425d1d242550ab42a91a1450d0aa460511342a9111435d0aa435510f450910d3f2d1423f24ff74678ff52f0d1b62f0513f46d91952f0d1622f0513b45a8bc144dd1662f04aeb44f8ae944cd1362ba4faf44e8ae9294d13229440173eb80150fac39e0fa462f17c8dd608e862e1694a272ab8b6228964670ad834d3d0cb7a3d049c72e089c5726cfa272663e72b2a3e551ec3b251e637701da37504ac3a204a42670eb82658d8c3aa8d863070eba3058c7c3b28c748b70ea88b58bec3ae8be62e32e2a2e1))) (q (q (ReplayFast.packedGroup 6 0x45a435f0d798d6366860229e8a5a0dbcd923a7434363585fe18085ea0d784c216c8b822e387c60db9aba69a9b626f89a32684832a019823237384b25e99bd2199a68e1619a4e41b83423ee962e0e482610dbe7060d784c2366a6e20db99fa36b86563a48b0218683f202882192c0cb0212c99f21039a212c0dbba1039ad90dbd8d667b85fe695832a0d78d9a6ab8aee2c08dae2469a9e1978656239836e1d496e9683ca7629e8a7e2969a6668359fb6a299fa1209a296a2c47e12c9b0d684db2211f9a31635da121309a0a6a29aa60d78b8a2e3a6e26359b661ea86363649aca1039b6d69dc37a0e29595684c35e13087ca68499ee68c84ae3669a29684daa612a8d9a6ae5a0319795450d7c4c20d79b85130c4c22e08b8e473960a0dd96890d7e706680835e69f84b211f9b3e6ba9a126cc87c66d28e92365a6e2088861a69b5a131309b810d7cb8a2e387be125855a11c9a920d7a68669d5a032e28b8e68099ee1ef855a11a9a120d799fa9a1c68a1e85cf718d9b9331783f56e0dcf66e0a68669f84a611c9aae6e49a759a1c4b2125847e6cf9b926ba5cf768099ee124849a11a9a0a68a99fa6e4ccca1a29cbd6e1db826809a0a12499ed6e0db8269f849e6a25b8312584aa6cb58cf01a8ffa6335b5362d8f7a62f5aa76a984b212a9b756b3d01e3f280d56b0cfca4075aa76a284b66ab5a6712c9b85676c4729a159c7670841e6a259af66b99da1079aa566bc42266b59bb0da962d633e6f60f3557f69f99ba1099b391eccc5e028840114accb210f44c314a871a55f846616c85fe17a8602130a7211e9c7a69c797a11e9c3629ca44c32e38b8a1e987b218397a66a49b926999b523088072373823213083cd1eccb8e2e287a65e99a926e49a666d48c2201c8dce08c83ce403906616083d66b3a7360fc91626e380ae6be8526691436f2e08b8e0db955114ac65655f852a15098ce9c48b8a2e399c610187aa1ec9acd671d57e14a98ce150a7121ec9169633d8ce0fd83f231780a26719aa666bc42a66b59c7108841e9ac58cf18d9cf65e99a92108841e6e0a302671452b55f8b8a2e3a73a19587aa6cca6ce6b09b4214a98cd9cec56e9c1673731983f59ccc0ae0fc672f5e99b819b3db322c28b061b197a79b397a59cac3765ac671732b8cf5635e71663587622e28b8e1d7a6ce1d49cf65f058d79c58b8a2e397a673d98cf63387661d697995e9cb8a2e397a663587665e757a72e28b8e1d2874e5e962d3249a2d19c8cb822e3a7229c9d7a20d896b19c8cb8e0dda71f0e2960d9c6cf7e3dd98f573dcb0a2c19cf59c5cb8a2e386561ea67136a29b2e1019ac90dbc36e58366f3317a6f19c3c0a20fe66b30fd83f231780a267666ab02883f18c0c0a26c5cc5e0fe5ac36b084d69aaa6b269b5ac32e18b8a359a30269bdac26c59a6e1089ad56c5c4161019aa56b0da7e6ce840e6b05a4b2c18aee969581b2e18b8e581963e06096555e1da4a5e1877a6065a4b1e1877e5de5a3b6929a3a14c9b15692c5221479a499c1cb822e3a7059b5e70e14ae6d614285299b5e6d66cc670f6929b8e1419b419c1e6fe9c1a70b0e2838251b67072e0a6fe2e3a70358b839650766ff0dc83620dd94499bec7661d6874e5ed58cf5e9875663366f796581519bcc3fa00e8bf99bbcfde05466e32e38b829b8a6eb581a6e70e297819b8cb829b7c3629b6c37659766b70ca815168fc0929ad452b14c852a68f861a6b066d71438502691861a6b366d331983f99b3cb8a2e387621d787465f243eb02483e99b2c86232066c732e843d9b0cc4632066bf2888c599aec6361ea57ff025852e9ad436f0db96b15ddd7fe5dd878260366b731383e5342cd0a2fe582360a982625a98210d7c6520d766b32e18b8a9abccd63198d619aacb862e28cd63148d619a9c12e8b650330f98c824509031521c96a521557f197835f2e0957e0d7a6a6597557f2e3957e581435f0d7a6a955fcb822e397820df957d9aac36656766a70db95495dfd77e0d996499a8cc668d84a4f07aa685186cb862e3812e02b81b1185c61a29386159a7cac62b3810d9a6c06e1fca3260556697017a2bd9a4c0ba02b89519a3ccca13182659a2cc1a99fa31a33d6683311a6819a1c1228cc6683303a5ce99fc06a8af633332e84f615aa33210f667b0258c4a8cec4fe15aa33a0f9667704884ea10f66733508f3d99bc83625c892d99acdd616966672ac8b663879599344cd5a211894d204cb6222f899a344881224348972258c320208829998cc2a30d8e9d997ca9e25c8b71996ca9e995cb362dc665347791e243f915624a8a362dc664f2ad80f209f82f9992ddd67e484b286866471399cbd990c08230c8896209660f2d98b6a8da5c6330e8c3e3c65c437108422105842a70e5c4371084261039c61710e60e710663f7ec84aa77b663b7eb84aa77a5f6f7db9fd678484968675f6f7db9de21249d757dbc4aa1279fa1719df6e109840e7195f6f822840a7305df301f810d759dd6677ca11e) (ReplayFast.packedGroup 6 0x3d66543066a5422bd8afe254a8472a18349a10c2b60d5683f3b28f59a0ec9da0b468372af8f922e9511f37e911ea0cca3a4664cdf33784599cfdcf29fc599b26e8ca63468db165ccf7a3df99995f2cf7e65c51a73898ab246957c35f297c18cec37a8ce65832a4a581937ce6293764832a5a48171dc30e71d65df337a73d8fee3fe8fe652b2d9a529467cf9a467647f259a47d975ce4a975651f0b0a5dd935cac693559d32dea51d437c96643746bb1ae99d1a0bcdd638e4c9b326883e22853e33de93e165ccf7a65c682b1299d69a09cc3638e68233a98ef5a07cebe8f4681b27d89f216968173e3882d9ebcea63cf66fb22fa6f98bfcab28bf513b37a8df644e677b2e188be266a7ae9044ca325aa779325cca23258bf9952c9ee95268132cd8ef59fddf8a80a848e761674f365a74d405cb36405678322f8955953c562159884128ac8be953481327a8b8622f899a3448811205c81628a50cb4329175265c8be265a50d204c8129e05cb32da9cb173fdcfe803840a83466073ac8f869fd470f1c3a6059c7cb329c7680f8dc9ce943ed0fa4388869a02ceb23e19c2da01c0260128289465ceb24654e5f3978f5da00cc3a8da4ae70218ae5631c756631408b2b2827e02257cb1d997c99ffc3620dd972968fc41268f46bb0ec83ae1ae67fb718a3699fde4021809c2d9fccf863aca4019fbcafa3d767eb348a7e715b84e59f8cb8622f88123448ed22c981968e2486b20d896621a67df91880519f6cf5a6f49ce99f5cc3a30d95999f4c79a3d767cf20589119dacb429da67cb26f87fe24440ab02c80a99f1d75e5cb87ee5d064f393c89119f0e32a33d58c71d798c59efc9ca08851b330383cd270cb5a2708ba1203c0ae068408b20391b20224bab2ea8d5e26a8af62be894e9eeca823d664f7259a4f59edc36a55567b30dd97659ebca6a2c967ab0da83760d895719e9cac22e867a31be97159e7c9d6371679b58f856650a67972768f962eb651735aa5157a2ddee72e81ba7a24e6f39ba45d9e4cc3a207678f3598f15964c55a1f451973e19195884cb4a1c1a591743cb4a7435f338849f321709ffd9e2ccde234678725ba2e99e0ced22c9677f88f88ea78350b741190b50efcaaa0ef677b29197ed1fdc7e21fd65a73e8a5a59ddcc3a30a88a13f1cfd63f14bab3e58ba99dcdcea3e58f599dbcf968e1676b096911d9b8cb4a9b867673f280dd9d8d80615288419d7c6f61f4675b43f91219c0cd5e9c0675715b84da365822996ec0fe96e5a6b6ae9a6a1709b619d4ccca118674f35b8f599d2cfae4756747718881d9d0c3f20fd80b61a742c70b18a8d9cfc13a118673b0eb84d18c2c8868c2423708d85ee169672b02681019c8ce6a3d9671f22e896a350a6523d06713350817696a670725aa5f59c0c9b225566fb212895d9bcc83e31c66e33aa86ee96466cf3a9a421316cc3a31666b30288109323c97e1fb8c8e2dc592b10c86815f2c7561d299295f0e6fa5f097c99a2c6d61b886da61c66877e99c5a844667b1f889ee2a36677976896a5c8666f47e83964bd66374a483764bd64632ad827291865db259897e5d365874bb83764a3657b9bfa70187ae57a8798d8e87a657b3688d96876656379885c678042430ac82415f0c74a5f052e3475a39a19f4faf2798b3e3eb52b74b892e601440e74ad92b201440e3038800203965473d0a38296a56ff1d387425bf654326b8ba22978a66254a4d32c78349920cb3e95e57c31d0874e5f0633b0e38392512559756583720dd9411565d5960e593ed807c3aa9bc5f6312ca68976fc41699e511b2a59119745c47299d5c770b08349716c46a9615b672e29b6567ccb2e67c4ae730f8ae519ecea619e5c430b3a4d10f1c39a0f144371318435708cb5e9205bd3164a3716eec95a255884a9764e5f3998e5e8df9cea3d8492b25c883624a5b8f0c58b8e3af8b6a2c95b830c583496dbc8ba99b5b6727b87e22b38e522a35b4b3888f19447cdfa4478a0d6cfcaaa2d595996badaea716841a1099f616cbc9be6ab5b2311884d16c3cb223c85aeb745a0e2102a01d68ac9d66ab457f7109a2a15f9f5a1079c756b6e63676f5acb0d991f94e8ce3212ba6311aac6aa2c9539799184d50a7c962688829e4e4d39225a897e4e553934e889724e4429f1f787e60a75aaf1f787e203f8aca2295aa726c9a656a7c7de1f98b6a346891d6a2c9669505a671f987e29515a57275810168adc4272b9fa2102a065688c7de1f8a561684cace27b87e239682be2a35a0f0ad8a8d682c3624bd506f0de92f5233d06e4bd418f06388ce25459fb3e3a4e167cca922dc51b726891b53becd3231d8db52b9ca2220a467b3dd9c2119dc67a2b986753bbceee2b58ef9671c12e928534f6719b2d4d2d34a4d38bf967bc5266e359af18d83f1635daa668299ee12b9a2955fc3b20eb86c945acce22fe506f0d893112c0c0968ce4a5b0288101186d9ae55f44c32f684590d7e5ca31f43430d783421308b8a2e386561ea9a0e)) (q (ReplayFast.packedGroup 6 0x3e3a8f23a7693f392a4b1a4ec836a31c8baa3164b39978d4245190f2724a4b224a69372da8d2a3ec69332d989ea28b8e1e9998f1602188fe94964c344590f293d4aab394a4c10a1cb562aa8e2e6cfa91e0a1692f05a835192bc6b292b63db2d7a3d9a4ace52932692738ba2fd8efcd423d151ab8ef91a9a30c2b672aa8c28ea69233de87629c7691f30c8e9d540cb3225a9501a46cac622c67ef394a7eea0d691751f98060e1963d1b1c3163b287921b168db3138cba146a8d9a44e9127d5841a73f69131099cfd3eacfaa0f9690f3478f9a3ec68f72d887fe243681b2af8bad8c9e8f236c5d3389da142146a0b1706cf725144553154a8716fcc03601081a55e7c2b60d2413304c81a516bcbe616b579b1d2979e5ed87465e6579f1d087525e758c78c98161617c1ca06f9bf1616e61e81658570ae80a51d2c74a63158531239f69613dc1a0779d31568c2be0ad8799271c9c6617549b394a5523538d56a3d49c7526a90e5688abe271a819526cfa6614a90e568a602966985a6138a9a2cf87eea0e82d252689aa032985659a8146437690fa0e8ac252689c25fe98626148b4a0b48fa63bc89aa980984e615966a61687ee0518a9643780ce210690b20ba85e9848f59962cab220a5c5ba42a58a716a101a42df927f684767dc690735ea8f1a40c3120d268ff9d0a0b138dcd0e38d68fb354a50d9cacca615f66e303a80fe0baa52197dc94a06a65d72b38e520ad8b8e3e4a4062bc8afa2bf8a8e938a3460d2655335da8f1942cbfa3b48e12164a509166c2ee95443eb01783ea166a2bd954c07e081a7290cde74218f83356e5cc1a12ca67d6d2c2b66e054b72d794b554ed0f272497ee2918f3554dc07e0a646f31dd86f2426a551431ca9e25fa6e2431a5f54b8c57a4b8918554ce74290f55279108d7271455176e5a74283046f33aa86ee64a467f3aa86f20c0867d503d1d647691e68e6963a42f86765038615540cd4222ea65299c54f73478f9a6d254eb1ee946b2c89c4120cc83254c5447291893920cc83251a836251154b7a3e9c21503c4ea1f4483320c94f6503945a53a540f503953a5fe95363a98abe3e991c65458bae96694b625889aa540a5d6549483320c97fa54d54d702e83f920cd40e54e8f7620c865a53568fb3ac8e529d39cf23c568f78b58e9d503cf923948abe2e0a8362bc8afa2bfa4e2511837a50382b60d28a8e966a345a3cd0a63b099f920cc832535d40e0de944520cd4ea1d0883254ea4da475a39a51194ea1d08eaa1b9865e535483354c8abe2e08e523e49446a3c90f60d8946a0dea8362eb940e2bc8afa2bf89620ad8a8e938834a20c894a34c816a24d9525a3cd4ea51187423aaa39a1b994d6197837a50368ef10b84d954cd5320e29445a3ac93245168e71bf87d19c2d0364614fb33af87223c8439f3ec839d95ece523d964333de99fa62f516b27b89f22c38b1245a631b30c8829880c8de21687f17f0cac22eb5f23249898d7c3ca6618f9ecd7c1cd222455ecf1a9840202d8a8d2e6c5da2e65d4f8c683cd752e4321ea4b0331384062c05d479bfa70a95e433300b801e042432f0cc9ebe0ca832e764840677543337529d460cc9ec1752dd4a0cc9eee1019ed9752dd4e1019d4916fc5be8809f0617485b67c35ebf0ca832e75a45bf16f9ebe7f885ca7ed5ebf16e85d67f045bf7af9ec216f9ecd7c1e2027c185c67c8620317685ce170a20198cc02e007810138cce3298c84b61229d5da38e1967f3840682668df37385816b0c0626b080dda36c3e6002843da35cb220d668d33dda821a33caca1fd805203b88a5a32c5421f468c7920a75b9d6892da1fc19a26ca87da30c20a950c30e0d249af26ba541926c2ba0648349022c0fe2b28b621ff8f2a26f808a229827292687f5a2fc38a0e09411a2ec3820e294d9a2dc23209868b3102841e81d657353ea57253668afa2ba8b27b485ba7f168b317385b67c468af7f99f26170a205a2adce6217a24d17ec5fa8b068a700c803e069423b167947a08e82f9968cb2e2cc8b3a5ce577b37ea5a10d9c3665de5ac36b083c5a28e7420fd8c5e186689f04b84619d8e762153855a617689b1e48316930a2e22a299c60d66897472915667c689386fa0c21019ffda23c3d6604688b04b8451a21c9f627a8299a20cdd6168687f0ad9caa0d282260c3a3a997eceb23e187b9385cb6697e8e163c5687b023805a06e80dda1dcc02312a6c9a0ac01e069664b992a829a06c38e5265b5fa069b5d24cd0f27248931a1cc3d614f686f357a4e5328dc9243c8d423288f35212c94e255884a068686b00b83f9a19c42299f664ba19a64a1248496785664ba199de612aa649a19c4ae12c849a775682ba19a82a75884b6992682b128a829a19dfa675e849e7f6590f28085da64368631a7a5213e2ceb22d78f8a3c7685f3369cbd6d2c7266d2685b3928f7a90868572d98eb23c5685327a89f238e493324d8932291a4b1a13ce528b982d22be8d863d6684b20b8e6a1188cda) (ReplayFast.packedGroup 6 0x5ab5887a2998860be988f0a6801aa0a5887026833206950db20d87ee22e886a436892d620cdfa960587f61f87de999587f2aca49d61ccd2236f586f71184127d258577c982de73957939d0a079328cca25a394aa5a297922728d1a2da985561ae4022c69cb1615d856618c65a62458573e688425a4929a4a78b8e09496726248ace59a877e0f595161e79d4a1538ebe0c5819a9cca0763c59682837820635089723a2a99a59e57930ad9891328d68e52a968a5a4967e3e6979259b865e388954e2a88ca25a0819a26c865691a8a662a18a8a45989523a78af62c6a78d5e4c392553979219696715e4d6920e4954e0ad82521838e4a5e496761879682066a4695e4c2526e0a2ce59a819a1cfa71e5a04ca3094a706451979259c945a59a96763ab8ca15e4c252392966a5e3c77e9c7461f15e91864789156476963a1dc8e4a9c18a3e187578b47790fe93d568f5fe94a92eacf962ea42830a08a3152ad68e0e298b6a0e94a956dce2e0ef54ab52a83825a351c34708151527cef252755a70ad879e0d3549f59e8382a0e949d560c37aa63549b3a98e4a1dfa47d511c7969c853334cc84f2141a1454ccdeae13b9e814cbe366a18509b3928eae906909a3d152472daa2dd17ecdd617e52432be8ce1471c2a2440472f421a2c918ecdc22728d2d0d6cafaa0d4253627863a1978252a6095b5094c63a197835a094989e4718f6e4cb870a4cc837a49192421cb5333394a4ca1cd88422e489c61538abe2b8a84e81583d60de95a54cbc8422e489c61538abe2b88e524a696724a783d61cba4ca1cd96761b8a84e815472f2af8e522e98afa938a7d23558d4e8b58e9e327a7d918ecf6e47182520d6a2e6198a83a15c88422af8ae23948b8a2bc8afa9388d56357863a15f8d76a06463b2af82ea6158ef2948435b09491c63db865a0d690dea5d95810d6cf6e471882e62786561cb82522e489c62af8e522e2a98261a863a1cf875e1d1a57a3d7978a2be8b122c882ce9db8a8e8d1835918ec8422e489c61538e52a428b8a437932e18e8636a138b922718abe815a1026ca85161468a8e7a1a1a68d189d297d532f394a57a3d7a1922be8d8692150df1e5a7ed094d89e094865a437425362782522b390df43795b63df95b1437d89ea618f7ea5c500b1fb90dd094d89e4718f6e2b882522718f7e6184ae32e2a7369d083472c4a4e1094d89e4718e522108f6e62f873e094a83e1e48d321538d5e0d18f7e0dd97910d1d87a5e398a20f582aa9c0853e414904a4028fc258e83461888ae2511532b15e86ea81e85a251e8dd67b69f4a176a0ad094d89e4718e522e288423db854e0948f7e61f98860f5932a3578d564cb86621cba68a6b198714cbcd5e6298d56353932e4cc8e528b5949a3a78ca635e988e25ca0614cad89e3df91c690c8ec24ca865e0e495b54cad88661f872e9a298ae61c4253210854e4c9932a61e98b662083d61b89b52938a9423b082521cb986e62bc5a290e42531978e2e180860656c98ae7b682525a25b5362d98821b8932a4c98e523538d5e3559b528b590563a785ea35ea0556d4d8b662086e261e8b8a198872e61b9ac76b1a05615e857281ea6e208e58bf62791c62108f6e2aa9b523df98be6205b533948f5e3b08aaa95e93324cb90a673a8e9e38aa5ea1cba99261c58bf1d18e523d78ec22aaa57a4c9932a61e98b64299cea0f586e23a78e2a1cba09562cc4227d34fff0f58ffd19ce0328158672814589f4718f6e6278ffa2b3865a939a3ee21098764a6929e52d8e528bda4e64a6929e5a2967259aa73e73c83d6153967e3a7a44a99d8d7635ea06162ac37e59f589f5fe8ffa5a298930e4954d61dc6369cd55bb15ea17d52bc08620851c76d491c63dd94ae3fea83a0e094a952bd1c63dd968e5fe9b51471db525fe8f6e6d4a9a22af91c662798be624969298098b22a587ee0de95ba1979fc261da83a25889aa37e94ae91e98a9a68db523dba5996d4db523fea9a23de9691a68db523fe9689a67c2ee33488ada66daea22c8a6a20f8cce40f48132d88811927e6663878b66718a49d9eee5be167a07d8e9e3a6185670305a816e06094a66288d5e9c091662c6a7b9399c3f69cd8e6671469970fda7320fc8be2006a2f13ffc76a81f4323011804e0c8a5490b8cffe0b85d0b1d09d0961ac6fe9a298690c1c57a0c1699361f98861d4a68a742698f0e39425a62cd4293069870e498b56d4db523df8f7662e69830de968da5fce0e73a697b2be8ba5a5dc36255369730de9689602c08e21780de96c8bb13fbc68617a85a1212c84a06a4d4b6028f7e60143c331389260618d4a42a8fed01dc0760f0696f02782ea04050331038c4a0259031a5acc4a3ea6967020a525a58cf7e546695f23881e653f695b3478fb1a55cfde056592b1b69929955caba267a55694369530de96d5930e4c292068ef339a8eda53e4722a3694b20d897624d6477350a475a3ae8ea67c641f907915d423cace42350573949055a51cacea50ce52)))) (q (q (q (ReplayFast.packedGroup 6 0xd34bf30eb801e011812e8bc4be3a2284520c483512ddcc1a9a54b4f29c8b250f8c3e24fc4b2b525948e3dc94912b6ce06516a31d2b5d6420f596bd290c85221349379ea9a76551839258b49332b0a79523ccb5e3af872296948cf9928841187cb664d4432735087623d0429f8d08a8a5fd404f93d90f643a8b4e22e8b761fba4c23eb832623c402b013829e18780290a0cb420a0429f00a8362a0e8a410a0c6fe483402b00a88ce013c04e0a7828224c83824af49330a793b20e092dd0a7c28248293b247b837a47e404fa0e8e720a0802a0138f2e2e38bea2f8803a4e1945a4dc9346358840235092f60de92822b382b66d2a67a4c7854e0f5a06e39f82066ba404f00a828201393baa0e9385013c02aa0e93dd00ac29e00a804e4eea2f5013c2824e39b660e4926100ac28200a804d0e1ca8a7c3402b00a83860a7893639c8f7a2fc8e4a2ca893225a8b322dd8f362a882a22dca4224518ada44b88362b54f3724c8f362a7896a2cc8b7245190f26db816a6d2924d3cdd24e68a93392fcc93251693352cac73e24c896a2cca5c28f7924e05a8aa22dc914643c9b6e2b5d37a4ce493325a8b323508b3a3a98a369c7a4b21cf877e970816a24ca8ea451906e9c18ac62a8a2de8f7925928dc96a2cc8a3a2918b7245497ed24dc28239c937e2ca945a4d893ba4cf93ae350877e3928f7a2b58f4247791e243f91562dc8a362a8893649a816a6d24b2b4de93912b5cb922ca8ad62cd93524e64bd33948f8ea0f4b3b2cc88ba994953a3cd914628e8b710e1c3960e148af2b188ad0e1c38a47e402b0e5802a0e19aca47f43870e1802a011803a4ea92890e1c02a0a092be0e1920900ac02a0a0804f0e292bd00ac29e39c87e627b9b8e4ee93d25168b922ce87e627b9b8e00a804e011803a2f4838a4a4930603992a61d68e4a3a9a4b2a1692c62a89b2e48d4bd32e48b3a2fa8bf22f88bd24bf93764d292724a19b666cb93e6a4f939d49ccb9249c53d33de8f7e4f953bf1c2a8d14eece523e3a4c94edc9da7f053b3011803a4eac1a66d253a7452a7054e8c3d6151a0314e6d3d24ea95024f9536784ca10a1249f7d4b9e02a797847e85a52df4ed92354b3c74664a52b72729f054abc7961ee82cea354c8f2a48c8d4a4c9724de92c54a2d1ee0df91f938cd3a238c52772be99f9489e0ee835892679e52238419f967dd847275b4b3b2ce92f62d48b464d9506f1f7939a999939d2cecb362ce4b7f2c88f15290c37247e42832908b7e41b82820d892350a0c2822908b7e0dc83623e99fc227691f9481d0e644588ee3b78a050a0c2822909a0a2df4a430a0906e39c92766d992064f78eae2e39a124dc8b764bd830248893a622e8b4e197935e90690a28e78a422ba52234bd9222197935d488e5ae3dd9a9e4f4520f37e9849481cb8e6849b660ad802a013804600e97fa48193064bf80e627093b28b982d219e92ce4b18afe25891de22e88360d290fe8c452076d997fa4a28b8e6848b760c092260e0920e22e8fa6a0ea602481922220ca74a19e520fa0e920d489e83a0e092254a2ceae3aa93e549dd282a0e92360e091ed2dfc2824c4861fa0e91fe0e092910a0c2820a7c3760e292910a0d06e4ef9a2241b8e720a793ba3aa8b8e2b382b699e82824519c922df91868bd42832cda65e0a08b9267c838a25892c66aba66d0a0cb369978b8e684838a2cd86e21f7802a013804600e93064b980e64b1984a379828228992ae18792cd0a7da222e3906e49d93e64a19a124dd918647891560a74b3b2ce8b2e4b7429f0a799f20e292dd49dda2241b8e721f7a6664ad928a49d8eae1d3829e67c9146724a67249352b739c8b8e684802a013804600e92b60e280e54adc7de999802a013804600ea3660e292b58d9c7422e48a922cb838a99b93063aba85a25889726ab92c5688cf7a688a2f70e29305688d06e4efdb664eec38a48d50fb1fb8a9a930a4f60b790f90a7ce7225c89620a79a224e753b70e391f94ecc9ce688520f48389c32af89c14dec9d66884a530a88a5246153671f793652dfce3e396937a1d38b7d4d9d3d299993c94b7c7de00a804e011803a4ada6664bf506f41b837a0e3a83a47e52730df93d141bc39241b4e7339c92de49c53533afa2f54b7c37a4b7530b2a686fe9da502f3ba88ed39cd2de4c2a3664ed8b822b082b699e8e72396936539ce3664ed8b822b082b699e87de40b93b26cf8e72980502f90c93be1d6a3664ed8ac20ad8b825fe93ba3dda67a38fa46e47591be40b8dfa197935140be4324ef902e4b7643390c9b670ad9b6590cd2de4c2c3624c263a338b82818d9c38a4b762f72e3831695242832ad82818b7ce5a2e382ce99e62cb2c48b062a340f703d8229841e2ca125847e84162cb776846a76d614733282656c3cafe6c35eaf95f8f217a0cb665665b532d68b9d6b1cd168e858bf42a90410f0ccae0f058b707e886203858af2af8f923a758a732c9d15628cb36a25a3b10b8ca960b8a481627d6a25a987ee) (ReplayFast.packedGroup 6 0x25487d60178586522948e40789729d949e3004850a15b9ae51f6c7c26c0836e66c805e0ff9abe1028092161901e3f287da06d80d603782de214885a6969afe02195251f6d9b20db850a6b983fe6af840a01785864088fbe4078dca1f09b0200484662c48b0e27c89ee27a8a6a3648d7a6c29b122538ce2306933a9c59bf23259afe23591d11f0c50a6b98daa0dbdb061f0836e66c47c366c805e109858640891424078fca303850a6b987c26c087da3619b111f6d9b20178c0e109858640891428de47c321880de023809268d9abe8d88c42320450b66c805e004846610785864039022404a352450905e1f09b0207f87da6c48bc215a9abe1429af673d9b0630389e11f6d9b21f09b02017841e161902245087da27f9b051f6d9b21f09b0207f805e10785864078fca27a8c521f697ee0ea80266af80920378852216a31a6bf47db1508ce91f0d9b215087c21f68dce6c147c366c841e15080121368f2635b9b0666c9b121f097f51f5d9b21f59ae62e78dee6c187da3c14f27004846667d84da35ba6826c447db00487da1364f0766c87d66b9805e10785864078fca3f7801211999f607880de038800a0de81511f0c05e1078586403a3522f087c26af9cf66bd4def6b98b9e373cd8e33ac4da0044bc31409a3d2e7c05e107858640891422bc8a566c08b9e62a89ff10788622ec47d71f599b11f6c9ea214885e6bf89069e447d701799f26c28c1a1f59b06109858640891421f68d8236b9b126c089e3311a6c91f6c7d66c199f26c28c1a2bc8a562e78d868de9b111f5caf22958da636a8b9d161c012119a2be3088c0e6c68e8a6c1436f07799f5004c0120db989a2bc8a5636b8ba1004c586004836e21099f612c84aa6c28f066bc4587004836e62b8de66268b122bc87d61618d9a3c947d73a4836d161c0120db8f066c298ae2c389ea2bc9b0610384266af99b204f9a5a161808267d9afe24784b228088ea625458704f80a20ea80120db8f066c289ee27d805204698ae69685da0048c2267d84b20ca98ce0e5968904fc9ea27d85fe54d40130db98ae6268b162c389ee27d8af23a49b061f680121619b0a1f589fe6c08bc2278840e1099abe66c83aa0288082014839667d891a04f88e608194a12f0c58666649e330889e127fc36e36b98991f5c586626836e3a49b061f698ae308839a6bf807a36b87d5278c35e64a47d76bf87d66c29b062c389ea29a8af22959b02228890e21588de658988a1fc995a33a8dca44e45870db8d9a6264013626836e366989a0db8e926c187da62b9b0a4f88eea6bc8586278801268247db31187d9278ccae1f6cd826c4458727a8dee3738dea6bb85ea646401341998ae3ba9af20db8f6e308839a66889e227a8bc21f680124f18dfa4d68f8e17a85fe195865e4f69aee696936e49f858627f8a51682d89a0db8e926c198ae3088b0e27a8af2403917264a842666c8c7a2148dae6c088566bf808293ca49164adb9667d53e36c2992a52a436f62b989a6829a120db8de62958a6e6c78e9e8ff8d923279b0a3b78d7a45a93e24f3436f62b8de66268b1229b8af2295836e3c55a1362698ae2c48a6e3d68de62958d7a3a75a0b2bc8a562e959f32bc8a56366a55962bd8ae6c68e826c793b26bc825212a99f54ecc6024ec58af62b999b6c2992b12c99f562bdb1a0948e826c7589b6b9989a12599f5626dae6626884162ace926c1589b10884061079b066af99b21ec86361ef9af561fc6661cd57f73a49b1d5fbc9f227b8c2a94e55af2809b1954ec08e07380dd4eccf124ec55272c389ea2bca4f220855030d29d451afc7f21af898d0f0c1c60f054b711b9e15122e68652d9daa1229dd552dc4b6123a1014f9d3e612584a611c9f854f9d3e675e846a77153e711d849a75753d3311805e1098862973a2bd4efc8ea6e753b330da8514ebc8e66e941a383ea2ba1069d2900ec03a01181a14eaca968e553934e49e3a8a288e68a4539f216a95d4e6cb8629a89462c953934e4a2a22389e5d4e4c8de23a9e450facc4e0fa46ab1ab86a94e3c05a07980dd0f0c09614b811e0f0502739890254dfe33aa2f95720e593e94dec81e946a91d4ddc02a4d8c9aa0b44f973e594b54d4cf86549520f01e920d2d4cb524ef534b3e6987d426c772426534739aa9094cfda9e9cf533b305a2014cdc496a19531f3e4a84d4bfcf9a6664c8f2cc8c8d1fecc261fe4f9f3e7a3d93fbce5262b4c1f1898fed232c8caa3e407730780754b7c13a9e24cdf04e8cdd469cb6246952c769980294afdaa600a52a78d88bda099529300aa3f94a1cab694a50173dc901549ccb428ec526b2d8a7c9498cb5e96947fb01e87f91ebc7ae7b3525b0ada64e90d524f3b3a4dd483cc2694c83c5482c0a29b451ff306a2bd17dc5f61a6823e8c751ef56b98aa626512f17085ca80b48172d8881541be52e87c4f3710384068769de23cda1e53ebcfae41b9f9e105a00d41bc40e101a1cd3ebe0d281884227d54f3712c825139ccb8e2c98a72)) (q (ReplayFast.packedGroup 6 0x1f18242373e3aa0be47c760582ee15f856e61e83b610c9f71184cafaa0d86e63ac8eca1cc89360e2865a1bf8ec23b285a25ef879a742437f2c88afa0df86127108dcd1d2c25a55c4613196837f1cf86121d1874a3ac8eca1cc86e61bf8ec21689d0a2bea8360df474b3ac8eca1cc86e61bf8ec2168873e1849d0a1d28b222bea8361f1437f5a695be0df98c91f1e466585838a5ef46132bea8361b986fe3808f023d28fba3b28ec2168873e3ac87322c88afa0d3835296f8a8a0ada5e23a08ff618487c63c94ff71f1a2053eec74a3b28fba5864f4b1d28eca3d2961a0d68fbb0e297c53d2ce021cf8b222be834e0ada8363b28f4a5c3994e0df95e13d2c7521b98eca3a887c64c295c13c0c73e2c88a660d38f013c9cf663c1e4ee82c4f033b29799380c74a1cf8eca5b897b62f0837a5754bc32c8a4651d2ceca1d246e72f086e63ac8afaa0d8ce937bcf563d2a239145c516149a0a9373e83624d4ceb0e283625f646e72f08eca3ac8b221b98cea0d382b60de95e933aceb23b28afa3d3838a0de995290195e91b9cbc20e28bc23b28ec22c89c421688eb22b687322be86e615e99423738f4e0d382b633a4dcf9018ceb0de95dd1b9cb227108eb22be837a1b9994257782b69018f4e0d346e73b18eb23b28ea22be87421b9a1f64278f4e3d5963a87f861632198f290195c9321c52e1469e8ea27a11d2f0ceca3ac8ada1cc8ec22c88afa5c58bc216896fa1d0857a87d8f4e8818cea58c8c861f383922e5839685c957687e944e083979d33aceb22be8376321e8365d94bc32be946aa0d8eb29ec96312efdca2106a19d2e7c4267d24adb1b5a7a1295c70a1b896c127fc75a27be3c2936426309893be6ec49e36b79ab610299e1243cc1a7538cf51f0e7c205947178d7856919ac1ea05945870eb89f227b858517cda861089b6916ac5aa108841e67545ab66a842a6a84587332a40d160cc66a1aa4a10dbd6b6153966109ac9ea29a8a56a00a79202088b1098c8e24eb423327c89ee94f407742a8d45004c4f69b1400f69c800e69689e20db400f01c826a6c18c0e0039abe1038c4a0d78585003c36e0039a36482a6aa6c486366bd85326bd836e4829b1201d9b1a01c826a6c18c0e00484662c58b12183862a6bb86ce08c85c20f3900e419913e0e9858219a8bbe6bc8e021809b1e3c08731003c0120db80766c68716026826a6c1800e098840e0409abe196a6a9098c072161901e372901a3fd800e16a9afe004836e01d9b1a1c5809a09a9b06303810204282da21487f267d832a23a9b0a4ec9af21739642a2d85f26bb400f1f085aa6bf801201d9b1a67d800e23a9b0a4ec8d9e134400f01c80120db80766c6871600789fe161901e3f7901a3fd99f60ca8af216a84662c3890e214816605881ea0039ae604496520b6891e1339af2173826127fc26a6c1836e2c58a721039abe203a6aa18d834d243c5aa6bf80120db80766c6871601c826a6c18c0e11989f61fc920e372840e4079abe0f3880e16c85c22b69aed1f0c5aa6bf826a6c18b0e29a8af22959b02228885667d89120ca88e25c745ab004836e01d9b1a1c5807209a9b06303846627c89ea27d808293e8c3e222a36a6c088d61f083ce16c85c2173a8526bb9af21c885a91f0c36e020826a6c1901e3f787c20ea9abe1038b9e48047c31f08bc11c5c20613493b2136407701c826a6c18c0e0db801211989ea2bc8a5617683ce4078fde372807606d8716081820a67d84da6c08ba20ca890e0599afe23587db020a8011c5da3601d81b6004846601c826a6c18c0e17683ce4078fde67d811e9ad4077004846601c826a6c18c0e17683ce408914201d9afe1f689fe6af840e31287152f0c36e004846627b89f6026805267d811a0564b9f0db8082026810a22287c26c049ff0db8082028810a2229b021f089ee27d836e02083aa02880520468012119826a6c18c0e0f3901e3f7815a67d47db0db808227a88d6924a8022229b0a6c088e667d4147303840e3214077004846601c826a6c18c0e17683ce4078dca4068ff60db8a028dd807621489ea051883109ac36e004846627a88966bf807a30987da27f9a5a3a29b1a280883217683ce4078dca3eea37601d8852051c1120b6826a05199f527fc7da0db89ea2259afe309807a004846627d82ee01f829604485b2214889e0f39b024078dca1fc88e267d47db0db89ea2259afe309807a004846606d99f62789a5a1f69af213485ce08182120f39a366c0901e04788e2a5547db004836e1f69b0236387d51f6c36e2789a5a67d89ea2259afe0ca8b0e2bc896223889121f6973a18095ad278c9ea27d82ee01f828d243ca028dd807625f97591f6c36e27a88966bf8e8a6439b191f5c21213647c307b99f5142c852044436f2c38a6a2bc8a5666c836e1f09b021f69a3607489e21428c2a30c9b0a2439afe22988de21694fd142c36e66c87d61029abe31783aa1429ae63648d7a45a47d727887c26c099b21f69a36074808e29a8b0e) (ReplayFast.packedGroup 6 0x122cb1a34497f111cc48a5fd981611c94b5605d7f684e849e77157f712884a611d9db1385c292a018e155e4c00e6e285266904eff3c48efe5e457ef26c89515edc02601282995e4cde29054e175fc8e154f9c03200682994dcd3e64dc5787114a88a5ddc1360d255e322f8d11577c46a1259dcd575dfb2846847e77b53734dc95d612c9851575dd621209da9566d59a77655cb007a609570dd867ec84727e255af324903d2bbcaee2c18f15566de261269d6d2d6cb5a9e955971a7a70d3d7ce523d755379198afe9015527394835a3d754a35e1977551bc592378546b05da4754f8e6de9ba43670d996454f6c82628c53c7a29988d464cea619e919288453bf73c93594ebc75aa1653870ad82f94dcd3e67e9a11211f9de5184c6126045327565838e4c9431f1168cde72f831e2c9536f4db93727dd848e75b537312c848276d536f7899ff611fa1494d7c38a0e594254d6cac63948f8e911533b15387d10efdb3e5f983bd4c9d5960e4836a51b49430268942082927d305cc1601b87f149fc12e069516b2b186621808e9d44ecd7a36188b13dacf6a3608f5d325cc0e109a2bd278d73e0e49565229ccba146843d098c47e1219a85036ca8e2bc820e2e882062c389e2229891232580da68699a66899a162379169036e2ca2a389e2081820e2298c962c38af2244856e2e880da094913a2e58262639995e49f9ba621699dd49fc2523db8b0e12384b200399c62538f5a65d99823509ab144ec20e6ec84b26a640db0988af22e881b60368da649f9b9e6739bae217913949fd27e6729ba2218913949fd16a675885644e516b216913b657838a5c740db0989baa6789bb66f3806e4ce885a435995e3f88fce0e4838a036800a0554c970838af215b8ba20818d9a35ca68e3648c960034ce36578f7a6594c972c38af22448c9668699a668599ea68b9a1e2168b961099829325cc96094847e66a9a9a6a5885a2388b966574c976ea9ab66789bb66f59bc611f885a109a681278ca8e2bc820e0818b162c389f227aa67a8b289e22468d723648c3a340a41222c882a006801e00981b22fe834e66b8c71278c56e081820e2788c9609a927e003913a123847e6aa4c972c389f227a8d7a3648c3249f881e8da8ce20098c95278c56e2bc820e2e882062c589f6094884245a932622c83fe36989e14c9c9ea52b968a0be989149fc9ea0838b0e2bc891a15b82060998bca2078ca622c516b0e2a40a473932692682fa062a5fd44ed9a668999ea12082522109a2e1098da668750673828de1417cb6a246501b2ac8a8d3fdcb629134fbb196a7a9135c4d671682513eae5e20a44f5737b959d3d3dce27398ede7364f273b08ec673aa5d13c0c57a37b4e03006a4c537bc76a0f5a3a519fc67e71a4b9f2ac8b9d00ec7e200a92be00e8d5e2574b9f2e78e263a74c2f5bc857a5c34b9f30c8c2e566437f00881090d6ceb20df8b9e5b6835a0e2991d2e7cb223c98dee2e78f4e9194b9f0df8b9e2be8f2690198c20e2969537bc35a0df8f022f0cf4a5b54b9f3c98e023b2837e2958eb21cc8b9e0d68bc237b8f030e283625eb4def2c8a4660ad8eca3c08dee3b18b223d3834aa2ea89e92683f274c4bc30d68eb23b287320df8a563808f022e78dee3c98ec62c896d63d282b62f08f4e0d2a89e9cc9d312f0cf260df835a5b58bc23d2c3765844b9f3c98afa3dba4063df8eca0df8e023c08f263b08a563ac87322c88b122e296d64d799024d590a62b3a74260483d6153a096828a0561e695a2a2e834a0818b9e71a4f270df835a3c995560e295d13c9c37e0d68392a544f031d1875263f4e032bea8362c89c42321c65a24d49c713487c791482511b9c09631284fe3ea4613605857a607437f1b986fe3ac8eca1cc8ec22bea836184837e1f18936271865a1689d0a5bd837658549c724d8eca19687991f1ceca58683765c4437f1848afaa0d86e61bf8eb23b287322c88b122e29c420df96e25c48f7e0e4955e9198ace3d3964a9d0a43e5a7437f3b28ec22c89c4216886120df86e61bf8eb21cc87c63df83920e58dee2719d0a9199559271cb227108ec63b28b122e28f4e881857a5a6955a50c8ace0ad9caa9d0846274c47c73b28ec22c89c4216886122bea8361b986fe3ac87323b196f6742857a3d5a1fe5ac8c8681e83f29cc86620ae8349184c6e63ac8eca1cc89c60cf86121f149c73b2838a2bea8360d886125f147c70de8b227108afaa0d86fe3b08eca2c48b8a0e283826499382579938653e8ace0ad834a9d0981e634854e0f5a0560819c6a429867f2e7a0a1184cafaa0d837e1b986fe3ac8eca1cc8ec22c8861271085a20de838a19f9d0a91995d919fcafaa0d837a0e0838a3b28ec22c89c4216886fe3b18b122e28f4e3d587c619fa1fe881909e1f3963a85c8e021858c8657194ba0ad856e0d2a88a75989c5380d5da6328ace32197911f1ceca3b08b2271085a22bea8361bf8ec62c48b8a15ea5724da95da4dc98ca2b382b69d09caa11890a6))) (q (q (ReplayFast.packedGroup 6 0x54990de3d184e5437c73a99291cd41bc35a67e8f8e5499876357802a3a28d6635e90561a186a23c684de11c94aa09488421c29fe686b840682c499f00c82b2948403b3e38e522f4a4ca353803a2fe838a4c3467319c836241b837a0d699fa34c89c22ea923a437899d48ed06e198499f3bc899d47acd760b4499f561958a564899e563506f0d8837a41b8e2a3848382394a83a2ea802a47aa7722bea2e541bc37a1958f8e2af923a2b8a83a4948baa00a89fa4d695ce67d81124af906e48f926e49992566fc924a0f581760339c1541bcfee49d8abe39489fa3e389c24d6937a2ea802a415a942a4185ea353a6464e584d6953906d4afcf8e4fe93f650593fe47a93f20c08eaa4af905548ecbaa00a8abe3e38e522f4a4ca3538d562e9923a8b58af256a52773638d6649da485573cf8e17b9056009804a0a355aba058f8e394a4ca2ea802a2af8b8a3fb9bd2429803601282d64a446730e08671494c6de1c095ea53d95a919ccf8e19c9526494879624d525f1b786fa5ea525319c9a660de95ce0d699fa357802a2d1977a69d8de673c925249798964955a770d699fa3578d324d6a7f20e295d257d95ee26795f15decb465de8de60e295d25769896579577b1cc89fa0a4838a574977a69c589709785e119cc67224d403b1f9803919cda664a286721c0989653d8ff9625c37a57a528b1e5989519cda6619ca3eea1ba4e6388a60653d935a98498763fe837a0e295c657695e656795f657ca76257b84320f5896680c8ec7361a04119cda663e3928a0de937e0e295c649e95da56783d6153867238a8e121808e8e73a8ae267ea05615ba85e69d46730de838a56795c657695e60c095fe3aa8dee15d854e0f5927a4df8f8e39490568dc8a5e2998e9a72a867267e8b223b1834a118a73231c9a7615b9ac636d5a770de838a579a40a1cd843280e46738dc8d569cda2da6a586723b7a07269da0ad19cc67215b8d721cda0a519cc67281a9ac61cd5a9782ca07669dc56e1cd52bf15d8ded4a2d2be4a2921d69cc37a57f5a673e38e529328935267c25e930487f3e48ace3948b8a0ada5d67f0a406274899e2bc8afe2a3834a21f865e4f1d3c64c85a5b8dfa4e1690c6de1c2995168fc6fa26b472f2c58349178c57a8b185e241d8a3e28e872d68dcafe0d25a2ba239901688c65a5ef5a1f08489154fbc3824fb55cf1b786fa57350df3e490dd4fbc3624fb5a1b10c9ee5685c7ee7825a132b18e9d34acd2a8fd55eb1b7870a57a57b31be870a5ec5a0b1be870a64759f72d7a4e63e08eb2388a78e3fb59f32c6a4e123cceda23c968d677c176a5240bf06480bd675c4067f459cf01fa356042578f5fe975d491c83e3584dbf36f8d61253cb1e2534f27392978d2c7cb1a2c786c1122c99a4919c621224e5f3c98e5d672e85e93859b30f5a091244cafa2c6891166bcf9a94059a7026a6f9668cbee01452b72728d224ad8896371599b27292b615ba502225822952dd4b6136597b0d699f9656c71ea07592b348a7ea15b8f471a284d92b7cf462928ade24e48c327288c156bc95e00a48c33468f9a72c8dc690088c256b590ba2686c5157c1421579dd5625cf8e19595255ced8965cea83a65e573b0e29739625c8320e097395fbd7ee6259fd612d9d75625c4ae12c9e115fbde4a80684aa898539b931810d192c646192932d4e1c64218f932d4c8cac24e1413302c8a6a2c9939a04c4adb0ec860a2b693214e2d7ee4ae870a4e257ef1b886de4be51ef91484d22104adb0ec85bd295c6fe2b649af29596da1b799090d4dce67f9842689a4197666995a066851226c89ae6438d5e3568d520658026088856e35c8d82928835226991ee4e4837a5808f7657f53935da8f765d951ef3de8f7e0e2976d269d03e3c643530868e32020a4ba4e491ed065c9b2066995a2698a865fb8b1a14481962c7957e0b3990e357879e0d449a726c819a14481960ec990e357999a65689ae0d283562c7828a2699d4a64a822635c8d826c398960e2837a49e599b06682b66438356357865a752595b06689b2088856e65682b606689b2088856e65699770b38661659e7361a99165658cd5e643595b6e0872964ac02600d9927196810d643c19a26c89564598b1ea1141970668052947a4d206558974aa92fa4bb93023dca8ad4d9d36662584921259e1d625e63a86a53677f89fae1279d8111bd36611b847a625446f11b9fd163fc2f69b8577f176a1890d9c6125df857a0d958cf3438d1a99990d2021a44a94958af9cca6aa085432300a85122e1819a0c858ab0248c4a96d4c0730186e5626e13e1439e7d605cebe1b2580b0189809144c7e660544fb6e484ee846a076144a1bd13bc4fa83084ee81344fb13a84fa853446f4d9846e7e7589784c846a86658931f887e62538029623ce8a3c6587b1f887e600a89b225399c63378951614cdb69cd857d607cb3e4ea4dbf36f8c5237158171f897ee00a57f75fda63e124849e76157f77889fe6125a1ad52dc21e9a98dbd) (ReplayFast.packedGroup 6 0x53494ca531883622e867a8e0892d27bd4e2548950e54b8dfa4ea883622ea759236c04e00e89ee44c838a68f88da667995264783023ab865a60f994215e8dee63c48db2c3958e19688d92c3cffe63d491f2bc8b0e2475133197804d27bd45a013803a27b930d437ce4a0c94b53159855660149ef0c5804e00ea3de561a49a0fc873e27b8b520e2865e68290de236991e60f998e63c825e350a4c265a80fe9ca856e65083d61ce94aa0539d91236da0a1c49256604854e23650df6109922667994663d83d60978dfa15390de15ba0727b582ee3a2857d437da0a1ce87012d4c38a660865e65f871264449ef013a3de1cf831692683f200e838a197992a682873a9d88702236871252a983e65090de63c48db64799023dd89ed1c0d84262e992265190de63d40e32eca5b203846df65198420f598f5013c6de2af903a1b7803a0de87023bca83a27083820b493625059406500940a2588ea60138d424fd4703a0e93f11bce2527f4840e82746df00e86f21c0838a2d48b7a0de8f9a27e95e61b78eae56295a22368e220a495d2097937e44c8ca65679276347856e9e751334df89fa0a495f257ba51a1fb9f167cd872a1f3856e7bd48db39695f257986de0c08b4627e89e6912959e57b937e571854e1958292574825e49da482347856e445912a7be913240188da0ce55a3198837a2d495e61d394f656795b2576927a57995c61e784320f5a9962f8a03d564ca662a28e9d562c37a57986de3e689fa56282ce1958292574825e4df9caa66695c6114872a68695b1562c6de2d195da5628de63889896574558b3e6a4022c69cb24df52771ca8ffa0ed9ec138dcca62b191b51c0c6f20de838a5168701135c72215b84d51c0c66249e92823e689fa38894f6656871e56c95f238d8f1a1c0814e33f90d291295ee9d19a151bcc03a56286f22d4837a0e295fe57495e61d387111bcd58a00e86f20de838a49d4f3f3cfa67234c990e57d558f1d8874e6344b530de958d1bcc37a4df838a69c95e65808f7619e830239291d657186f2902856e2d4558b562837a0e2945a576558f0e29601562d58a00e837a0e2960257f8282574558b00e86560de838a571960257695fe1d8870a3dd867a47990be1f4838a0de854e56755870669b4940dd0360c94fff19699566488b8e2b3879e651857a919a5be2c5859e9d08ffe61054e719694ed535c6de1be9905529c75a1d394e52d4c74e0c08ea61c2a39a46f8682a3b8b51342cd0a518c916246880292d53ff519828251853fb2a3869e53553f30e094194c3d30e4e5c3820e2953d4c3c3820e2954219794da0a094ed4afc36251d527719595d91c4cf761c28b4637ea8321c45257632828219798c1433d0ce19e52531d8875a56f524b5fa8a0d48fc7229674d2720d896643ca359342cd26342511b399a0b13dac83625991191e3ce6a3b2878e3da4adb081a5c1233c09a49f467319ca34121fde868d3a1011b2c7928b846731e48a8a92942331e483161b3403b27e8e523e3867200e887e197835a67e82322f58bf619697b69f486ca3fb8e3a7088d8649446cb0eb835a67e927635e8d764dc84da7088e8a1ce8ad908cc67200e865e0d68e5208ca74e0b4423300e931e27e867200e887e197835a3948f8e196a7d22ea802a3e5952608c868a1368739135df261f39eed08cc03a19c82323e38dc62738fee27e887e197835a67e865a9cd8e529f48baa00a8f963558d4e24c8ace2e2a4062bc8afe267a66a1b284e611688ce0cc857d08ccbaa00aa5520b4403b19c8ace3e38e522e289fa197835a54999fa3578d4e355865a08c8bd60eb8bf65ed803a9f495a23d18de63a28e3a4928d72135856e13886d248f44d71ca8ffa1c084d5492cbf627e8bd638e83ae4958bf627e8bd638e83ae136924949bc7d60be4f470eb80363a792923598d7a2bc8f161cc84de3d1403b1978039499c38a0d8930d494c3ae49492573478f129148ff9494c3ae4928722137524b0eb93723fe403b0d699fa2fd8bd6355836200e4f470eb873a11c8ad908cc672197835a67e8f8e549865a357802a3558d4e2b38e522e289fa3d1a7d2568923a3a78de673c873268f823235c84d615b923f2d183820e2a8ba53e989653b4f378b6a6a65dd44d715c9cbe13582061cb98fd135ce3221082520d4423368f873261d8d5e3558d4e0d68b8a13582329d38f363488b6e48f8b260c49b2148fe5de1344f371cc9cbe3cda4520e0838a5294f3763f8229135d39672f847213588427f98f3682c523b196802a2b38f8e3948b8a3298e8a429905627c906f267859d3d1c3623d148cf1ce88cd3d1c672197835a67e8d5e00a8f8e2b38e5241b8e9e73ca4ca54998763558b8a3d1a6e61969d465ec856e1ce923a0bb98fe681832a698523b0d482520e297be5e897ae437c3d60ed9f493d1c6721978f8e394a4ca0d699fa3578ace41b8e9e9b9952661d8d562e2857e3d1823263f9d453d1cf8e394a4ca19c865e0d699fa357802a2b3906e3a79cf2)) (q (ReplayFast.packedGroup 6 0x19794da1be85fe523411708e8f2e19782b60e29caa993865a04594d61e7a46696f83562bf82fe2c881920c880524d5936a4e093424c68eae3c041172b389ea2e382b672a865a9d0a64e08e865e0e28316561a49a00a832e01493564d0931a1be81164da85fe4f341173e681150cbdb4a8f78272918a32e08186a21a1832e47b423b19789ea2e38ace0e2838208e9542485921e39493ba4a2997a234870a3578d5641b423b19789ea0ad8b8e2b3838a993865a9d085de535823a1859b6606b870a4d593ce4e093424c683023aa8f024da470b3e389ee41546174f5879e4f79259177c2b69939caa0e283168faa3de6d2a49a4f598f64f7992261086de014854e1be8272918a32e081892d036d3c220c8616197993e646983a1be98ee1d4854e0f585de66585fe66480da653879e15ea9969ee40db665983a63b83d60ad8ace5619b4a662816a35080da14f973a414904a22e8fc258e893a292910117fc7523dd90cd177d93e60e98ee0f5991a1be93c24f282b62e38ace4ee8f8e65e835a6538ae23578d4e35585de15e903ea20873281e45770e2837a00e89364df95fa4a0927a2ac95c615d870a57f8e1e28ba6664d28b663e6808617f81165f8a3fe90d98ce385879e39688151c2c38a0de89365718576580870a3dd8ea61d8937e3cf91e642f933a56745772ac927a4a093ba4a28f8e06b95e657695fe69083023aa89ee41585763d549ef3e38e522058e2e3839cea65e49671d38611254c79e90d423b1978ace168a88208e947a2f380fe8bf93d906be3f206b494b3e9a60124bc68681548db3878ab2394a4e63e0a8563598e9d234ce523e3997a4d6a97e205cab23898c9e3a74713259a4950f6cca60f6470f09f8815179c5e665c8f7666442a72ac8e2e46a41af0a981ad1c0cd5e67e462302c894a49f43bb39590d23b4a48d065cc622a3413b3968ab227a8139045ce1e0ee8a26045418f0638195185c65a57e4613350978a99c42773508a36a48411728ba6660218b6627a811617b804a09da80517bca2e3878b6627a8b8e0c58ebe3c5a33e63342770ad9caa2e383163af95869268b2666888d1045cebe0c5871e55f811504ec33619341172e38b660c589ea3af8b2628ba6660218e1e2ac871e93a8276949a33e9f590d2045805204e85ee60545e765c9995177cace3558e523a7923a5ed8f4506bcf823ac8e522e389ea2ac8b663878a2e99981ae3c78e9e5f985fe21c82b60ce44d738c825112ec95200a43bb2e383163afa9310cec35a1ee86610a9ca2e3878b6a3e08eb234aa4263c7425f26f8c99053ca9625990d9049e542065404f2daa77900ec04e0a9833a0ee803a0d88ace40e865aa0e83824ff947100ec3ba0ce82a6013803a0d8865a049a6e60e2925e5eb97c65ef83023ab857a37ba725049c65a9b981262d18cea3e6838a75197ae5ef825e1be814e3798e8a12e85e641d907e42191262838a3e440a72512ec6fa75183b64738d1e15b84d60bb9851053c6fa3af8f9a48fa4023fe97d215683b605397ce329a44a2a083d9053c14e0978ebe920912244a9046420900612e85de1c3842e15d82fe1ea86cd0f6c0fe275a919049c65a0e297ae04987110eec65e0a9433b00e804e0ee836200e804e0ce43bba0e83824af433b0e297dd0abce563939ac50a9c04e0de8936a0e93ed049c75a1d997bd013c03a01388da0e08f9a71f865e1c089ee184865a0e294a62de8b46279a57248494ee48694da53594fa523909a8e7825e90683023ab82a60ab85e242790a237f8df241e963a4008aea17786160ce8cb604983ba0f68fb5184c9ee1c0865e3e69c7e0ad8ace2e3865a1e7a4660d5a5be2bf8b162c8816a066859e188838a18446233e6892d184d4d6563872a3fea76287d86227f283b618449ef1978f9a71f82b62b389ee196838a3e68b8e52e94ee536948e2c3825e1be83d6347a90ea4d872248f8af2546a7427b6a0a63349d9223aa0992c3c5723fe94ba53b94da523a7620ed83d66e0a7327d14adf053951927bc7021978f9a71f82b62b38b8e27e945a8f79b4a561873e05aa7320e289ee3fea762188825e0368bee08382060bea4d652b8ade2c383b63ff83d664d993aa62992d3ffdf567569c3a7d4814e216995d2fbc25e9cc816a96e8ade2c383b67d183d664d814e7584b0f60a9836a6298312b7d8de63998ea20d8966a3140db00a8ebe3e68b8e2da8d1a272a4023828e763a299ae36c80da8d18c623588bee518462364099166308b0e3928d4268a9052412904e3f0963a4778ade1884b0f64598c23509a2a14f47031978f9a71f82b62b38b8e0e295422c398f6648945a8f79b4a1be9842651a7320f589ee3fe87020ed868a3ff99820539d593ffcd1a7d79f421239d5924bcd1e15b892e3c549ef3e68d1ea43923e15b8af224bce763a2a79e2a3a34636d48db01382b600e88da270a83a3e99fc2901a59a25889aa1968afe919834a1cf816a197838224b951e537950a54a825ea4e492f2d189ee1c494ce) (ReplayFast.packedGroup 6 0x893a64289a84227f951ef37c973e41d9e22141905689c83ea08482068979eaa35ca27622389265d3450737c91ee86b850673951ef41d83ea2759e2237c973e89788e689c8d920d4965d41dde2237c973e0fa9076449a25e08491ee5fd968947bc3ea37c973e449a25e0829eaa084a1ae13996b235b850e89d512723988e289ca9668935083364a26941dcdf25ac9ce65ca9b7a6df965e03495721968ace54c96f537cc3ea276a8190fac3ea78845077f9841e59743eb141a1ae0fa81ea51243eb14183ea42090750facdf2420943e0faa3862738b568979e2241588e289c87da89343eb78883ea420de2214181ea86b50775fd942537ccdf2788504750e87ee20c4df3739850686b81e27f9841e50843eb50f85060fa84e637c89aa35b912689d86ca191450714185713cdc1ee50f464750a94423509451141cf365cf944a5ac85064119e226de9b7e415a2723678d72131a25e89da14274c88e2148a6aa9c3a24e88e86462248e6d415c8e623aa25e222a24d411cf365cf944a5979b7a6df972a47b89828978daa89a9fe62b3865a103a8fd141c5067884f379668f3641184e23678f45411cf3604483ea3d189aa44988ce6d24f477f081113cde59a73990463d18d9e4688f353d1de2289c9ce63d1a25e36a83520779421412ce7e7b3504750f9652033971d37cd1a237ca25d3d1c8e63d1494389d89427aa4fbb04781ba0544f47079943d3cde25e7888df323988e241d47af9a39ea9141c1de73943eb3ee8506a0e83e9192d55210c954d0fae59a980864a41283ea86b464b50f943a20c87ee8938df292494ae61593e90facf3653a925e88ea59a9808f461eb85720fa8112739864a4fa943a0349421192c38e55880ce55243eb119860e980a59a6de9b7e2b09fc237c89aa36a8d86893864a89aa276302a0b274c927e0269fe60d483ea7394f47415989e37ca24d3cdd25688e931e1e747af9809eaa373908250f93ea50e88321fba24e9249219141cfba49e85065ac819a5d381925c4904686b874688e87ae1e586365daa0b23508f451ebcf02850a89e9a99275141d27a3ee9eaa411a1ae6de96b214184f214384fe88ea14289da0b23cd8c662998a8a0b387ad411d71215b968a5ac84328509046485527b4859213196937d47bd27a0449ce648480c647b4f4713a8f4549ec11256791ce73952772f6a276100850282c52675bf971a1d696e1495d2565a787425a6525f49787461d89719497d69e1d396b9495c7461d496e1487c38e50f521b52b9855420c1be7885057554838e50a4dcf0ad8dcd414ccdaa274fbb4158fba420a83a414508319690813eed0563ee9081415d62e420a83a196905546ac1f2788512746a9125485d6f65ac965e0f5a0b29cda732458a2767aa8526850521354180d252351ef0329829473d41203395ed46ac1aa7aa913305b9442060942905bc16e05c96a9449d60e589941e06a912544ad62258787ee58a512705d9ea9440c7ee5c050db5d187ee5cc50cf9869fe5428c47e788509f482a0b13c0c4ea13c84f63c0509b332a5de10e8461421d4520529745420d79a1e6a23941fc65a5ba507b0dc943d41de2729e4a24d41bcb4aa0850674149057507838e55150530dc836a4fa504b07a9e213b5ccda3b550470b3978540cd00220c50077b09f1e12c9d51400cea61c24fff1049f653fed45a24d470f7f79e1a11fa13d0d8c70e0d84fc333b9e5d3edc56e9ef4f57476963a4404f47850a6a689d4f3f350896e05da5453cac8628664dbf3338dbd3c1e70e0874f0389d8f067aa4e2786385c27ec451300a819a1444e1772881ba7a14adf993a7dd050c1422b74b532d494ba155854e5234dff091932137ce49252b932137bcd224ad94b5373da369014b3b25a8b3928dcf8e28d47733ab877133ad8926ee4a5729589ad32dcc029c5438729c8385326c41aa1d4c97499a58508cceca08c4c170178c952fbc8ea3054b473b3946d2c3ce4e4194ab730393351c3cab61c348cb26888c92bae4e63538d56a1b802a40f476f19993290c1c76e0c1476b1da940d292db9a5454a3f0bca99d28dd8928c94a0f3e390551dcc7724b8493b0eaa99524bcc0e40c48d3149a2d11c4c0c2a44470b2a6a7691bedf1a0ca9e11185c1c270a45df350978a0c9457735099dd0d8c9ba0d8a8f50e2e32e0c8437b24f8a8d0d8c8c63ca87fe26e8272a33432f22e87110c8c2b672a8dcd0c0d35236792c5036c7e21f995ad00ec03a0e080da3e9a83a045e60220c40db0d8838a00e857603697d6688838a0d897a2499865e5eb86fa04597de0c897c63ab83023c097810c8c38a0d8926619797ae1be81165f7931208e97da5e89a221be85fe5e0423b3878a2e2d98f9a5f88ebe6338f15045d3122b38e523e389ee1c295263a797825e8865a1e69b92a41854e5ef868690a40db0e283820de80da08e811652e832253e94e63ab83020e0838a19794da1be8f0252343230e2838204594ba487921608e83224e58f9a17b432351694ee))))) (q (q (ReplayFast.packedGroup 6 0xf3dfe63059ce60b180d6235a6aa788806a46c81620479eaa18a859aa2b43c389ca27603588d67f99e2201a83c285081220588fd2248812a14a9eaa0ff9d310f0dfe603582c689da2720f39ce6788806a235a30282c87167aa811e0f081628978fda084889e8c581123a282ee89e8b9a7c94717081809a49f89960428daa92e43cf7f98c1a89d9e221c583ce82c471701780d6235840a9a5901e3f790d50f3dfe60178c1a03588d60ff9eaa06e8df10b1d7f67f9a1ae0f3a26a0b1a25e03588d62fb466b2ed9d150f3c3ce35987d90f3d7f60b1a25e86b80d62359fe63149fe60b1a25e86ba2760f39eaa07689422c0a0b10f3c2c6897a1ae89d80d623583fe82c84061409e2201a81f21c581650b1c7da03597f67888906893806e0b1a1ae23583ce4078fde19a47db89ca1ae03588d67f9849a1f6a25e2318c5389a8bef78881f201a91ba2ad4bbb2148109231e27286b87da8979fe61268c1a0b180d62359e22139891607c806a225816637c8b623f8a2762468fbe2318cf632ca4a285047db89ca1ae7f9849a03588d678884e601a87da82c894289a84222ad9f624078cae32c8fde89da142058811a92847db01aa1ae1268c1a0b180d6235840647f900e40790222488fde3ef98a61f649438c082c51f6cbba9c5894285043eb0bb9df10f9c05a047a87a3f181550b1dce686b80d62359fe6017841e78897f607881663f6a3162ad8bee9a540d70b183e60359e220fa9fe61f6a25e3148e6211fa1429a39eaa0718d7289d888e249944203f8dc9398ce621f6a25e31482c60f980d60fa82de59f883a26194260818d724594e631f6a25e31488527f983e603582c6788806a14183ea6de9b7e11984c64ada1423f68fd28c5913e398a24e9908082224a26a303a67e103a0b2482a2762349eaa081a362a5b869d398cc262389219314c3e603582c6788a966449a24e5c7885642047db0f98d9e0b1e1ae03583e60fa9b7a6df9fe6314a25e78897f601a8f3689387de9908c3a1f6a966020a26a2ab885221d8c0e2ad84229a0901e408a2763f7914232f8bba4ad81463209eaa046a0b231083aa93b8bfa39882c53cddfe601a91aa03588e20598fda8c583cd372c39255a4c537f9a1ae03583e67888c52214889e89a8c0e4834c537f980d60f99e2201a97f686ba96689383ce4078d8e3f7a26a2ee84227aa820a07a9421035c0d60f990827398c528979e2207980d60f985067f988624a087ad314c0d636783e51ebc05e9bd8c150b7d67e25a9681035e1ae7399fe610787ae06d80d621482de8979e225fd90764078ab699f8bef89a8c223a2a2790b7c85206da1ae7f9841e01783e678897f647ba24e221a26a3038ab645e901e3f68dc9035dce6035a25e86b9fe6107964e10783ea25f9651035c7ae06d9ce686b9fe6107805e0f99e225fd8bee89a8ab64078fde3f2815200280d6037a8aa0b78c3a5f99f252fbcd8e0f947af739a1ae7f9841e78881e250843e789c9e221eba25e23983e67f984b259f856e89c9e221eba25e2398f351ebdfe60f987ae36aa26a788a27212c8c5221490562228bee8934c5336aa26a0849b7a6df8d8689d8c52103811282c82f60ba9595314cc46300835e6e547af78883e689c87ae788a2722148c523eea24d0f9de2289ca1ae12983e689788e6139967d0f9d3220f99ce60829eaa788a27286b84a67f984e601a967e2ee88ea3f6a24e8c5a6422ada2690f9d3220fa9e2201681b689ca1ae1299fe61079b964078fde3f2815200283e54c8e1ae788a2724c8a25e46a88e650f532313993227399e2289ca1ae12983ea2e4942659f81c223a90567aaa24e277a64297b5323788a27286b84a607884e6509531b02b927d0f9c392035400310884ea3038c4a051917245da35240483e6000a2bd4c4c062302953a4c3e5b29b052e318da2394afc6422a3492f14b892d4adc152261816141dc05a3f78fca41d81514a0dfe6739847e35ca14289da68e3649eaa89a83523038c4649ee87a96c8c81314dce601688527f984b2314a1ae078841e2dd901e3f78dcb3f2815200280dd314dfe612c8852314a25e221a26a0d48d869a0a275314dfe612c8c1a739805a6de9b7e07988e637c816689d8fda8c5a2be0d4840a314a0b20e18e7e21c4bef2fb8dca4638cb6361a275483cab61089022450920d49dc06e07c88e294d8165486c06e63187f1485c1ee897517b10a917a483e6c235ba27547bde2286b81e201b9fe65fd841e0f19ac2407800a9bb50d707781653eedfe6739806e23a8bee12c920e43583521028fe282c8fba0ff9ea90f3dfe6309806e0f18ab60f3840689aa0b21ec862a3a2977141dc00a4e347c321587c137cc1668caa7151f0c8e2302a6991ebdce61eba25e36a8d8689da26a3118c027399fe60d484b20d78b751ebc1e623987ae53f856e62284b27f947af23981e6016886289a8d7a89d9fe632b84b230687c1141c12204787ae85043eb37c973e0fa9e2241d850659791ee86b89d689788e2) (ReplayFast.packedGroup 4 0x20942c72179311058e64a1398251035c2c60588d720e9a26a0589fe60358352103909d035c0d60b1816289c9e2201a84b22359b964078fde0598d8648543a70588d7a0b141630f082c67f981620e99eaa9a3a6190e9dfe61c5a26a0e9a0b210383c289d82c603588d65ff902a3f59e22141806a11043a77f98162986871689a81627f9852a0f0a2760b180d62359b7a6dfa68e10d9eaa199858e3379e2200b811a04d806a10fa70e9aa8c6e183895e367a25e07187c224981568938fda3f888fe595906a44486b60ed898e88183a621483ea7c9443f89a80d62359ce60d481ba0f98862a2a890689741637f980d6235871689a8c0e058a14210fa0b21039e220f2c3ca965a67d10fc3c289d8cba0b180d62359e2214183ca3f4892204a843e7aa85224b8a731058dfe61c5a26a303852a0f0a2760b1a68e7aa816282c840e5ff902a404a67e78841637f9a26a30380d62359b7a6df858e788802e007803e046806a0588fda8c5a2be46c835216c83fa0fc8c6a18a863e4fea8ae0bd82891c5c3c236482c514ac3c234880d50f0c3c289c9fe60f3c4b278843c389c83c289a83ce89d43cb01a83c90f3c0d62358cb6462a3167f9918e3f783ce82c840e6e59e21)) (ReplayFast.packedGroup 1 0x3c361b841e1019c6901ecc2601e87f243281450e9c5021439e750d4c852)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,1894048491457236517),(3,55399466),(4,10492577332614666),(5,7154040715702963204),(10,105667),(14,29),(19,8918858005846682),(29,14328713020230702),(30,3699591431343653),(34,7508385767961233),(41,4439367835568378503),(42,8670640303840903),(47,3572702457211719815),(53,17617452562460),(54,62490254),(56,3699312246661129),(57,3283766948358286364),(61,14320675136133),(65,7047339143139972),(68,26883465353),(69,17622422824976),(73,3735324625006304394),(74,20493313791503),(76,4511425703008870543),(78,7825593401697430),(79,28369562249),(80,4042412786531449357),(81,24753123380773),(83,2996110820121608),(88,31724757121),(91,14160380305935),(99,3754291685651981457),(101,4439967002313991318),(104,2365586928871181183017),(106,27690344591),(107,34291952287),(139,14311925769224),(140,17548612031647),(141,32528492181),(142,17414666942114),(144,12252776573075),(148,45154860),(151,8142460926920849),(152,14525054342669),(153,31452124815),(154,8354667478227141),(157,4512340040784431),(160,8744173071925),(161,4620356864485462197),(164,28501422229),(167,34288006815),(169,3970675299255391366),(171,17005571300002),(177,2003297341852884489),(180,115408),(183,3718155537649784860),(184,1533938089839831048),(192,17557485871778),(193,1127379202644571864598),(199,4511848055746156715),(200,1995748864086720455825),(201,13449243307580975),(203,22962928652814),(204,26881365641),(205,29853066407),(206,17626458832536),(208,114357),(209,34426707155),(210,21381065870),(211,25543128214),(212,15695472822345),(213,25543126158),(214,66975412),(215,20148926335016),(216,4258906434014102681),(217,2069392430324679730728),(219,33855398428),(222,2272956331818946997391),(223,13763663172230),(225,30928359063),(226,1995749427243638925457),(231,1913118077396995599),(232,10278584881795109),(233,3392557298628977199),(238,598288106006883776978568346),(239,8600685085300936),(240,6626087655203369),(241,20075359784997),(242,923707849044886042637),(243,4618309491118594597),(246,27029746321),(247,31858448555),(248,15413601652752),(249,702274720794825988617),(250,26882675334),(252,47795846),(253,60386471),(254,60378758),(255,61165199),(256,30917873286),(269,16311526971047),(270,4511425704497862283),(276,25009673866),(277,16105367230119),(278,31452124810),(279,16105367230090),(280,31455794826),(283,7331292323029037),(284,16243075666989),(290,2365749729787613116578),(302,14320815146638),(304,31049471626),(309,16243074618497),(315,4618382753749033519),(318,2365387293848840503343),(322,20438913609),(324,51199633),(325,4294052922707957263),(340,2787442124183145030158),(343,3392903498489412113),(349,11760318273576465),(351,15966584508457),(352,32123213479),(353,16317849118379),(355,31854777994),(358,23795670665),(359,12806297577106),(360,16655125670067),(361,16654588274322),(362,15971274220073),(363,16174089332370),(367,16792831993909),(375,2310319543990653487),(376,1071571475740755782164),(377,8954177939112532),(379,4620602327901750431),(380,8177299382886953),(381,32932980379),(382,32931145365),(383,4477013257379369),(388,1182883747260702948399),(389,2363746079900447283720),(390,15972895363113),(391,17414667204255),(392,16450709168271),(395,64317079),(398,620162255436579622862542993),(401,8951006079236112),(402,6062165289875480),(410,10491890137583117),(411,61689481),(412,17555459489422),(413,11052161512006698),(414,51304528439),(415,4185966541855019558),(423,8142874722520726),(425,52260007),(426,4006951489216804523),(430,4512127327398619295),(431,923799119578130554884),(433,17548748608671),(434,17626474051231),(439,8952248134058023),(441,3701237604175375),(444,4186671745157068841),(446,8175713477752861),(448,66974927),(450,2310249450925222425),(451,8386822664648749),(452,8177090276905481),(459,28361698446),(466,4040579899173648405),(474,6904022359860864047),(475,889486800931136210758182),(476,2310315555570870810),(483,34274635441),(489,58801198),(491,969248001152232199177),(492,31320526473),(494,17626477194911),(496,1894366523040995850),(497,12942929122433),(501,8317897447907977),(508,11406618723912196),(509,7085755747341444),(510,22276404709925),(515,11497396838026),(516,3844364161122124954),(517,34424343253),(519,15696548434117),(520,14595962014340),(521,15695473642116),(522,15696547383940),(523,34426681015),(524,28491950096),(528,45111336),(530,4294759097229713034),(531,15833181032070),(538,5911824375046506504),(540,4439755275991616150),(542,4439755275993715350),(543,2198555455842092605487),(547,16383207117454),(549,31328406153),(550,605636407631978352910398),(553,10492576661261834),(554,15970888681608),(555,15969948371080),(557,27030023335),(560,4566453029498340497),(562,61710025),(563,14179201261193),(564,12885122160547343),(566,66976469),(572,34016163372),(575,4511953607518947994),(579,1967304210646059524),(580,33743280836),(581,31730014916),(583,31730801348),(584,199467),(586,11759152459977801),(587,3912690520836623),(588,34284581521),(589,58801304),(590,25549164191),(594,115413),(595,2198916836458438424242),(596,2346237847493890876036),(597,16383207117966),(598,16383207115918),(599,16383071587470),(601,1182883747260702946863),(615,1163827537165161588667027),(617,2365749203880813099170),(619,17342319852084),(621,59087561),(624,115405),(625,25279157377),(628,34418823825),(632,15420583090204),(635,17556405847202),(639,4512343793888816),(641,11970670340647492),(642,11969020535539732),(643,8988811476952226),(649,32805067465),(650,31998188174),(651,66431636),(652,16796599290004),(653,17555472359586),(655,4421704454950695573),(656,15833180736585),(658,4619298923960368166),(659,3908838473093133),(660,605635974511324186832409),(661,33871718461),(662,11496591528580),(682,34426682555),(685,20080192932365),(693,6415932217642524),(694,6697905037320841),(695,1007656318752479142023302),(696,17626468281511),(697,32935873173),(698,34291968674),(699,17626207213791),(707,34022745778),(711,13975604524722),(714,4584539095698788368),(718,2310319823034555981),(721,16937804199605),(723,8811378326975639),(724,30102569009),(726,30253619865),(732,12393708111573072),(733,10281332988987913),(735,9024618093459611),(743,17625263749333),(744,30256771280),(745,34418833624),(746,66962127),(747,34418831568),(748,48345944104),(750,9914027673673),(751,2143215221273492738599),(752,15417363425308),(756,66968763),(760,13081710253727),(764,25546276491),(769,4123793666625039),(773,20080191621641),(775,32530856627),(779,3825609295451678236),(789,8213862748890262),(790,16315023723157),(801,58814110),(802,213845),(803,4511584128113225),(805,58803870),(806,12673878489058825),(808,4581719879298603036),(810,1921456566119264700936),(813,12814753959548972),(817,16314218419850),(819,8425243860378778),(820,32936921749),(823,53303467),(824,4583552566406977608),(826,4294759441364491396),(830,8178677569393288),(834,1144938034923066742102690),(836,31058927306),(841,28391767314958),(842,9024618900855469),(850,17347406748712),(879,317527915199733740027885740186),(882,14176638770204),(883,17622426792590),(888,17212950832818),(891,2365009626380730718865),(895,15483263062037),(896,24199113351),(897,32931145362),(901,1737169482601117786637),(905,4617960948480892949),(908,31724753965),(909,54366916),(919,9024753373904034),(921,17626477980839),(923,4169151857939541654),(924,8811238468959898),(945,4311680582238098470),(948,8847113526539938),(949,8954181570884779),(955,13378874294458428),(956,115401),(958,17623907622505),(959,2337953021885343425698),(960,2364576360714484342315),(961,8106722897765006),(966,17626207213756),(969,2310318100881632815),(970,1921854290260422320137),(972,153381),(974,23130361477),(975,1182883606523211701777),(976,13449243307596862),(977,9022689106796681),(978,12390737668124),(979,2365587071120497211400),(981,13484349277884950),(982,17626477227246),(983,34426713278),(984,17626477223102),(985,17626476174526),(986,3665026476184084),(994,17557487731388),(997,17557482734754),(999,34016163509),(1002,4403268665779235474),(1003,8177091641647145),(1004,9024617015506605),(1005,27560059534),(1007,208749),(1008,4619998343130798604),(1013,201485),(1015,207629),(1019,34289602785),(1020,59091664),(1021,16246439517901),(1022,30113885848),(1023,4617535426874591241),(1024,2310320025827830297),(1025,8316450954566164),(1026,850138490570293909512),(1028,201509),(1029,13378805574976060),(1030,8670639901215894),(1033,4457805617201508002),(1035,1568980704744424811825213),(1036,1002472170261694343557648),(1037,11302996610162223),(1038,66437848),(1039,8918513877615778),(1041,3826099264385464336),(1042,4205462543059741863),(1043,217903),(1044,33737496207),(1047,17417757629130),(1049,21246320668),(1051,6849983777409636924),(1054,14038120545820),(1055,14039328517148),(1057,4582844745842440205),(1059,8989426995250329),(1061,211771),(1062,4511953608862430379),(1064,4618309484537992741),(1065,17556008436898),(1066,208751),(1069,164653),(1071,222017),(1072,10488935200871949),(1073,2310247731867973165),(1075,9020141366966317),(1076,17005177570466),(1078,4582848594143644188),(1079,13449243297345071),(1080,215881),(1082,213837),(1083,217933),(1084,211791),(1086,3876132708717081),(1087,217935),(1088,3609429846613324828),(1091,207697),(1094,2365785827644601825318),(1095,310085905487173550395648532),(1098,3826243861036153884),(1099,9023984000853525),(1100,14175547701263),(1101,1053377639825344581666),(1102,8423935365964424),(1104,208745),(1108,181071),(1109,220001),(1110,12815647582245420),(1112,25012295335),(1113,16383070511758),(1114,4620357343907245208),(1115,7335878509758284834),(1120,15969936550033),(1121,26268053304887),(1124,4512343798345261),(1125,17557478012049),(1126,2292234781706976316),(1127,4566244471132488866),(1128,34418830032),(1129,60140237),(1131,4439367835577029255),(1133,15971963998916),(1135,213885),(1136,159786306414064146735172612),(1137,10915890115400217),(1139,2069643573890423992329),(1140,16040145817797),(1146,62771937),(1153,996765215220675970566755396),(1154,62738057),(1156,58814096),(1158,923708835994545429002),(1159,14038120544281),(1160,13080367496237),(1161,2199421272595589275174),(1166,2356165330837481538713),(1167,17626207188653),(1168,8390129952855210),(1169,8953285926556359),(1170,605636533943530016765972),(1171,32812922551),(1172,12527379185176),(1173,25012239900),(1174,3843905729190507153),(1175,34140093980),(1176,17419641125037),(1177,17479759330844),(1178,14664816235153),(1179,1116474509425084640864401),(1180,13378874286306869),(1181,923798907987768129549),(1182,970295055908102478345),(1183,14179201261190),(1185,2365749697146938036377),(1186,66940575),(1188,1211199172474734013656198),(1193,23130361487),(1195,17626459618958),(1199,4006810751189470870),(1201,66953411),(1203,11056284543244826),(1207,27702433451),(1209,9023439901874221),(1215,34019580617),(1218,4512205958834713),(1219,9331500584570920),(1222,14179207291023),(1223,66962097),(1225,30106267792),(1227,2272956331818542517910),(1228,4186037186293948975),(1230,11267803498700329),(1231,34291948194),(1233,17626459625643),(1234,34013018274),(1235,7859057895438377),(1238,66971849),(1239,23123247660),(1240,115407),(1241,16792831453229),(1243,16243342474285),(1244,31721608237),(1245,115395),(1246,4620356245875953861),(1247,58798224),(1249,4006810752267677351),(1250,33871709757),(1252,8954177917337628),(1254,7049264363803268),(1255,3681984076846471689),(1256,1626381770624710497321),(1257,14645507924205133),(1259,2292127782259433527),(1260,32945579709),(1261,34418799249),(1262,66942623),(1263,17557476443298),(1265,1064491530827710284766856),(1268,2003299476452690441),(1272,58801192),(1273,28501420679),(1278,8670640303853206),(1297,17626474049183),(1302,49114783),(1306,605636478632801317969425),(1310,12806297577109),(1313,3680010522196725776),(1318,2292232096407907887),(1319,30244114476),(1320,17479216168488),(1322,33868019756),(1338,34426678943),(1341,66415277),(1344,15413871714446),(1353,34426682548),(1357,17622434922137),(1375,17205151221402),(1376,23123220505),(1377,14250072158865),(1380,34423820439),(1381,7825802240273545),(1382,8316592152140300),(1385,8949636802622617),(1389,30254918292),(1390,1921674144555460225584),(1392,9019316733237796),(1394,28501420683),(1397,9019316733239341),(1399,9018898758523429),(1400,31058927309),(1443,30244141100),(1486,28507678796),(1500,9023992086724661),(1503,2253715536025596480021),(1505,12804953030294),(1507,15490368972828),(1508,4294863827322305583),(1509,8177645703238280),(1511,21381067406),(1513,58553407),(1520,17479759379519),(1522,8954174696112712),(1528,17626207213276),(1529,15695473642133),(1530,6147422235541944380),(1531,16248984358957),(1532,8918925657080994),(1533,17617465180205),(1534,129761),(1535,20218434833935),(1538,3699106086133257),(1541,8914590545564826),(1542,29941053455),(1543,23380213668425),(1544,4042487292412334120),(1554,4477020783278135),(1555,6202225919533582),(1558,3428939587831488553),(1559,12112894108175),(1560,12598775142428),(1561,13449243309403679),(1562,17626207197841),(1564,9023582461321389),(1565,62750375),(1566,26217633425),(1567,33872500795),(1568,11971289486223892),(1569,1021990233187014030205071),(1571,17626205115068),(1572,62496963),(1574,2198555242800705986090),(1575,7473132517743644),(1576,2310247732943550005),(1578,970258039749507813892),(1579,24473849489),(1580,3428583546447745574),(1581,9295900658642953),(1583,188203),(1589,31733938221),(1599,2273100658112838574729),(1602,9024748003350687),(1603,31998164625),(1609,13768493173892),(1610,14113177426577),(1624,34279866001),(1625,14249403163278),(1629,24200949911),(1630,66968756),(1641,16383072342663),(1644,2364395653778765274665),(1646,15414394370073),(1649,32123213455),(1650,9024754713974955),(1651,7472854976503945),(1652,1182883853432964804127),(1653,3753615057549021735),(1654,3908838338076685),(1659,4295286025266943503),(1660,34426707147),(1662,66974958),(1664,12459439568920),(1667,4439367835580972697),(1668,17625267687625),(1671,8317625658843785),(1678,8389227854724655),(1682,17626201684141),(1685,7367366818466948),(1686,4620674419475448994),(1689,34284336792),(1690,9022547627671605),(1691,15972895378473),(1698,1921998826287383482940),(1703,66427587),(1713,8530935482505890),(1715,5279627789579062276),(1718,14318928699437),(1731,17626205091995),(1733,61165190),(1746,25140474510),(1748,17622441763021),(1751,9021723539210290),(1760,25140472974),(1761,29979926573),(1764,61172903),(1765,20080727443981),(1798,4580732652604373008),(1800,66437840),(1803,17626208770748),(1812,17626478013678),(1816,17626203261628),(1817,4185614698131509797),(1820,17626196965563),(1821,41756302),(1823,17626202193561),(1826,4294123993434185224),(1828,211839),(1829,14592728181383),(1830,66437777),(1834,21380014731),(1839,31455795371),(1855,4186670229308350505),(1859,13378874294442555),(1873,58801296),(1874,17480430464142),(1903,3697732239499279),(1952,17418833472196),(1954,4617888244367908881),(1963,1211263592351795425933474),(1967,25242384917),(1971,4439649723683007655),(1992,6056748940984852495),(1996,4618383301088934965),(2011,15968197726253),(2032,34418827417),(2055,16661581514919),(2129,31854777999),(2141,4402210522715941424),(2170,7365645602705456),(2183,4620285322792575029),(2218,2364611967298905595437),(2223,10280714513697284),(2224,16654588274325),(2226,17281662946454),(2227,25550470806),(2229,8636282440346274),(2230,32126883466),(2232,17626474052795),(2234,5984022775561750540),(2235,9024618900865724),(2236,6838846670838916),(2238,33733826186),(2240,61165193),(2241,31858448015),(2242,16039743163012),(2243,27295045803),(2245,203557),(2246,16040144767620),(2247,16861283575442),(2248,203589),(2251,23932512403),(2252,2001325298223685642),(2253,10281058111080964),(2255,8354875116201114),(2256,17556546614943),(2257,32130567823),(2258,16868276543664),(2260,199463),(2264,60378767),(2266,15696548432516),(2267,17280321822925),(2270,24753937369128),(2271,8989294401258658),(2272,196431),(2274,6838640511356036),(2275,8989020060222626),(2276,11759150178275854),(2278,213819),(2280,28639849113),(2282,3500503712831706249),(2283,15212555105970),(2285,16247378249883),(2286,25146769038),(2287,6885977045511994415),(2288,26336755742768),(2289,31998186126),(2290,66437833),(2291,221999),(2292,34022726332),(2293,4258024128515438630),(2295,25550470809),(2296,17418033406128),(2297,13833995626641),(2298,34274623129),(2299,66976446),(2300,34291938975),(2303,34423819992),(2304,17626208790733),(2305,34418833561),(2308,16383207119558),(2309,8918308121838754),(2311,24275171440688),(2313,25415997589),(2315,25414938773),(2319,2364575797764532493865),(2320,8989434124272802),(2324,25279157293),(2325,25145982616),(2326,3026854291336740506632),(2327,4439684908055106198),(2329,25543128217),(2330,17479216475278),(2332,6836922120737924),(2338,59087505),(2340,14595962014345),(2341,11757088458445326),(2342,10947106513543),(2344,32123213450),(2345,13081841052814),(2346,14679866991487556),(2347,4006951489215751851),(2350,16245767606917),(2351,3534680502528812543513),(2352,3876132708717076),(2354,17626476148383),(2355,605636479971939107771462),(2356,27287956622),(2357,8915967222819464),(2360,34426713326),(2361,66976494),(2364,3970641080187719812),(2366,16864778488452),(2367,16247379040923),(2369,33191962760),(2370,4223477350927264418),(2371,16383207118025),(2372,8706511870202504),(2373,9059940173184187),(2374,16864779538629),(2375,1922197201079376878724),(2389,17624188952265),(2391,17626204326588),(2392,4620283254477703692),(2393,15971561345672),(2394,1737169478684107628063),(2395,2236207379969595496098),(2397,3429363253232350346),(2398,34426707134),(2402,15697218472580),(2403,34006458541),(2404,11267803498699305),(2406,67224265),(2408,28507685469),(2410,11759150178277902),(2412,185097),(2414,27023979153),(2415,49888915),(2416,25550470798),(2417,605636407174237379394619),(2418,185125),(2421,17553718066841),(2422,7895466451964444),(2423,53310635),(2425,4403268670215775896),(2428,12393708110518857),(2430,34291936927),(2432,67224277),(2433,34291948213),(2435,17416687291012),(2436,32126884011),(2437,2365583970761425308180),(2439,6697139433919015),(2440,17556679805063),(2441,6626770689217063),(2442,28494080647),(2443,28494080651),(2444,20438914697),(2445,30115970076),(2448,31326309001),(2450,31724757037),(2453,12393711870980176),(2454,12393711870976073),(2455,12393708111568457),(2456,17625265851096),(2457,66431684),(2458,16860746704530),(2460,6886012574018337839),(2463,10280714513697293),(2467,31856088719),(2468,14321487269511),(2471,29161229444),(2472,62738063),(2473,32126883471),(2474,47795849),(2475,17486879217319),(2476,13766347526788),(2478,34141458078),(2479,16866927020693),(2483,605636534014242895994942),(2484,62738054),(2485,4295286040600321071),(2486,30075272732),(2492,8671741968487078),(2495,58794015),(2498,22076165223991),(2499,60378761),(2500,6021283025603812881),(2502,17484845742638),(2504,17626474052791),(2506,13836280729641),(2507,15972899058792),(2508,47795855),(2509,62745767),(2510,25279158947),(2512,15284770008231),(2513,4620602260527876796),(2515,17557085608657),(2516,31858448010),(2517,17684169826952),(2519,11267803496865837),(2525,8354461990884038),(2527,3753903960814033468),(2528,16383207119502),(2529,5984022706571452940),(2532,16315023724741),(2534,19340221468),(2535,9023448242544785),(2538,58798111),(2539,13449243309431870),(2541,12389920554524),(2545,4547101556921633308),(2547,7755227079218309),(2552,272862804661098485441981129348),(2553,31724755601),(2554,27564006033),(2557,9023439901841956),(2558,4620602260527085700),(2559,30117236767),(2560,16315023723140),(2562,34291948220),(2563,4602273061315110050),(2564,6849983639568040508),(2565,66942647),(2566,67224272),(2567,34010921147),(2569,8883330581113012),(2571,8883328695494835),(2573,66962140),(2574,115345),(2575,17626476174523),(2576,25543127694),(2578,9024754713187978),(2580,17350251357876),(2583,33737496747),(2587,66976463),(2588,2787442124183280833038),(2591,3735818376060940945),(2592,16861284100275),(2593,28367202948),(2594,25009673871),(2596,4618383166065900585),(2598,9024747865200287),(2599,31455794831),(2600,3898511326797697065),(2603,9020142445985845),(2604,4617889892538796553),(2608,3771846210603000457),(2610,22014022679612),(2612,13378805572876348),(2614,5378642594998538279),(2615,10774465299375634),(2616,3537448886737074217),(2617,11267811954944560),(2620,17555471565986),(2624,21380013195),(2625,17554790245026),(2629,30102543400),(2630,15970888682632),(2632,4476537193404975),(2633,28642208404),(2634,34426680991),(2635,25543128079),(2641,8988814429734041),(2643,595841864647958121852769412),(2646,17626200897197),(2648,4042412790981629968),(2650,3701237201522182),(2651,20304695940),(2654,34425651928),(2659,11839088900121)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30932,get4 s30932 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30932 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x406917a18d91cd237c11a6e586360cd91ce3f848d304684d69cca6aa0fc91266709cde66f9c1e02da7423f885327529cc9191c11a13583aa31783fe8c08daa6c59b92036801a00b8032a128cea1918bbe059a55e7ab88d298388de4014647737935200e864528dc11a13592a60948f3a13093462ed8582412857236c81b627589ca28d91ba5fb882641791b12edcbc62f28bb60fe505f2178ce223a9d6a109980928dd05e0848a35417d8d628d80a29c3810a0408aca0af8e6e6a184b2681504b135811a4a984c26c5802e114a3ba321500700e943d234cb6a7ab412b7349c1e7239cd604a9cde62f88d1148c6364ad84267dc85227f24fe34068e8e3c64fcb04683f25119d453f1c5224064167a3c803a0594e17140a969227c89e3854df314ba9692ddc05e6b38b75336c03a50a4bbf2ef9e0e06e9e992efc1e60749d3928ddc4612c9bf9046c11a058c03a05840a702780a5269cc4230544132ef84161049cd5265c9967bb4243090a3a9265c32a77548e70f08fe27e4411b04680d5072d20e74e81ca6fe46cb4c89d91060cafa8db411b04693de3f18b8a04684d60eb86ca15b987a2698cde4d181822468af2394a90628d867e3558d5e98498fe6994183094904a0eb8df20f5a90628d86f2357a61267188e664c93ba46e81825ee46cb3f186ca3368d8636a89ba2659979336c6ca3f184d608392c60eb8e52a418a3619f8d5e92e8b9aa5b95011b2cfc604684d63f28d8636a867e75186ca938997a336865e98c84613f2d2c60eb8e52a418a361bc8d5e239909d3f1c11a4e443837af9ec1083cafe93f411b3c684d60eb8aea4e58f1a13583ae0e08aea269856e0948f1a0468e22387820e4fb49a736a821219f420f412856e35ea4a25fb95ca1039ebe401411b15b825241281b63f2811a361820e463411b3c68e1a094904a4f28d7a984a4a21bc97ee4c88ebe007811a1f0840e3c8a60e7f343833c684d60eb83822ba89a50e0cd7a36186f241788e62e5951a0e0973d269c4d615c803a6c38f1a0eb8fc64f28daa19f8e76751937e19682ea9199d4a1e7809a112927e269893e31c53ef3a28db1417dc2e2c6905d4f7c03a4154df300e8df14f6c03a3f253d72778db14f3c65e24d53cb6238db1491cac6a46979649153c300e96b1265c99619f53ab197937d4e5c03a3f440d700e80d54e4c03a263538f319a7360fe802e20ba2d94e0c0b619093f94dae24a826852e7a55357208881e0068bc60fe53537349bfa0719c1d420d0828275343473a2667a7853288c412b04a9cdd2c7cb1e890886273353376088b1f215885a735478f3198cd6361a7360fe987618a802e8b6878e2c7a692358509f2508b9a427a96254748e74cda3d64c8840e2399fd94cde2622399e11427d09e4c881c64cade9e1039e654c8dd6a1039e114c4e2527f484267345307189879d45ed17a3df8f7661052e33128c15147c532147a13d4ade136148a2314a0d80e3de9805485e26684d85267a7520f06f81de707513f7869db21499d39237c8de895913e78551ff38ea3fd47bcace19851cf47384267379c1e14c9cc9473dfde79985327f250d747b90d5449d1620fc83f6112a83e2f1a621435d0d644991ce3d9cc4a3038c7e972a67d19fcf6619f51ef449840e473e26614b9e9d414cbd2414a4e146edea274e84b279951b378284b27f351ab12c9e05130c3f20fd802e130518f435912612ca26e14b9ea1462cf5aa0fa85d444cbd2672504b444a0a53d9cf66103841a7114c535f2904a3dd996d305cc0e109835e305412b723812a70740c70318c5203497ca54140c703380c65f291cd45ed83e3de9845456dc8e7378526707501b9c698f23de98f93d9dfd6735840a8284cf327a9019306c3462e2a7223d98a629d0495f32b8cf24568c1a7f548af25788ae27745e71fb85e544fc8e289151277f7852e799511376484b27d250d7786852e74e44d713884d5432e2567f484b2783509f76481c679d48df9df88e62379e09145c51682aa03a1499e75145d09e145851a7a9509f84f852e79f5083896852e7a6507759896b60f596f941ac39255d50575978f7e598504b5f299693f8c40a7284e173859dd53f4d65e3de96653f2d6b23de96b93f1d2f63de93053eec02e007810d3cde79a155854e5084edf5138f765144e63111a47137cd6b23df96b533dccf610184167f54cf77d284228284cb31199cbd31ad4c252f8f7252e4c5350694163dc94112fbcb8ea534bb700b84592e6c1aa932a6a507fc1fe0789e0d2c0df4a7999fd63019fe1274d60e05b9429059d44a706944d057c15e00181650c1c2aa0c1480f04b880d265c65e044498f4e48f7e3de976d250c9426608f7665f49433df8f7a66143a70e9a0aa13f9ea5231dbfa73688ea733489f2279bfa0709c1d227c1ce0789d391f6c42a104a0a11c5ca5e3a7452b248a8d9143dcda3b79ce1141cc5e3a6904913cd89a13d84f27a9416305880d5110c9d2924443f10f9c4610a9fd510fc4221079cd5) (ReplayFast.packedGroup 6 0x6c8572046804622785e66c583fa3198381179cd1e00b858e271451f00e926511fc63e4af441317c9b290e0c0da06c80460ea811a23781621f143071798c5107fce4a3ab8305076c0a29a741b301183aa04681da03681fe15b8d9236781b2237834730683462e2a4e22be8b1a33086361a983f69aa83f29d08bc6a46801a2aca4f234b41b307681fe15b82520468d9201181b2406917a0e08cca2ed84c23ce858e3378d2e19688c600b8fba49aa70e9a786562f791fd0e0c8d244f83c211f842679f915a147a6aa18d88ad06cc1fe15b811a01181b210d84c21638ebe18d862a04d86c106cc1da04680460ea934a34681fe15b82523678d926b681b2196863618f86c906cc6a69aa9966a4693562c78ce20e0913e23881b10e0d8de25a98d907fc0460e081fe271934613041ff07680460e08c1a07f89c50e0c1da04680461048dc2275838227184c23ce858e00b93966498161149cbda34b438307680460468d1e45e887e37089d605880a20fa898e1be89961088381104cc5e3638f050f0dfde79985267dc41ff18d9125076c0460468c6635c8d6e3c141b38929e96149a12d059c3c26fe404706c81660118d5e0468d7207f89c6233811a0118d722718d661e38d6e07687e507fc1b2059811a0118d6e4b18d5e3598d7232f81fe10489c648087e62e699c6345a38d1f9c16601181b251f8d5e522948e0468d6e3598d721f9a612642880e95a94551f9c46634894861f941b32c081660118d5e0468d72239809a271a6a604ba92a06c4b03046804635b8d7208a48e7046804635b8d7208847e78669e9a8949dbe82747e300e92ed1b2c35624d46470eba2f27528e621e7463b8949cd2217a23d145cac602088a10f0dc8e11f9c45076c1da0f08bbd12ed82e3de9829117cab23838e9d0e9c7e21f984b9076c1da74e416704680463598d72239404704685160598b021b283ae011846641480daa3c878e35283a6435a055011c11a14581662c086ca33283ae094858e011812e1178beaa3c864618e4beb1e3887f3638221117c1662f480da094811a14581662c086ca33283ae117a8f21e38dc21918d2e26e8332227887e5234bbf7a181c68664b030eb88de347804616346cb046851605984c644446477db8bfe30d936619186ca815a1a67a1809637c46cb1258b01076ddd60769e0d059c11a0598d1a4e446477759d923019d39059c1661b2878e19191791bcc07e4e646cb046851633286461318d2e30ea68e3678166250917a40686f21b288e24da46470598646239c78e4e547c75258f7a52346470468d9e624851633283ae3438166434934a9a38d1e337858e0f78646255802e0078ebe420a36a4da87c69a78e9e3c3903e31c8a6a29d831d1f1c67e22a9335157cd1e15c43c307c81c27a641670f0811a14583ae3638d924e587c62fa81661578d229908942a3888e22ef455f0468d923638cb5059cca631481663488942260897e239416736398923648252263855e0594beb0468d923638ca62fa811a3478cb785182212fac11a34783321634bbf7759d921019d691f6da866ca849668143c31f683c24e547db364811907fc7da2efa19a07f9cd12efc1e607c9ca11f6ddd607f9bf9104c41281584121f69c6928dd4ba3df94bd1c5c71631c42630038262681495f00e9449239d5423dd953d237e44271448d37f59e1211fa13522bdfca84a847e781487f3df9491203c54a09447c786699d6827478f33da056989a19d145c516134878d0f0c8e60f0a0551e3c7c6145c03a145878e41545170468d9e36485161bc478f00ea4e63f4451700e811a364851619f82061b28b9607b9449145c516191c11a191928235293160c046470468d9e36486461bc878e249932a79d478f0468d9236786f24f68b9663a99f2255464782aa2661039fdd001c006004411b04680d5143c65a0fc44f32f68bea696443f13c887d058c43e7e49ca2109a19d046c11a05844d72ef9351046c11a135850e319938e9aba6a236185820fea69215b80b69349d45143c11a135850e7f6864606d856e4a98f3a2ed9ea21e3a26236c821227589ca7368826109980a891478f04684d6191856e4a9a30236a8219191c50e89b811a1359fda15c8466191a2623118c1673688d2028866e751904a007895d143c11a135878e28d856e135811a14380c222b880e237495f5168461237c0c222b84d615b88dea12802e3f248df03088ae15b864604693da4e588c718d934122bc4d615b864604691629cc83f20fd912600680b622b901a45e9d4a4d048af0468bc61a98db2a569c722bda60e22b450f1358a3615b811a234850e203c80e8d88bda516a89d143ca3615b84d619188d2119811a3f8a70e0fe9bfa71199c273799be735801a00b80ba02da84a23790223ef895e32d850e23588c630fa36a3968cf13f8ca3615b84d6234811a2f683ee3f8904a00784628ee9d45412c65a0404fe328d856e19188d2119811a6fe9c466709cde66f9cd63f288de4088fbe2578eda)) (q (ReplayFast.packedGroup 6 0x27580f51cdc03a5da45eb00e962d0f8cafe8ed42e300e976d0a8c39255e425700e837658d417b095817a00e83825c4865e699417b095803a0e0865e55c99ba00e8382095865e55c86661cd84664bc92ea3e38e5219596b217a96f65d682a22a6965e1f7972a0e380d251299621f9974e05e973d095c65e180865e09593ba1cd42570e0937e119803a095803a41a865600e839255487463df8b3639486d23e3996255a87de5529562153a41e99742570e489a5092c9ea2ac93f905fcf8e984911105ec14e0b883e205f817a095824a47047df329916917acf8e3948e2e2ac88164d6a42e17a87dd281ce2e27ecab23a747dfa498a321f788260098a0d271caae4fe47e727287e5269d54e1c6955d265c03a5d94967272987122be6125e18a8a462482f0e09d45180c38224d45674df838300e838110de4e63b6968e36188ad0e0e83a5fe86020e08fa61cc882ea4a8436336941e50c8abe2ea81aa44c94222b88f360f5931e79c44373e989c20e086021cca92a10d83720e08baa00a86021cc8fa6a4a835a4a396265838abe549a4e225b81761a18d32283a5aa37989ee43d8c8a9668565256c37258448e70e39555231d5621fb956d22bcd6e9849371180cfa60e0a81a1808e52a0d8afa35d8f59219cd26439438300e83811bec25a7cd456717c981e1b04383a0e8381131d45a19587310e0d7fa0e044bb2a583e10e0c5663b7838212e86fa55e976e1318b4a3e99fc225889aa5d588ba21946fb1598f761598ede0e084ba55d86fa3e99fc2373a40627389aa05a8b56197972e5d4975e05380c24f145670e084ba15993ea51488ae4d8944122bd44e3a98fa6a0689ce17988ae18e811620d89e62a599d2196943122bc5e63e995361cf861233645674d884ba22b8b4a0e0856655e975625b88ba13188672708fa67f08dce90189ce05a8b565cc865e92597625b790f64368a9637ea4a9159c4ba22b83823e986d21598ef221983725879612231a60258a48c72d288c5219c372680456722b83822af8fa6a0689ce98085661cc945a2198dce0ad9885219d55655b828255645875b197260a096e5159cfa698084ba0e088ae1b4a81a16189ce2588ea62d2871a1978656557926648c922a55a956255b955a46188ba20d8a961fb8e4a61291da479a4ce37d8dea43890be34f8d36219856644d45873e9873a197858655348af0e084ba5db95764d886fa3e995361cf865a5be8e4a22b43830e0838e3b746171859c11161c14a15885863679ded161c14a3f043830e08fa61b485860e3a60250b903251348d31039c85161c4ba234838e1a98fa698088322a689e696693621798656510943220d8585237cea63ab9715234c71a195838e560944e464943112ed7fa2708fa612ea6025ce44bb27084ba233c8d25d044bb27088ce5d089fa23789c212e48df1b489c223397425d190025b248d33dd9745233c9c2233865e55948cf270921d231c7ee2a58dfa5fa8a0522bd6b63cf975121fc03a5d4480f00e96311f9c73615b8ded180c6023fb43472d083451f1ceae1a0478f12c9f951d9c67a152a3c11c3c38e55d456715987d11bec37258c46cb00e92c91b0c03a58a46a700e943518ec03a50745f300e961d179c03a50e45872de8a51157ceae25941d7075985e61341d707d81d607a9be5149c52607a81f66ff452777681de7294523671a5c1145c03a1d9875a58544d700e865a41944c70dc963512ed74655996ca5ce828241f443741e9621104d0b246f906d0f8cb3e40243c32de8e4a92f86790e0c38e51443472d297390c0cb4249241671d9960d036c0da256411b6fa9c0a1209bed036c9562978af62e840d701180d5031d4828f19489011c11a01180da02b83c20ff80c6081a70e0e0a6a9031c0460f080da8d88c6e046a7323678d720c0a68e0ff865aa4680c60d199fa511856e2c68d1206a40c7367917a3149312059863618a863e2c7825215b8d22031a7926708139059c16617c88d10c0c0da04683c29a380460ff83aa35c8d9e3478302094a3629cc8c6e05988d21c39ada2188b96a4684ba14898dd0f0c046036811a9cc865a2718ffa8c141b30c1894104acb1e18e40db011811a06c80da028812a9c3a6aa6c5838331b8d9e1968112145810104ac046036a70e31b8c660289b169aa812a06c865a044a6322b189c6a12863645e901a9b5841211f412b06c811a157804603681b2046a6aa196a6322718d1e16340db04683e236784d6011811a0f885e606c838204a8bd210da4e23b08d9203683aa15c8a361199ac645683c2269921504acd9e135812910fcbc6149412b3648d9e2ca8c6a15c8466131812a48584260f043e322785e601183aa036811a06c8382161a8f22f48a3610f9162058865a0f8458722780da0ea8b2a31a843e332934e0588c5e30a9b166e4a01e161902600b80b64fe84623a1924d179c11a35c80469cd81b219685e64ab932517cc8626b645e70468d6e3598cbe0e0924631487ce7288f2a86743830468d1e) (ReplayFast.packedGroup 6 0x1934bd736784e11f8c7e23428c2a2f58ff236ba6012f5c38201280260ec829a2f585bd349d12e9859ed1344e8ae3a085bd342c7e20e08cf70eba73a91480892f5cbf62f597fa38e477f392877d338c3925554cc300e9611328c03a5a54ad700e8f4929dcad65a54a333afa85d144c6da144499705ea239144e70a96444df00e96d500ac02a4d884de144899525eca9e97c484353d80891fdc35a1c044df00e91fa4dd839628c447311c84de02247677e39fae1729eb91c7c7ca05e44e31388e3202242df25fa459094c7f629d408b00e808a5a2a83a25e408b094808a1ca87660b7897a0e48cf604942df5a0897259e8ca62b1967625e83920dd954e582865e03f918219682b61cb966e210947a59c86d615e9c667ed408b09482de52a871e5a48ca20e4954e197808a196966e330828259c4ca325e83920dd954e56196091c7d3ba1d942df4a6871ea1b933e0b7471f3b68ce1094c3921c794aa328969233d966e5538376582a3ea59d872a1b5966a0ad82522b3a5fa3e09672210872e90f471f328969233d966e5538b8a25e929e4a682523b6873a0dd960a0ada3ea59a96766288cc2496879659c8e5209288420f5871d328cca20e48cf7197954d328cca259a4ce33388979328cca26189671328d66e3cb897a0dd960a32885fe2104ce33288765333cb369b3497b333936259a897aa63954d25ed68225e94260dc960925ed42625e8ccf4d7968925ec2525a3949e214897620da5d65a487623a99469022d6824a6897a25c82de509808a59e4cc300e968532fc03a5d34cb700e973d32ac03a5cd4c6b00e97021b596c5314c39647c4c2b00e92a9306c03a4a54c070eba56d2ffdd1e102a0e92fadaba6f284266794bbf00e963d1c4c71273f8caa7134ba31089c492e6c41a7564b7b7049d861099e552d3cb4e74b84b679a4b4f12b84aa74f4b4304b8cde8be8b25097cb6209749d32f2846105bc9d205b81765894b2b2c48b0631597f11e0c03a5b7477b1e087792c7c03a50c478700e95591dfc77e3cf46177a2861607381e275047831e0945e1df87851ded4f251d877a5304a532b18a511e0c7821e146eb15e86ea881470b3aa86ea1c24b1b05ea2692c3c17a8814b033b99d2129fd6160f5960d29dca7e29da8b23ff4aa34f982f92a6c3f66e4a7422f18e56a148e9d29fca7671784067214a7772ea8b27ec4a2724184e508dcdda08d49bf0fd83f22f78032169478752c878651942ab0aa8f56619494f9aaa8a11ffc83a253425f1ff8a2609789be3838d090dfc0320df4a6f0bb8229226cd4222643db0c58b8e03fa3e60f68a7629a8a6d29dc9d69354a6f3298b6a26f92fe3339245297cd1e13849f72b38aea394a86e1c98e9d09ee4c23be8f6909bc56e27d40bf03fa3e62b282b672a827a09b86521cb80bd1b9c6e60c847f73a4857d02fc0521fd80bd1cbcb8e9cc872e9d046e70ad8b8e0c3a32e0d285a20668bde37686e5294ce5691748c3347856e272818223049f7329a79d063c9b28f8412726c81262a182c206341270669caa04946c7392877e8ef4547151a8710a7c7920a741633a48161148e7366e48db50a7c29e14886c522be89a22b446b1038f650f9c1ba0f9400311a8001122c48a70b43a70e9a51d259c56e25949a706d937d267c03a49742c710a82c5097cac6097499700ea635117ce4e117438729f83851f1c382498460b03d86091cec0f61ce472b03d87291ccc0f61cc47773ad8b0d1dbc3823e243bb29b83b91c9cc9248e45b30ad926d0d9c5b20d945e31b585e11c7c5b21db448b6a784891b9c9f6267461f10698a917fc6fe17f45ef18785ed04cca7604c464b10586e514de7320fc82ca9294047011a1ad05ecf6e01140f7197803a0e0817a55c853600e838205e80f61f1973e1f88a32939a86e19293be34c974e5d690fa5ca4537197838224d865e03d838205e872600e968a1c797124f08432152976a1d386d255c965e19589fe1e791c60f5908a424a39a413877626585351f1c3824ea89a603d47771dd87c528dca922a8956d192c0f61c9871e19249a73888f9a61a464b9098a2d05ec65e0e089360e4937e03d803a1c7955e1c9864a554954e0e08e22195955a3e6954a0f589a6939817a4d691969818e6655895664e8a5da3b149a700e955a554955e553957a1e78f7a2f8a2a9265c2fea4b417b3ac8b8e8c388ae5e1845204d8f0a2d340f703d8382265865e00e906a03dc17a0e080f6269873528cc03a4bd49ff00e96f5269c17a03d865600e83821b4898e5bd93c2597854e27f478f00e96351d9c37658240f719780f51c6c03a0dd961903dc602197878e19780f61c6803a3dc86d20e4945a5539552494876655640f719780f600e89530e4955d03dc65e0e0893603d878f05e803a0a840f70e0937e61f8f72199817a0e0865600e8392556922e48d918647891561e39562254856e03d478f2cda65a0e4803a997897e55a89e20668fb5129c4a61e347e757595de57047df77384b27e240f7))) (q (q (ReplayFast.packedGroup 6 0x5b68f7e14f8b621cc83162e391a60ee8ea62ac89ea2cd86d25b18a9e997897245293ae46f96be40582ce1e28de64cb864e196a5e516cccc20cf80f600985b28fc87823de823a14f45b33e680f6330833e40d87823de853e3878ab22d9872a00980368ff8f162c88e6a205839216c8e5a569503703d803a0098f8227d8ce1330c376330453f330853e00e80f640d913f1968ce140dc0f600e90361e0913e03d8ce144fc73203d8f8200989f540dc0f600e96be5b087425b48b2e2a480261b48f2e3ab839246193ae0e59556479896250b95a60ad90be72a830e37da8ca08a453f330803a03d913e40d87225af96da45a87820e4875a19e955647782b60e5904e6e0942e05a819a32896ce5908a76350854e14f516b00e80f61e4a3de338515b0e5942d40dc03a03d86d21ce96be8fc878239283921d695560e5942e561964232896ce40da59144fd45a330c0f6330513700e96c144bc03a5c4512700e97661b89711434c03a43451131d3875a44497110c8cace0c851138ee89fd43ecf6633c50f731c8bf90a8c2a25da50db0e49561435d5520e493c1434c7061b69715432c17a6de50a7302885e18750a37c0a18e172a1f1427c37632550933258382423c37632d508b00e8f7a5d14d3f2d889b222fa7ce34f4c073de976128cc65a51e44671198a310a7c4660a74b431198b41022cc06022425f0978089420e73a0224a27289808909bc26e022443f119843d05fc46605f48c3230808922bc46622b4967259808910dc46610d458311985812edc4662ed44c311984c1191c64602242af0ab808941fd23e022458f119858d34acd2a022507b64a80890c7c4660c7506f11997852f8c4662f847d71f5808941ac4664a94f573d58089419c4668514fb33ec8089417c466a265057119a85d414c466a224cdf1198cdd412e7ea022503f119a5751f1c7c602250339d580890f7c4660f750276928089402c466928500311999c53ffe58e022426711982653cec4663ce445711984553f8c4668be44cf13380891c8c72202244cb1328089112c44a02245731198571114c4661144d07341808915bc56e0224d23348808934bc46634b445b1198459139c4e602244db1368089345cd1602244d313480891cec4661ce472b1198729111c4460224e6f0b38e6d3f2c382387a66671883bd3cfc17a85044a77aa8f527a4449756684a61254a4725b8f3e29194693f0e9020144fbf5c4857a5bd474b1d296d53edd43215e94353e5c03a508452b8d485292cac17a89c449b8959fd2126a19900ac02a2ca4c0700a8c05097c02a097438b00a838902fc02a02f46e700a86e5230c02a230464700a86452fbc02a2fb4f8b00a9a592b7c02a2b7436300a836108ec02a08e432300a832127bc02a27b42af00a82ad0a9c02a0a943bb00a83b93dac02aa034eff00a8efd3d9c02a4344e5f00a8e5d3d5c02a6b14f4b00aa87d3cac02a9054f0f00aa8c13c2c02a91c4f0700aa9453bec02a4234a0f00a8a0d3b7c02aa414ed300a8f953b1c02aa3c4eab00aa509204c02a2044e8700aa38939ac02a5fc4e6300aa2d538cc02a4674df700aa3a937cc02a40f4def00a90a537ac02a8e34d7700aa37d357c02a3b44bfb00a8bf9014c02a0144d3f00a89ca2d889ea9f847df4b9a7f612087dd1f8c7e28509dce12a9f891bad0ca1ba84ae12d9d71347c212687891a2d88895090c02a0bb82410a2c28a0a480867a04d0b138a7e61164c9700e9621314c3925524c3730da82d30ac03a2dbc3829b6960513ec4fa2ef4a5f68e9afa67b9a45287c03a5ca47e31f8847a42847e37f9848676143cf0f39fe676184b680a43cf1f883ce89c47e312b84aa79746eb80484aa79044977fd959a125a1b516cc03a55543b32878b6d0eac3828bb40e73948e5a1e7404b3c680373478089009c02600d803a1f8837601280e50a6c46a82440e70eb83b21cc829a4c0404b1f883920128c2a00e80e635d429b08c928d012c036376402700d8dda16c83aa30a829a00e87e201280261bf92ba0a283764a386ea34f93011bac03a0ec8d0a4ac8f8e1ba45b330a829a0ec8d110eac03630a87e200e8b920eb83b24be83aa16c93010eac03a2e48c9651692b2039d2a217f8c1900dc0360e487e100dc03a357928e3e68c2a0a6803a012802601083aa0ec8036297a5fa31492a2039857a66c8c19314c3b20eb82324ae4a5f37a8c2a0a6803a1f883ae012802601083b200d922e4c092ba19683160398a5e605875a39292a21c8808a15287d242b9c920c992d65618c5137acc2a0a6803a0128026010803619986d648b930219687720394ddb00e92f935dd22e00e804a009804200d865a0394d5f0dd87e134fc65a4ac87731dc82fe56945b308c8c9510cc4321b6a1410a6c7ce1f88f7a3df8f6e00e8b920eb804a00983b230a93024be8a5e05e839232583962e594ea48b88da08c91f24ac8ace0a6872a4ae856e34785b256e4a5f0eb86d21bd8a5e0224d371069c3d342ce6a0ea83b21e582ce) (ReplayFast.packedGroup 6 0x8869dfa885815e860451b00982ad0a5c0320068a122b3829502dc0760fa80b604e43a72e38b8a2c18b0a9ae86ce9cb40b74ec8d1600d80f600983820da80b60fe83f22f78c6e18d863ea098e8233c91920e9436b2988a7a0cd40b702d80ba00d80f600983820da8f56a0983ee2848e8233c8ae20e9d17a6f2436b02880ae3488cd200d84ca1338ce60e08bde37483f618d836a35b8d969d3917a87aa2b6795a16618599d90dacd2213284ce0da851a4cc81d60e9451b22aa1ce778a1c24e79cad0fac0f60098c5e3d580360fd8e8a493873101dc15a01d43cb1cc86020c5878a1b343a387185c685e415b00d80f60098e8a297407701d813a34884ca133825e056a182778a10e171a1e2334a1c230988e20e8803a0f243a31338d22334a1c277884ca84381226ce9b3603d802615f82ee19882ae3a391ae0fa885200e9219056c07604e8d2213284ce03d802609783a26b49ad68229d9681185c601a81f2048a0e6334a0c630988e2057815a15f8fda0bba32219887f20ab8e8e46b88520fa43a301d813a3458d22132825e10183a207c815e14684ea15a9062416a3162488669146e1221718815057c1f223883c6407803a3f7815d0e8c40604e8d22132825e77e9dc217184ea7948cd278b83a2403852a7938d6a14f407713284ce14680767789e3e7658d9610189de14fcc1e795451b133825e363851a14fa0861718e8a836453f3628d66363813a3488036132825e1018bee887a2a68568cd214aa28a40383a1146c25e3a2853d01dc03613284ce339838228ea1ce819a10e35ba1ea048a1de1468c4e32e88a640690423cb807528ec4ca29384062778a3a307c0360e08d49293cd1600d84ca03d80260e0a0d28118d6e3658122838a0ea13d8cba004901a4108f8a3cb90aa3108d4528eca3a8a7a16635b812207aa3328ad4a3b3658d6a8558a4e8a5498f3e3898d277c4ea140a15635ba15d263c0362634757215875504ec03604e8f8e28e898fa4a87311d5cc0a49d432315f91790a6c29a7559f3a11a9ee10a6c5c2780829a88a413b1d580f600d813aa098dd20098a3a13284ce09783821cc83161b3878a3a08e8e00e898e3498f360e2866104eca3a8cb8b8e1d593b23458d2234184ce03d80260e08e0e3d58c9204e82b60c890fa2948c6221189de8d2413b00d8a3a03d86622e382ce04e878a1cc4a3b0e081fe17a81fe3078d9635b89621d58de600d84ce339825e1b491963df8b363bb8d26472915699587be28e919a1cc8bd21e3519707f803620351933e38e5d463c1fe5154c1f0e08936196838275187564ec84ce03d80260ab8e823a28e8e370822a9cd82ea03f822230aa34669b8a8d1d5c25e1338756307918b00e8f35307c0f60098c1e2b38a0e097865a13387560e287aa1ef862d307c0361e0c3621cc47673458f563578de11d5c7661d59eea1719efd1d5c5c25df462f1e0875517dc62e37585f6307834d26fc62a26f51833a383351eedfb27c085da87c435b0d687b945ac2166e09d453bec25e03d8efa6d750377eca1f2171a18d405c0f6198466b19aa67d3bedab61719bdd1a6db626ae85c66f84597165873108fc0f61a6823e1674e5b1a18731389c6861e84d273899f01330c0361cc4ca301f83ea0bb9a552fbcd6603d80260e08ec645e4a5f0ab8c923d58de23b38731232c2ee24d453f14fa1d520ec6361984817854a6be858464f3499fc6193a22d204cab22b38291202e20a171a2811e0c7827fe85ca7ee478317685c288347577c29ec61719f2d193c5da7c4453f171a17d120c3824e443a708a947d0dac4ce087436303d838291589350cfc33e7e084b2770433f120848e75d427384985c685b41ff0dd838207f89fe00e836a196957107fc3760cf83a6097803a0e086d25da81fe5c48722263976659782aa4f0405309c80510cfc3a6183803a0e083769eaa6fe2b3833e03f965e3e3856e2b8a7290cfc3820dd833e0e9a7aa9bf8f8e0e0803a14f87322b380f60d68f5e93893c261d965e0f583824f0803a597854e03d835a3d786865ca8e52009836215b907a5d6937a32d87ee81745b383e9f66171a09114fc60e1c8879a8fb43a70dd83a50eeda8e6a4a7427d343a70e983ba1ce44df3e38f5d0eec60e0cf80f600983ba1e687aa1a18efa0e0a7a90eec03a0e0a3ee5da43a70cf860e3cb87aa0e0a7aa2b383824f08756183803a59783a69cd84c29cc979229783350e9c3d609783b67d3425f0e080f609784dd0d8c9ee283425f03d803a33085b25b68f7e2cd87324ee87823a9825e5b283625b18a9e25f897a4eb91465af90f28ee816a0cb96ce06691590d8ccc203d803a16c833e5b68f7e14f8ab227a8b8e0098ca60d896ce95989a246d88ca20e80822028f6643e83962fb83a6062942d0d8c0f600e825e5b285b25b68cc21cc93ba1e08ea63df8b3a3508ca1097c03a03d85b25b6838233087324ee87820cf8f7e14f83161ce802634888120ee8362097937d0eec0f600e96ce0098cc20cf85b2)) (q (ReplayFast.packedGroup 6 0x1800213281060488b8e2e28b062c2a6ba1b397a66a441070418006000813a13280f600989f2003813e66a99ea3d581e23198c5e6ac85aa676413323886bd048c00604e80f62048335041c00600084ce69e9a7e0419fb23a58335041c0060418c6600084ce69f9a7a04e80f60cd836a9b483860bc824a725410713380021329f6a001813a34580367ea9a7e69e80f600983820cd82f220e91923f19f95001c006000813a00d84ca1338732199815a7e89f5a75d9f8213a81ea4308922416856a15f82ee0d840b737aa83d001c006015c65a0e08ffa330400703d813a31d80562048005015c0f6133813a01d8e8e015407715f82ee19840574ec813a3458d2200d80f600983823a080562e28e5e263879a1a4868e1c083b227b8b265728cc5015c13a3a093b234880360e083b200d873203d80260ab800204e8382198917a30a82e60bba3de6ae8131004c396597400703d80260ab8c7604e84ce3a78a0e3db8d960018a6e90b400731d813a348803613284ce33980f619882ee15f800646280b5001c0064634003015800246281b1001c7aa5288525000c012143813a00482f20b98002015800601d84ce03d802602b80ba075810619083ee8b28de23d5410713380f600983f69cd872e3c18c421ea877a4638c161089ca5004c13a03d8e0203d883a0008056001807613284ce097a6d20fe8c423059c8a0049cb61719c9d004c382108a915000c05604e807e0bb8a5a04e82ee01f805601d84ca09781b21088122171815e0048c4a11a9dfe76b8cba000839e214810674d4013823a0360049d8d057c07606c84220018c7604e8d2203d802635a8d6e0769d8e821815e0ab89fa316a081076c00635a807606c8422132825e07c9dae08ca561048c07606c842204e80063458d22132812235a8d6e07681f27729e6208cc4ea30741f311a8075076c07606c84220018c7604e8d2203d8026768a0da05782ae27e8c5a8324123076a04a768a0f6004c1220048ab5076c42230381da0f1a67e78d9dca5f9885200041db312835d06cc00601d8c0e13284ce09781f207685c68459dea87b81b281c41db303a0528619dd283f81b3103852a403a67d015c00601d8c7604e84ce097805607c81da109840e06c8e9608c813e09c833681c85c681442736d185c66c9423315f861a66d833506cc05607c800601d8c7604e8d163488d0613380f6009825e40d8dc227597e60e881b237a8e5e3d68d763c1883a1c541b3348803603d80260e081b20ab89f907cc00601d8c7604e8d16348803613380f6009825e0e08d6a3da903625082ae27e8e9e3168ac60c183a1076c0560018076303813a3458d2200d84ce097823236589d640d97e6076902245080f6009838245e8e5e3c1883a07c423301d8c7604e84ca13383823708232232903108ccf6e0158d2200d84ca33980b71b487322ef823200e966659496621d884121f4405701d842202d827236580361cc8006303813a13380f600982ae3a587663108c7e45d90128af805600e81fea21822a0bb960619886f22e38e6d09cc0361cc80063458d0603d80260978382958917a37a8f6aa0f41531719bf502dc13a09784ca001806a06d8076303842299f901e3f7803a054812200d87ce09c90320bb8781001ce820e980b604e8d22334807630384ce00181da408914234184ce31f8c4231182960f29b422e18d61001c3a602d813a3488cd201d8c0e132841e13b8c423198c7e45c9176248901299fa2be76e800678c44ef0e980f604e80263d58e0e0fe83f61969c950a5c0f64ec8b8a0a5445f00e87ad004cf32004441f02d807630383c640891428de80b60f1902245083a604e807630380f60098c7e3108f562ec88523488d0600d838238383ca2e28b8635881b26f643cb03d93b20a5c3fa0fd82964e043a702d807600d83823a083a62e2917a6b8846a68c43a702d83a60f28cc10fae0c211a9e290f2c03604e80f61468e823a393b23458d2213280260e083b22ef83ca90b82e60bb813213b919245e41332a38d22133868e1a48b260e08c2a45a8132251818a33143cb2ef8382196a81645e83ca1a484ed0e9c0b604e8d22334807630384ce076902245081f331f8bb23118c4a81ba05e35b885681841db0f1a67e77740b703d851a04e8d2233493b201d8c7613284ce108840e02da05e15f9a6e80c9d8a3a382ee01f812219891ae32881023eb81b600e87c102dc4223a383362538b062c286361b397a66cc407704e84ca13380760fa80b607693b20e99181076c25e07c85c66d69b56860833610781da73041f36efa1e26f0841e0cd9d1a076c07e07640b701d83ea00d84ca133825e0e080b614f85c6858a1e207ca29a35b8d968aca2ba13d8d4907cc0760fa80b6097853e1719e52133a1e2132a16204e8d2203d802607c815e676a28e8ac8c5a35a8c661178f5514fc0b601d83ea04e8d1634884ca13380f6009a22677ea1828488c2201a81228af900e24880128888d6a35b853e5f982ae684453f) (ReplayFast.packedGroup 6 0xed83d62b282b61cb9f451bec6a61bc825e1b486be00e8b1e3ed91861da8cd91bcc38248446cf0e0895d1afc11600e8f7a51246ab2d292051a4c03a47d40670198fd600e81551a3c03a55b466b0e08ffa1ca447b11e99e916fc5be1f64143050973e052944918cd05e0f746176ad9aba2c945bf67f849267a459705ea279161c5865c7898a50f4587261897e50e456b18285be01245533a69a0e19845477fd9e2612aa23514fcc9a96c98b514ae2ce2fc8f09149de5a89b84aa809451b6dc9a2612a9aa90fac3822d783e9143ccde1aa843913ecbd6133443b337905610e845113bc84a26a81a9122cb4e46e43eb1198f210eccdaa36383a50e8ce3632989a22b19796020934a122a7f90bfcbda0bf430f1099ab509dcf7a09d42ff2f983b1058cd5a3548df1012c03a0128bc200e816250b813e012961224ca7b504fc03a5b7813e5b58116058c03a012895904fcad6012c03a0fa8fa65b58ce2058803a0e896be13b96de1d68e4a0fa8fa65b5804a04f825e5619b4a5a596ce05a8d42a4883265b291de412904e1519641058c03a13b96de012813e0e896be44d91863ab91d68e6830e55595a605882fe15b92ce5a5430f00e83ea3e984f9058c03a13b83a20fa813e009825e0ad95a672a830e37d8f9a26b816259044ef3e383eb00e850e5b58ce20fa803a14396d604f83a25af80260978ace59084ca04996de5b38e4a13ba81e5a5a9225b244ef00e96de0fa804a0e896be097913656984ee00d9b0d0fac03a04f850e5b596da0e495565908ace01283a22e3825e5a58a762a6854e82c83ea81d450fa0e813d012c13e00e804aa0e96d504fc03a50b850e01296d609296de5a58baa5b3817627096ca25b83a25af875265e8d3296a91068f38552590404b3db8026097803a2e48f7e3de817a5b696de4ee8aea04f8049143c03a50b850e00e96960e896be27096ca14696de1df8529146cfa600e89c25b283a25af96961d485561468baa5b3896e1498a561e4a2e286f8d8689f45273e9825e4c7a1ad146c03a3e89c7e239450f0e596d513ec3925b543a300e83a25b78f8e0d643a30e8803a13e96d63e995360fb44fb00e913d0e8c03a14696c63bc96d60e8850e5b343a300e873e1e5878a14696c63bc96d613e96de44d8eae5a5825e3508b3a99c96ca47990be0e5942e41283a2590451b00e87965b7878a44d96961cf851a092852614ad3625b3452700e96de3ab855e99c96ca47790fe15da48a50b451b00e87965b7878a44d8eae5a5873e5b584fa14396ce144cd4299c91de47890fe455892a2b4a65d143c03a049915913ec03a3db8f7a0d696dd0a5cbf60a544f7395871513bc74214444eb3dc8ccd05bc1b605b406301890a50c1cdde0c144e74dc84d9133e452134423718c8235132ceb23e18f5e2ba8a0e9388e523a78d663c6868603d862627d866112ec03a16144370098725107c43670844130dc9129078d1025c341cf1fb90e6445902e60741c325b87ee07081e207388668ba43ef3bc824a045803a27093620fb9566558956a26097fa20d95763a995520f0c76251a424b3e9a59a3e9a6023dd803a09297fa5cb424b3cb89c20f097fa09243ef0e381150f0cf7600e978e0458f763e9803a0e397fa55d93625d483722038dce05a814e03396610ead12243b911643c87ee2cfa78606e832d045c03aa0e81163dd97fa5134117a0e82d227385e600e91f2270943e3e9838204593ea0f0944e3f2a7460ea883238887ee50b82921be43c3a0e82d227385e600e81164fa8aa626a944220d8ea62528832279930a0f0942e1959431045e83a00e8fa6197865a50b94325fe944e0a081150fac70615b43cb9e4881e2f28d090eacabe0e083aa3c6a3fe3ad8f290f1cd9e87243b33ca8e6a3c841c305381c212e43a799284e50e8c6da964439f3a986fe447436f00e97210dac40e71b43679148d9a138435f00e972d0c1c6b63b542bb3d382ba2c09d290aecee23ba9d250abc88e0df8ce90a5ce622d1424b00e88cd059c03a09281665ae427300e836d092c75e1d8878d08ce1d212b9f9d07cc12e40f9051076c03a5a941b30c58729057c9ee4d6413f1bd86da44d40b7400822101bc65a2b387323878e8a01b80b604f857e30a413f0e0813b15b9d4502dc0f60fc82ba2a8406f19687321e6a3ee5f0a6aa0bb80f63a2865aa20806e81f9fba882846a77d406f0e09d46097836601b9f4e7fc856e987406f1709f2a1039edd015c0922dd400302d80f63308002015a3de198400333080f60098d0634580b604f8c2a01b800213389be00e81fe583878e153876204ea1b104fcdea04f415b196810504fe516397413b7769f9611aa05904cc41662c41237ff83ea8a1410747b8e9d01bc00201b81061a19305041c4ce1328d8a00d800201b80f60098c923d58482041859613e410703d8106375825e16583f6094a8920bb87be1ee4107165866102dc036396800101bcd8a3598d16341803603d802602d8731001c85601b8c0a04c4003)))) (q (q (q (ReplayFast.packedGroup 6 0x2b384ca3f483b608e872a57282e61008e261a28efe1394403059922216384950b9cdaa1ea81662e59fed06cc2721ca8c9e39f80f60098ace8ff81b291986861a287763bf8e322fe848e139423f03d80262b384ca1968722063c79e09c818e000a4662bf8b7d063c82e09c80022bb872203d80262b384ca8ff865a097856e09b88c20638bce27c87763938eb67b3823e28c859e3c59286569802298397c21e88c2a0b99f9686e85da7bc42e70b984061d7a0b682f8a027b742e77fe9fea1e69ec5063c0f600988c209c800209b856e1c88ace132865a09785a206382e603a84024f992862c895a65f087a230aa176104880a7fc441310a8ba1100c2e603a8272063865a03d84110b9c27215b80020638db637189b203d80262b384ca8ff82e65f88d610b9c2721968ace8ff840215b818e1c880f61688026132825e2bf95a65f087a218b807630a418f1c8827219680f6168800215b8aee0098ace132a3fe0978e7e38c8c9e2bc8afe2d98bfa56997c21e8818e1f392920b9862d1f3c25e03d93e618b418f354818d123cd7a12343030c09ff11f1c03a59840b702d8db90decb860de47c30e081fe17a430382e840686c41fb0ed8119054c30207b81fa0549be91eeca6a27c90f509ccf9a1cc82720d8479352697291e1c3920a8955255a8f261e1430307b81fa703427300e825e09c81fe3e6865a585880e3db8f8e58d851619e91e642fa8e62db854e1e0427309c83824f08f9a5d98732097865a27f83021e4976a17f84d10c0cf9a8f7873109ccf9a1cc82720c084c70c582b603d80269269caa8f78ade1a182410c0cf9a3e384d509cc4c62b38f9a1ce873203d802609786d23db87ba8fa95868f7873e1a1907a0e2824609c965a5ab96f25d785fe5d842732a487c21f482726208dfa0c08c8a5d193a65d547c342b90b27248c8a62096fa5ad82e2437887d1eee3ea13544c73e684c51e6ca021d747970e0872a1a287791e0c03a583477b751a3de4df44bf12f90b61f4476f07f85f11d7c1fe1b0427f096875d014c27e014476b02c887a24f884d11ddf9a80184767de423708da505013c03a01342c30b082b63ea476751687291d7c3925d6475b00e81fe29f45e30459451151c25e0e084d2591964a5968b2e17844d300e965d065ccd60228f6606544a3134909a0e9449b249852e63844930eb84710dac36a15142331268232128849280444d70e584d51d4cf8e95e474336b8d9a1ba47277959d861039da51c5c40e3e5470f12d9be91c0c65e01246fb19786cf1bd804918ecac618e413f0e5813d0dac36a82e840a73b436b109836918ece9e9bc8e61181c4261039c79170dc7a1039d1116fc6063a745471519ff1004c03a0049421151df4e1069c49135d44e04f9451127d49604f9491123caf6490441f151841e12d84ae75b441f46a9fc90cfe0227d9841a717423b03d80261ce823a1ca415b0098f66056411b0d1811a0cf848e34d9f41013c04e514441394181050efc3921b343477d7a01a1069c55046dd76756841a046416f05b82870a19a5e1739a810a1c5ba16d9a51070c6fe1b5994906ac5be1f6849e12a9a7905bdb4e6a185c2698415f0d18f923bca83a057835a9758661057c15e0d18f9254984d61e6415f05781c205b89c22ea8f923948abe0e093baa0e863a06a83be3bc88324de85e67a587ee401415f0d1802605782850efc03a44c43470d1876e1be434738886f9070c03a05b81c20d191f272692f90d1c16e2af84ca0a5e83a51341c33e48e522af83820708eca2f48d5635386fe01282962e98afe55f8e6237b8fed070c16ea0e86e250d416f070816e3b686fe1be804905bc1c200e8e523bc8f922af89c20a1937a06d8baa0d193ba05b81aa0ef87ca7ac4347070803a1078a56197870d070c03a3948ef23e48abe27082864de8baa0e08346104841e5cb887e5d0975e9f18b3e0708701107ceb210787c5104c34600e8e523bc8f922af89c20a1937a06d8baa0e093ba05b81aa7a583bf9f18ed23e780250d1c03a3948ef23e48abe27082864de81b62ea83820d193ba05b81aa1049e950d1cef20a189c20d183be00e8e523e48abe4de8baa0e0970a5c397025c181c21fb87034c7a1951becf922af86faa5e99f91becd56353870247a83821be8fed1c0cd4e35589c23e48e522af83823598d729988d2e3fb90823848f550efcef20ef46fb39883ae13843bf1b8803a2708baa3e48e522af83820a183464de931e1be85560e38372865912a97588c655942872708f923948b562e782860ef802627b46fb62796a65aa96a25ab81c286546cf00e93e904fcb923cb937e196865e04f803a50c86be19e91e642f875a3cda8e5013c6ce00e804e0e493e9013c6fa1b3803a0dd863a013945a50c404f00e804e51386be1b4867a1d691e642f8f361f4404f1b386fa0dd863a516825e00e94321d68e4a1be87223af86be1b3837618e83161b48cda15287d242b90ba72491563d0832634c9442013943e25e85e63e58572) (ReplayFast.packedGroup 6 0x4b900213b414b1148cb200f85ad048c00214684ae12d99e903dc00204840e719584c101bc0021c7404f0bc82ee22c89ba28f402b106853d004d15225e400b3c29b81000c00a180827203d80020d680f60028661000c01203d800a0138ab2000873228b8e1e0a29c76002856603d800a0138ab2000873228b8e1e0a2801296f8b660b08e0209c89ea2e3819a0399291000c012516806e09c801203d802601385ee1ce80020e0939200a803a002937e0a889e206687865d9974e5ac96f609b879101bc27200480f6009804e17b873a0028382970868a4df856e00082161f5822100ac04e004802a1ce8732052806d00ad1a62d88ab227a8b8e03d802609c85ee28b8e1e1ca82c234a8eba39a802a43e869e31884f5052c56e000831627a8b8e03d802609c8b622728d3e36f896501bc382002937d013c38201b800a004803a4e4814a054839200283824df800a03d8662013803a1d9825e09680f600982720e08002230826e5cf972a09e81265d3415300e95723de9579052cc065d6406f002838205280f600e829209c806e0e490165ac965e013854e7c0406f03d800a198838203d803a002957255b8b2e28d829201b414b03d803a00282920e0814a55c956e28d8b2e03d800a198806f09786d2004803a002954a0e095724df8272516866a013899e55480024ce854e42ea1be45586262dc90a22588e8a01b414b097838209f4143298a511048c5720e9411b0de81a5041c03e337843a3f8831a2c940573678d9a468404f00283621ca856e1bc4013180800b1968012002804e09c80f6a2086961a18aaa0158f121c8814a4db405701380f6002a66aa2082720ac869617e8ace015873a0008e8a0be87d601bc56e371405720b801300285f6013400b041804e3a2865a2b3827209780f60e0811a01b81221c8800a69a8a9a0a69d867b49f66751832aa4a907613586de00493c217f89fd002c03a0bb811a04887220138e8a01b800204182da09c81520029d86717833e0778f95002c00a7049e564b89da5002c05611a814283c9c8600281de1098b75015e0ea8ab9d1e077840a015414311a8141054c04e3a2865a2b3827203d8a9a9cc8bea6069a4d050c1427214123013865a046806e03d8026048879e2ba8731050c1de1eb41230138e8a1968ace09c80f60489526147412304883d2292406f0e0806e0419d4501bc142046804e19680f600987222ba806e1e782b6a10834e046872201b82b62e38002041804e3a28e762b380f600982722c583122a380b206981620de8db1046c04e1ce8f1204185721e584e5041c18e2b380f600981520e281060138e8a1968272097873a04687aa05681667cc415b00082720e0856e1488321046c1061ce800205680f609c811a549418f05680f6009810603c80ea3a182421ce800211181a1056c1061cc4153041873a00087320138e8a196827203d815230a856e1488075054c0028f7811b1a281a1041c04e3a2865a37980f60098e1e2ba81521e7811a091872a01b856e24e8076041411b2b380f6009811a054c0f6009804e2ba865a2b38722056838a054825e0ed87aa059875a0ee415b03d804e1c880262ba8f123a28e1e196825e0bb93e60fc8152056a3de1a281f9056c7aa0528369054c0f6009804e2ba83824e580f6009804e2ef83821348aea387865a30aa3de56183da00e873e5939666591965a5958a9e3928b2e25c8899046c38a01b410700e854501bc04e1ca806d013c04e30a8106013865a1d64107041818e196811a09c825e3be869a14185b1046c18e056404f063811a1cc82720978382a4a804e4e4864d013c27204687320c582b62e381061968ace013958692681423be8e7e4a4404f09c811a1cca92a01382b62e38106063865a2b3825e03d9b8206c8efa3158e7e0bb85521da815288741b3046814309c8732a4a8481041c11a09c865a03d83820418e524e48ace09c865a046818e03d81063958e5206c8a7a097838219382ee2a6814200441b31cc82720978382120864e09182ee06c84d230a87c68f784c600e8b361cf965a0e7966506cc3f605041a315b84d9063c11a1cc86861ce818e15b87320e08779063c11a1cc86961ce8002136415b04680f60098ace2838481052c1fe145878d050c272097833e06885c6719411b1968ace03d8026132814204680f60098ace09ca3fe1c8814a33f8d0e3ca815a1dd8d921a587e5052c2721c8811a2b3a3fe196825e1f786961a2a3de0fd8c2a1d685b1050c72a063411b00e827208f872a3afa40203d80262b384ca8ff865a09783823f481b20418a8a3938f2a08e855a0468dc636d814272a8f0e1cb900a07e411b09783b615ca3de6d282060fd868a046414309783823f483b60139d62050814a422423b1f081fe3de878d06cc25e08f838203d80262b384ca3f483b609c872a3afa40208ea3fe1968ca647481b21f0876e30184021f0872a09782e64248b961fba0027b2a00a36385ca11d86967ef44031f08e7e03d825e0e08026)) (q (ReplayFast.packedGroup 6 0x51c00281e413f0009dd5047c00272841130009d39042c00285040df0009c1d036c00289740d7000a0b1031c00273940bb000a1ad02dc00288e40af00084e1028c002133400f000800e098848611e4097000a809024c002035408f00e964901fc84201240730008e8a3a48f19019c03a0459665017c0025fd405b000a62686784067f54007001815e001805e016803a1784007000800689b8b2a019a2363d4805e0168072868807e02394ba530813e52f408f153849e2d4407f0008f9a2ca4073000800689b8d822ca4067000800689b87be360a1a1017c002019805e8684067000800689b8d860009e1607ba255017c1ea785400700083a6000805e00180667369e16138807e01c81de0009052785805a36b8b2a89c815227086be0a7803a421407f0008c4e311823901cc002017807236aa26101cc0020199cda3059fd9019c0060178002026805a1388dae49f93622ca405f00080067f68d32016a2560179cda026807e023859a01985727c7a26201c8c0e311a33640891423208852215810a020a245023c00234c80060179cda01fa1a236e8002895805a0ffa0a6140820251f407f0009fda01fa1a2108840608e407f0009fda0169b726dd8066898840e829a3629cc866e31b863618a847e0bd84e2044931a1ffa89d019c0021388002026805a49f8da62caa5563d1405f0009fda0178066000a2568988c0e4f4406700080067f683fe829840a000a2560169e160798f95017c002019805e868406700085420e9405f0168571001c0027a89fda0e984e20018daa00083a67f6805a6dc9b76898805e109840e736807e829405f000805e891a2623119fda3039e160199cda2179279019c0020e9805a6dc9b76019807f9aa8dae2ca89ce26a93860bd8111019c0027f6a262785806a0e9805a82997fe40a901215ca335017c0028989e167f6805a0179cda020888a9aca0a606f8715017c0027f69e1606e811e01680f611740172148ae5001c0020eb9ea27858d3289581c62498066736801689880068918002020805a6dc9b76a5b82ae522840e8299596224a6b1005c0020199cda0169ea2785a256071869224983ae01a811e0e68d328c0a0a6025852e0618fea3f9a3220058fd6017a24624588e254487fa05582ae093807e7c7405f0178895019c0027a8a2562499e160718d32019a262024808e21480a20008da62708b29028d1d2369826d024c0027a89e1689581c6016a246245939e238888e544408f000a2566dc9b76023840a8298c5e6e49b163698386190801a09b88728c6408f0009ea22498d3201680c5019cc0e31184262189279017ce9209b405b00081620178092736805a8918066023a2562169b1622a9e16238803a5c74067000805a8918092736805e02b9ea201989da0968b2a8988dae35f823e868406701780ae02482260008092736805a891a256216805e02b9ea202e81b6150856e0198f6e3698d8289888aa89b9166249800660998da109853212f40670008092736805a891a256216805e02b9ea206d8b2a09b93b62e4a62a7c79e16238811e2648066442405b00080920178162023805a8988c320289b16369801a09ba369028c3fe087408f00089da2ca8dae0e9405b0008c76017805a7a8a6a236e856e41a84e1016c0020249cda8958862785805a01781b605a808e087856e7f684e21098c0e16080de4c3a26d024c002017816206d80a2024856e081920a6c582120fea6aa19b9e167a8a26e898a2562f189261388f3a115945a001a246209a36a03f8241024c002017a1a262b87be18da235017c00201783a501ec0020e9405f0008162829805e736807a891a642898856e08182127a8a2567f684e21038cde0248d8289b8956249852e600409300082122ca826e110407b000a0a60179cda024a26202d8212785a256238885601e9fd902dc002898805e736a1a20369ea20829e1611c80b6895803a1d540db3028649024c00282983a6000825a895805e7368162369820635e9e162ca9ea289b88e20368499017c002017840a7f6405f00080920178146214825e8919fda09ca2622188c0e89589da2ca8dae35fa1a2385a26d09cc002058825a474826e36983a5097c00206d8062216a262096a255017c0020179fd9051c00202481b60378fce450825e89881467f6426f00091a22ca425f0008e92a0e8b29096c0022768da22ca42433fc893508fc2c689b41630009fda0589cda017904a272a2562708b2a23581b678583a61388da689888621098c0e187a0a600e906a0f99ea1058c00205889ca92e9fda2708b2a0e9820e3608da6081a26e8989ea25e7834a0b282ce043a6aa214892e82941630009fda2708b2a6dc9b7608f8d82369820628aa26224d93e203f840e82982f6058423f000904a7f689c286889364f8842210183b6898a0a601286521ec423b82983fe89841ff35c8d9a3d641fb00e815e17841b34198221068c00200e86da8938432627418f00083cd058d3869d0415b19689fd054ccde) (ReplayFast.packedGroup 6 0x23944606b91265ac96f605e829a55c80660f580d2035a6aa03141af3e3802a3948eda00e808e3df8b36070897299781ae45286e21c1938a43a83da15b8ec65c18db628188ba33981e223b41c300e829a37241af2cd8f7e67e8ec23a887521cf8f8e997914a45791be42f8ef633987d21508db61158ded068d962025417f2a193f9051c03a43540bb0898f5202e4097025829a057803a0ef9449025c15e00e83960e3829a55c407f01f803a057976601b815e8fc912e00ea5fa5bd96b202581ae5d68f823ac808e0518e2209e80663998b6a0f5973e0bd87ee833414700e975a01282921d286d6080409797e8f820578ace0ad865e01b804a019872e1b582bd01fc03a0e4839601f92fa55d944e8fa8ace0ad865e19697161b990761cb804a29581465be407f0e4a3f200e829a5578f8e00a86662e48096236807e21082f605e817e06841271958029023c126179808e00e97320e5815e2874127023803a5cc815e28781260dd82da17c4127049803a5cb97021b8808e5cc815e28792c20e4837655885f219782b61968ace019872e01296a25b986e60f5814715e947a0514127023803a5cc815e01b8a1e3e0812617ca3f297e96a25b98392558865e31a80660f58379049c08e00e9732057a7fd023c08e04997fa28741270e48f7a049808e3cb803a5c095621d38f9a197804a02dc65a02d412702397fa049408f0c1808e0498fa698083ee070835d0c1c24a01b41c3196865e12e408f00e808e012972e5c0830655881c2196894a12e41c300e97020708f2e287837617c865a1dc96e50c1c03a1c28305023c65e02343075c983922528a1d023c3ee023412700e81265cb8a1e023804a00a97325a8837617c945a5b985fe019408f287803a023412700e8a1e0c5971e023803a00a97325a882760db8396179837604985f10b6c03a0e4a3ea55842bf0f580d5023c65e436406701993e200e806613483965088392552865a19796420b696660af8e4a2ef87623f4808e59582760c9965247983da42f854a9d7408f00e80661348396508839255282b672a8bbe0b68fd230695863d2990e023a2da15b8d820f342db00e80661348c520a6c65e00a406700e97fa05782da02396625998f7601996562708ef2594964e1578bbd019d6625998f760b6829a01994222708fa63bc89aa59480da260964d019c1b601942db05782da0dc80650b6c15e5999662581945a0af867a47790fe58189c20198ef2594964e0e3954a6d2936205a832e595429b023803a1b89661061c05a06184220a641f3028807a07c805e18c84664e441f33e680a23e3830601e8b222be81aa0bc83de14381f297041eb3a0842904ec202176846901dc076018410ba0e81f9038dcc670d85ba031407717485ce7cf406380b824e1759ed100acf8e549997a1fd802a0ce8e5200980623a78a0e359862619884361a884e5018c13a06d815e3e38e8a01d845e00a804605e81ea009833a13289ee0d695261cf997a35587f63948b8a2a6866203582da63f84160318bbe01880e20e084fe09b885204283fe94690020f6413b0578f8e01d802a462804501dc0260ce84ca0578a564ee8936009833a132802a3e3952627b8a5604e93ba012835a3a2997a35587f6394815e2e28a9a75193e215f80760a198fd04ec6a230d84e500acf8e057997a00a93ba0ee86ce04e43bb35c817a063813900ac0260ce84ca0128f8e3948ede3a789ee0d68b8a1988a9a0b695261cf997a35c8d8635587f6150815ea208a560ee817a07a845e0368006035803a1f490763ef8c2e42c91be00a839649c80c663f86a50d6c15e19683590cec15e2b38f8e0ce893511ecbd211dd35a3558d4e398407f1b686d601f40b719986d61e780b50afc03a59142b30af82b2169447305e9392a4a90d1002c00a24d435b0d6893504ac2b641b4003000812911bc00213e446b0008595117c0022c64457000849105bc00205b444700084a1110c00219f41ab00081a910ec0021d0443300090cd10ac00215a441f00085250ecc0020ec43a300083a10aec0020ae441b0008489104c0021f84407000841d0f2c0020f242ff00082fd07cc00207c43670008365100c00243243ff00084a50fcc0023cf423300082310f9c0023ff43db00090490f4c0021ba43cf00084310eec0022c343a70008d110e7c002265439b0008cf5011c002011438b0008a2505ec00205e4387000889d072c00207243830008f010dec002446436300097ed0d3c00211b432b0009b0d0c8c0024d2431b000a8ad0c5c002a074313000957d0bdc0029d142f30009b850b9c0026a242cb00098d50b1c00240942c300097710abc0021ae42a3000a3ad0a7c0028f4429b0009f490a2c002828427f000a0ad09ec0023c742730009e0909bc00289342630008f19097c0027a6425b0009e19093c0027f942430009fdd08fc0027f3423b0009c45089c002864420b0009b7d080c0027c941eb0009b79061c00281541630009e0d055c0026fe41530009cd1))) (q (q (ReplayFast.packedGroup 6 0x5ec06e063414315b8daa08480ed04fd06e2f882ce1e7412b6d2812904dc786278411f1b38001044c3d21068926107811210384b675f4113489892612d9d9d039cb8e3678d9a364856e0478a6629c8a860ad811204f84123328cde16383de00781362fc8fba1ab8b26228a776039a60e34b413f11c8e22564411f72a858e01b8411044cd9a15b804a65d9caa16386f606540e700283d9013c03a5b8400f00e96a9000c112003804e039800600083b236b8362063817a273808e21780d309c84b208f400303980ae001804e044800e2458002369818e05e936201991a20fa9fc203440e7003804e3678d9200040d3034a59a02340d303480e61a38cee0b9887d044c1120138d9201381120038d9e0004113055800612c8239003c04e0038571031c1d20798111015c152031825d003c11e05e804e003805602b818e369814204f816303b8065050c06627a804e015811e05e818e36982ca02b800e11084c23ce8bb6190863e2718825047c04e015811d04fcf3a2eda369047c0ae276800e0868ff204b906a01983ca03b8da696640db09684b209040c707481ba05840570138d9e366800e36481aa09a80569e4a802061801a104817a2ae8cfa0fe40573678d9236681aa015817a117820a03680c6218808e0508aae05f88b1013c07a028813e047804e06b89da05e805d06bc21e4008dc1013c13e0478d96013413f0478d8e08a411f02d811e07d813e02d411f158811d04fc1de04f404f087906601341ab1108065065c17a10c4187a00801e163416f08581d602d411b0ad8119016c05a0618289000c8aa000808d052c9d6023411b71d8fc102dc1fa046803a51284d6336811a00e91f20c8883202d831650f8f9a51486be512827651083a202382f61619046323a28a379907e098854a0f140b7046803a51486be1a9874e4ea804a3e680b64df411b0a6937d043c6fe012410714d916103ec03a58940f73298f8e4d68e522b18ae211d8e2a13c8639039c03a559407300e9755013cdba40084e5002c00a2bf8b162c28b22003804e340831e028404f01e800f003800a08389ca15c400f003800a2708d023468d9a2c28b162c88afe0c79392104400f01383ae02b800e0028b2235c99f9013c00e0028b220138c3a3408dea07f404f003800a2c88b0a2c58afe0838dae3618f6214380ad003c07a0028d020288b222c28b162bf831d002c00a272890603d400b01380720038da636683663e38cde24680662d880e60028bca2008bb6099845a32c80ee00b810e6d2865a1ea816610140e7019a4ba022cf3a03b400b0198d9a369836210e8366360857206d89c2235882a214800a01286ce0ed80060908c023118c7a45f910e7c8841a081906a110400b19780660d983ae3668da6360857202280e6114865600284c203b400b081800903bc36211080ee12b860503bc4420d8834612d8b9a6fa40e7113a62e07a8656052408b0eb845a32c8f6698b81ea1628592130a6f22fe40730bc807a06a88fd003c04e0a789c200383ae337806601c8342022817a03983d22468b6203b80fa0d88db240285820078106200865e0238fba218870e0d1410705e90d220a847a4e440fb27083ae3b7939103bccde2468b6215c84aa12b80ee3278d1e3299c0a20a840a3ce9d9903bc36236c840e1609d99039c9c2013806601c834200383ae30e8d023648d7223f8f6603987b9022c18e24288fe185840212a9a2d01cc04a1b383b605e824d003c9c200380ae10488fe05e83421b3404f2708182346804e3668072104817a0228eca4e440a74f386cd022c18234690d101cc1820138d9a15c8d923468c3a2c48b062bea33e0eb858e0f7850e041802e0078d5e3b386b62708f6601ca3fe02280a6a49804a1b3817a0c640a701ca3fe93e8e3a33e8a5203f86562b682d5022c5be2888e3901ccac6962404f270804e07c9d45013c0a22c18b122be8b420884027009816e5fe937d009c16e00d88422b38f9a0988e1a382802a009819639d8072196a3ca019804a00d82620b183e602b811a02288b60cd804e0a18401022c1ae022883e44e8c71009c03621080263e6802a02b80a68f283a219680ee03e927e1919d45029cf9a00d82622108e1a00983320298b5e23c82fe11841973e6803619680720988e7602b8196458803602b865a01c8f9a0988e76210802a01981ae065c8f23e680363ec8af20988e1a382808a0c58ace210802a00982c604682a21ea82b62a3819621193d5046e2c204641af267879e0da416f00d856e01e411b0ac82f9029cf9a00d826238788420cc837e6738f9a00d884201282c62b38f9a098832a39d807219682ea381816e7518a8e029834a188811a36c41a303f808d049c8aa02340bb00e9709025c8be943808d01fc03a023807e3b693ba0688096355806606b80ba1b8829a25440bb3df8f8e057803a0a681260519256070854e25c80ba36180d906bc0663e3815e44996b205e81260fd82be5bd40973e381a24ee8096057807e3b6803a) (ReplayFast.packedGroup 6 0x9d0402301b803a08a8cbe4f085de1cd401711b80160388032021803630f835207c802238b8e0e01086b699a81aa321403700c801610a86b61a884de1ac80e201b8066044803e00d893607e945a04180820944037019842a197a46601289be059803636880d1044c9a691980ed021c0e200c801624088fa0e2820a36b806e04d804a0c686a21ad86b239c80ed010c1fe0128e2e1824033010802200c81be038806e1188bca2f683520e2820a0ec81c5010c1be038806e010801a02083b2118a7522f6807a36b80860194043044807a038801606f8dae08e84622f281eaa49804a01b80368c7831900bc042007802e08089a506fc01e044802e038806e072838a08280ae0ec8dae04b806606d8b7a03381be70a420304680ed072c02e04481ca0d48bc68c28112038806e01e81c736b806606d80870fe8131005c086080811201e8016018805e36b806603381c60ae423b0d489d211b42030218112072c03e01e411330e8111038d7fa270936208080e2072807a3458352006801e02081a60e141cb03882024d889c236b823a006801e02081a607240e3080936227082423678dae01980ce08e846e4b780e108ee60207940e30eb805e2e0801a007808202182ba30f81f227a8b560a9805e0128a5608ea4ae3b980e1090c9c2017807a345835207c80861bf95b6012423f04b809b02681a508edc561739c3104dc65e269403b00e813508cc03a444422b00e89e1089c03a5d2422300e9551087c03a5d8421b00e96ad06bc1ae023417b25d8179071c2ee08641ab1a882ad065c3123aa4183516804d055deb679b842670940df05581c6037417b2628cbd044c9060d440f74f083d627f40d7060811234840bb01ba7ae02f404f02e912e0e4804d02ec0ba057811605e40bb0e3804f088912e013815e05e404f065822244b936202e89c206a80d6196804e03d821d088c1960e580d704280d5049c14a049421f00e969d035c0d6196804d04fc0e606882f9035c06244b80d629583921978195035c03a035821e04f83220a6805e05e865e44d806617f969d087c1960e4912d035d12e1c6803a5c3860e44b806e087839206582b62b3969e1cb80660f580d63e0865e3a0805e44d8dfa09f421f00e970e44b817a0e48196009805e0a0865e44d407f068807d06dc1b62ee410306d8101069c1b6069421b06d8509085c1b615c40b708a80b5084c22202d414b05280b5068c1a202d420b27280b5081c9b202d420327680b5064c19202d419b06680b5062c18a02d40eb03a80b503cc0f202d403f00f80b5073cb4a07341ff01b83a500ad28a00a41fb0eb852907dc06210f41f3214881d07ac85220a41e72148821023c8b202341e3221808d077c88a02341d7201808d074c87602341c321b808d06ecca602341b3220808d06bcac602341ab00e9705065c03a557418f00e96ed061c03a5d1417f00e957905ec03a5c6416300e92d104fc03a4ae413b00e92d904cc33e2ff842623440f704780f68e086c5048c9ce023411f3a980ff018805d03dc96e9c440bf009805d01fc21e02d407700e8785018d7fa00940031b68001017c03a017976601895760e38295018c05e5d9806205782e1018d6b601f97161d1806202d805e5d988de09280be21fa672291807502fc05e4d8976501fc05e5d9807e4d8887d01fc06202d8372203945a5bea3ea0b88e4a017976609296b60c9877e01dd1de5d090fe26d85760234063018805e0579765018c05e5d981b604582e1017c39602d8376203839255d8dda00f8f4a21f805e27283da018897202380fe02f811d018c34e06c8231017c3762038dda0e495760e580b600f8f4a21f9742017807e0b882765ad405f0e495760e580b600fa5b900dc06e018807604e402700980363e6817900dcf9a01b8036017803600f857103bc1b675140e72b2808d036c5c20d1402b00a80f601f40d30c0813261640a700e9615022d08e325403f15b80a6366803e36b8da603983d20d8808aa0e893603f808e21586fa0348005022c3620f4800222a808e218885604f403f0298da6366856e02b803e081906a058403f15b80a6366808a00f87b6101408b0298d8236b856e36680ae337895610683d203980060368926a0e80fa0dd8cbd00fc0a6366856e02b82ca0028da6048850e0228bca30f8bb61168cb2007803e1a8842a2868822019828e03f80ed022c2ca02b8122143800a019808a983a36a4348a1a28586a210a408b02b8082022413f70084b673e41130028911029c13e15ba83a04480e61ea8166029839d04fe83a039812b0a68935044e83a1968936039c0e60448d9a15b8412a0e806d039c112367856e419821aa0e80e5044c06615b80ae04f8d823698dae64381860f4811203b8006081a83a036812a106892605f418741a84c28ee82ce41b411315b813e3698362360990e36b80ae01980ee081a83a04a811205fccbe050c03a372413f15b813e08180021f2818d04fc56e02b88ae04f80668ee9b821308a660508bae)) (q (ReplayFast.packedGroup 6 0x780160028736009805e0038762000855600186fe1f490ae7248011002c00a3e9a6020fb9fc20489362003811e258801a0898ac240e805e196818e0a08701006c00600088360f0400b00083724d8800e00580721e381760b4894a048821e00281862cf814e2a587ee03080ca0ea8a0a37f817d003c00a076800200793c24d8800e25b88ba3e980060e3837298082221e0821a7f09c7e3738122017816a006832e1fb81e643c81ce09b40170a68015007c396000401705789a600040070c1806e4d88f6e000815e01c800605f801605a8172373878d005c00a005806e057830606180024d8807225b88ba3db832e007a602087401f43c87ee2a586aa03f401701b815e0c1800605f8f6e0489fc1001c38e000c006000810a04a400700580061b880fd001c00200194ea00f801e042802a01b804605183ae0e083f1007c29a00040170418001001cf8e000c10a00187a6000810a1cd80160198026017865e01285fe0564017042800624d401319e8159001c0020428736001803e0668cbe4f0876235080ba477904e0668cbe1cd93c2350876205a8066153853a10b80a1001c002001810a1cd40070008306001800a045801e32f823232d93c2005805e3a9861200440170458025004c03e0528211001c11602f811624d800204585ea4f08306019865a0aa89fd000c00a2e48002022800a0008b9208a800a00580020018caa0618b9201b82b6004835602a873e3ab8512076401700280020018caa06186ca2e4816a008818a06481da1d88d4202e91d647791e232290fe455822a0ad8016014813e25ca391005c00a0ad8b9201ba5a25cea65e2a481a204f824628287ea00540230028002427400700280022e4801e0668089000c002095800200182062e4806e00f837624d803225e91467248b9200d400700080060dd80f9007c03e0818211000cb8e0018b322e4806e00f80020668192003813a05880721d8801e18381820b38eae008897e2a7897a97191464528e3e3908e464259c9246f802602e805e34e86e2743a8123398c12139916e10b811241c868219d8bda0c28a42a378cf237e8225008c03e05280b60688141007c006000819a01c800e1d8803e2e4806e063801e05280b60688075007ce4a2e4897e2a784ea02f400300280062e4803e08482060528072000818e91a8e4a0ad8021000c03e2e3809a0b3834a2bf8b162c8800204d4007001839200740072e4806e00f802e05a8006052803306880b500bc96a22e8b322e4806e00f801225e91464529c9243a802e23d8ce600c4037009865a017867a02940331158b9205b80f203a811a0098376017878e19e865a029402f2e4806e004897a45390e245291be20d8a9e2cc803e0e6816e03080f203a886a0b7811a1fa88ea0098376017878e1b0a8d28e8810d004c03e052807d001c0120cb4003002810a009805e01b803e00086ee33b90c600181ba07d80669c38059007c22209d817d005c1ba049400b27080e2059802e00580d2019801e3608d2208389c201b803a002979e9a8808607b8725007c01e00b8d2200589c2002806603b89a600c80ce010a4ba06d99a600d404300b8d2200588d67139c060549d06740822e01a8cae16d890d00dc2b600b8d2200580ae08380360024033005800a270801e03b802e348803a26982b62e3806602b820e02580e600c808e00dc23e0d2403300b8016348891600e8a8229a81d24fe8711007c9c200280ee00b8d22005820e24589c2002801e9e0817a07583964f08032010834900cc00a27080169e08cbe05d806600e8062015813201387363508155007c02e0058066018805e34880ae00e800a00781120408bca2f6891a8d88b6200d809608f803100dc02e00580663488916270803a018800a26281ea04c8081007c02e0058066018805e348803a24589c2002801e57880969048ff6067a36226280ce2a093c201e87361d8809230f881a06d8442036836a3ba803603d9c81024c02e0058066018805e34880ae0838916035803a07a809e020c082110401f00b8d2200580ae04b803a270800a05e823e06980b206b401b006801d00ec09200289a60058039024c0162d680620178e921c086fe024405701580c6037416727089a60024137199844504cc666449404f19c804d044c666a2741074ee804d040c66697740ab6e0804d026e3ba013407b8d0804d00dc78a0134017266800a27089a603b802e005807a34883e2247979e00d812e02b403726980ee2e3809a0698ace02a8e7600d40e303b8009007c01e069407b270806d00bc00a085800a028807a1639066270802d002c20a002803e034cd2201e409f1b886fe013804a1128195002c03e002891602890660844087805a0de103a29d010c09e0ad810100ecabe3a49b5100cc6e21104017005812200c403708d870239e82c100cc06600581e2077803215f806e36b813100cc016077806e06c81c2078803636b861a00c85aa6cd9a7a10999b500dcbea00c9bc60c399e100cc47e) (ReplayFast.packedGroup 0 0x280022698702)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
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
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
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
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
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
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2171:=zu 41 0 [43,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3304:=zu 63 1 [61,55,47] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3433:=zb 11 1 (by decide)
  intro h16 h32 h70 h78 h82 h84 h87 h92 h96 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30932 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 13 4 (by decide)),(R (zp false [17,33,39] [] 0 0 (by decide)) u82 82),bk1.1.1.1.1.2.1⟩,⟨(R Z988 u87 87),(zp true [7,11,35] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1769,(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),Z1769,Z1769⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R Z188 u84 84),(zb 38 4 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),(R Z188 u84 84)⟩,⟨Z1155,(zp true [7,35,41] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1980,(zp true [25,26,47] [] 0 0 (by decide)),Z1980,Z1980⟩,⟨(R u120 Z2763 120),(zp false [3,39,53] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u16 Z373 16),(R (zp true [7,19] [16] 1 0 (by decide)) u84 84),(zp false [24,29,57] [] 0 0 (by decide)),(R u16 Z373 16)⟩,⟨(R u92 Z1346 92),(zp true [11,47,62] [] 0 0 (by decide)),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2175,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),Z2175,Z2175⟩,⟨(R Z2968 u60 60),(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u32 Z1533 32),(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨bk109.2.1.1.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3197,(zp false [9,23,63] [] 0 0 (by decide)),Z3197,Z3197⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 20 5 (by decide)),(zp false [18,20,39] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1067,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z1067,Z1067⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2575,(R (zp false [3,17,23] [] 0 0 (by decide)) u82 82),Z2575,Z2575⟩⟩,⟨⟨Z261,(m.conC 4 (by decide)),(zp false [20,29,63] [] 0 0 (by decide)),Z261⟩,⟨Z1201,(zp true [7,47,62] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2032,(zp true [26,47,61] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2807,(R (zp false [5,6,63] [] 0 0 (by decide)) u70 70),Z2807,Z2807⟩⟩,⟨⟨Z455,(zp true [11,21] [16] 1 0 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),Z455⟩,⟨(R u92 Z1395 92),(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk43.1.2.2.1.1,(zp false [6,30] [40] 1 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk43.2.2.2.1.1,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u32 Z1573 32),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨bk45.2.1.2.2.2.1,(zp false [23,54] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3236,(R (zp false [17,18,20] [] 0 0 (by decide)) u82 82),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 25 5 (by decide)),(zp false [18,24,33] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1102,(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),Z1102,Z1102⟩,⟨Z1874,(zp true [21,28,47] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨(R Z2651 u56 56),(zp false [3,18,57] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z320,(zb 51 5 (by decide)),(zp false [23,24,51] [] 0 0 (by decide)),Z320⟩,⟨Z1278,(zp true [11,14,21] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2062,(zp true [37,47,62] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R u120 Z2875 120),(R (R (zp false [5,17,57] [] 0 0 (by decide)) u70 70) u82 82),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z501,(zp true [11,47] [32] 0 1 (by decide)),(zp false [30,51,57] [] 0 0 (by decide)),Z501⟩,⟨Z1490,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1490,Z1490⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [17,24] [40] 1 0 (by decide)) u82 82),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u124 (R u92 Z3091 92) 124),(zp false [6,20,51] [] 0 0 (by decide)),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(zp true [28,47] [16] 1 0 (by decide)),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨Z1591,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [30,51] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R u124 Z3291 124),(R (zp false [17,20,51] [] 0 0 (by decide)) u82 82),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨Z141,(m.conC 11 (by decide)),(zp false [18,30,63] [] 0 0 (by decide)),Z141⟩,⟨Z1123,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),Z1123,Z1123⟩,⟨bk109.1.1.2.2.1,(R (zp true [22,25,47] [] 0 0 (by decide)) u87 87),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,24,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z356,(m.conC 7 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),Z356⟩,⟨Z1315,(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),Z1315,Z1315⟩,⟨(R u120 Z2089 120),(zp false [3,29] [46] 0 1 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2891 120),(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1515,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1515,Z1515⟩,⟨bk107.2.1.2.2.1.2,(zp false [18,23] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [9,17,29] [] 0 0 (by decide)) u82 82),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z905,(zp true [41,47] [16] 1 0 (by decide)),Z905,Z905⟩,⟨(R u32 Z1634 32),(zp true [14,26,62] [] 0 0 (by decide)),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u49 Z2505 49),(zp false [51,57] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,(R (zp false [17,24,57] [] 0 0 (by decide)) u82 82),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 17 1 (by decide)),(R (zp false [17,39,53] [] 0 0 (by decide)) u82 82),bk1.1.2.1.1.1⟩,⟨Z995,(zp true [7,11,47] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1774,(R (zp true [19,25,47] [] 0 0 (by decide)) u84 84),Z1774,Z1774⟩,⟨bk49.1.2.2.2.1,(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R Z192 u84 84),(zb 39 5 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),(R Z192 u84 84)⟩,⟨Z1159,(zp true [7,37,38] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨(R Z1991 u70 70),(zp true [25,37,47] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u120 Z2772 120),(zp false [3,51,53] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z398,(zp true [7,47] [16] 0 0 (by decide)),(zp false [24,30,63] [] 0 0 (by decide)),Z398⟩,⟨Z1371,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1371,Z1371⟩,⟨Z2197,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),Z2197,Z2197⟩,⟨(R u124 Z2976 124),(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [14,47] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1538,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1538,Z1538⟩,⟨bk109.1.2.2.1.1,(zp false [20,54] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3202,(zp false [9,24,63] [] 0 0 (by decide)),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 22 4 (by decide)),(zp false [18,23,24] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R Z1089 u87 87),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1837,(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),Z1837,Z1837⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [3,17,51] [] 0 0 (by decide)) u82 82),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z268,(zb 47 3 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),Z268⟩,⟨Z1207,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z1207,Z1207⟩,⟨Z2044,(zp true [28,47,61] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R u120 Z2816 120),(R (zp false [5,9,29] [] 0 0 (by decide)) u70 70),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z472,(zp true [11,25] [16] 1 0 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z472⟩,⟨(R u92 Z1442 92),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2225 43),(R (zp false [9,17] [40] 1 0 (by decide)) u82 82),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R Z774 u80 80),(zp true [25,38] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u32 Z1577 32),(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨bk45.2.2.1.2.1,(zp false [24,30] [46] 0 1 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3246,(R (zp false [17,18,33] [] 0 0 (by decide)) u82 82),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 26 3 (by decide)),(zp false [18,24,63] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1106,(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),Z1106,Z1106⟩,⟨Z1878,(zp true [21,35,62] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨(R u124 (R u120 Z2659 120) 124),(zp false [3,20,30] [] 0 0 (by decide)),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z331,(zb 53 5 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),Z331⟩,⟨Z1287,(zp true [11,14,38] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨(R Z2075 u56 56),(zp true [41,47,61] [] 0 0 (by decide)),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u120 Z2879 120),(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(zp false [33,53,63] [] 0 0 (by decide)),(R Z508 u78 78)⟩,⟨Z1496,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1496,Z1496⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [17,30] [46] 0 1 (by decide)) u82 82),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u124 (R u92 Z3096 92) 124),(zp false [6,29,30] [] 0 0 (by decide)),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(zp true [35,37] [32] 0 1 (by decide)),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨Z1614,(zp true [14,21,61] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨Z2435,(zp false [30,57] [46] 0 1 (by decide)),Z2435,Z2435⟩,⟨(R u124 Z3296 124),(R (zp false [17,23,29] [] 0 0 (by decide)) u82 82),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨Z161,(zb 33 4 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),Z161⟩,⟨(R (R Z1142 u70 70) u82 82),(zp true [7,25,38] [] 0 0 (by decide)),(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨Z1939,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1939,Z1939⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z360,(m.conC 6 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),Z360⟩,⟨Z1325,(zp true [11,25,47] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2093,(zp false [3,39] [46] 0 1 (by decide)),Z2093,Z2093⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [13,38] [16] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1519,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1519,Z1519⟩,⟨bk45.1.2.2.2.1,(zp false [18,51] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [9,17,63] [] 0 0 (by decide)) u82 82),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z936,(zp true [47,61] [32] 0 1 (by decide)),Z936,Z936⟩,⟨(R u32 (R Z1647 u28 28) 32),(zp true [14,37,47] [] 0 0 (by decide)),(R u32 (R Z1647 u28 28) 32),(R u32 (R Z1647 u28 28) 32)⟩,⟨bk113.1.1.1.1.2.2,(zp false [53,63] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3372,(R (zp false [17,29,39] [] 0 0 (by decide)) u82 82),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 17 5 (by decide)),(R (zp false [17,51,63] [] 0 0 (by decide)) u82 82),bk65.1.1.1.2.2.1⟩,⟨Z1002,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z1002,Z1002⟩,⟨Z1779,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1779,Z1779⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 41 3 (by decide)),(zp false [20,24,51] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1163,(zp true [7,37,62] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨(R Z1995 u70 70),(zp true [25,47,62] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2776 120),(zp false [3,53,57] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(zp true [7,61] [32] 0 1 (by decide)),(zp false [24,51,54] [] 0 0 (by decide)),(R (R Z403 u70 70) u80 80)⟩,⟨(R Z1385 u28 28),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2201,(R (zp false [5,51] [46] 0 1 (by decide)) u70 70),Z2201,Z2201⟩,⟨(R u124 Z2985 124),(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [21,25] [16] 1 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1554,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1554,Z1554⟩,⟨bk109.2.1.2.1.1,(zp false [20,63] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3208,(zp false [9,29,57] [] 0 0 (by decide)),Z3208,Z3208⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 23 2 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R Z1094 u87 87),(zp true [7,14,25] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1856,(R (zp true [21,22,61] [] 0 0 (by decide)) u87 87),Z1856,Z1856⟩,⟨bk113.2.1.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z272,(zb 48 0 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),Z272⟩,⟨(R u32 Z1215 32),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2049,(zp true [35,37,61] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R Z2839 u87 87),(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u82 82),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z480,(zp true [11,28] [32] 0 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),Z480⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨bk107.2.1.1.1.1,(zp false [9,29] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(zp true [26,37] [32] 0 1 (by decide)),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨(R u32 Z1581 32),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨bk109.2.1.2.2.1,(zp false [24,63] [46] 0 1 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3261,(R (zp false [17,18,54] [] 0 0 (by decide)) u82 82),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 28 4 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1110,(zp true [7,21,37] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1884,(zp true [21,38,47] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u120 Z2666 120),(zp false [3,23,29] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z347 u87 87),(zb 54 5 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),(R Z347 u87 87)⟩,⟨Z1302,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z1302,Z1302⟩,⟨(R u120 Z2081 120),(zp false [20] [40,46] 1 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2883 120),(R (zp false [5,18,57] [] 0 0 (by decide)) u70 70),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [13,22] [16] 1 0 (by decide)) u78 78) u87 87),(zp false [39,53,63] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1503,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z1503,Z1503⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [17,51] [40] 1 0 (by decide)) u82 82),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3105,(zp false [6,29,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [37,38] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1621 u96 96),(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R Z2483 u80 80),(zp false [33,51] [40] 1 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R u120 Z3304 120),(R (zp false [17,23,51] [] 0 0 (by decide)) u82 82),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨Z166,(zb 35 2 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),Z166⟩,⟨(R (R Z1146 u70 70) u82 82),(zp true [7,25,62] [] 0 0 (by decide)),(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z1956,(R (zp true [22,37,38] [] 0 0 (by decide)) u87 87),Z1956,Z1956⟩,⟨Z2731,(zp false [3,29,57] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z365,(zb 62 4 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),Z365⟩,⟨(R Z1330 u28 28),(zp true [11,28,41] [] 0 0 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2102,(zp false [3,63] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨Z2942,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),Z2942,Z2942⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u32 Z1523 32),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨bk45.1.2.1.2.1,(zp false [18,63] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3171,(zp false [9,18,63] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨Z958,(zp true [61,62] [16] 1 0 (by decide)),Z958,Z958⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [19,21,25] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.2.1,(zp false [57,63] [46] 0 1 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3380,(R (zp false [17,29,57] [] 0 0 (by decide)) u82 82),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 18 5 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1044,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z1044,Z1044⟩,⟨Z1784,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1784,Z1784⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,9,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 42 2 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1168,(zp true [7,41,47] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2020,(zp true [26,37,38] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2787,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),Z2787,Z2787⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [11,13] [32] 0 0 (by decide)) u78 78),(zp false [29,30,51] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨(R u92 Z1390 92),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2205,(R (zp false [5,63] [46] 0 1 (by decide)) u70 70),Z2205,Z2205⟩,⟨Z2989,(R (zp false [5,33,54] [] 0 0 (by decide)) u70 70),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z685 16),(zp true [21,61] [32] 0 1 (by decide)),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R (R Z1568 u78 78) u96 96),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨bk45.2.2.1.1.1,(zp false [23,30] [46] 0 1 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3220,(zp false [9,30,63] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 24 5 (by decide)),(zp false [18,23,57] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1098,(zp true [7,14,61] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1866,(zp true [21,25,61] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2626,(zp false [3,18,39] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z309,(zb 51 0 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),Z309⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨Z2054,(zp true [35,61,62] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u120 Z2870 120),(R (R (zp false [5,17,39] [] 0 0 (by decide)) u70 70) u82 82),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z489,(zp true [11,38] [32] 0 1 (by decide)),(zp false [29,53,63] [] 0 0 (by decide)),Z489⟩,⟨Z1471,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1471,Z1471⟩,⟨bk107.1.2.2.1.1,(R (zp false [17,20] [40] 1 0 (by decide)) u82 82),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u124 Z3079 124),(zp false [6,18,23] [] 0 0 (by decide)),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(zp true [26,47] [32] 0 1 (by decide)),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1585,(R (zp true [14,19,21] [] 0 0 (by decide)) u84 84),Z1585,Z1585⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [29,53] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3267,(R (zp false [17,20,29] [] 0 0 (by decide)) u82 82),Z3267,Z3267⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 31 1 (by decide)),(zp false [18,29,63] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1114,(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),Z1114,Z1114⟩,⟨Z1888,(zp true [21,41,62] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,23,54] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z352 u87 87),(m.conC 8 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),(R Z352 u87 87)⟩,⟨Z1307,(zp true [11,21,47] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨(R u120 Z2085 120),(zp false [3,20] [40] 1 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2887 120),(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(zp false [51,54,57] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨Z1509,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),Z1509,Z1509⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(R (zp false [17,54] [40] 1 0 (by decide)) u82 82),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨bk109.2.2.2.1.2.2,(zp false [6,33,63] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [38,41] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u32 Z1627 32),(zp true [14,25,61] [] 0 0 (by decide)),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨bk49.1.1.1.1.2.2,(zp false [39,53] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3322,(R (zp false [17,23,63] [] 0 0 (by decide)) u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z178,(zb 38 0 (by decide)),(zp false [18,53,63] [] 0 0 (by decide)),Z178⟩,⟨Z1151,(zp true [7,26,62] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1965,(R (zp true [22,47,61] [] 0 0 (by decide)) u87 87),Z1965,Z1965⟩,⟨(R Z2756 u56 56),(zp false [3,30,54] [] 0 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z369,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),(zp false [23,57,63] [] 0 0 (by decide)),Z369⟩,⟨(R u92 Z1337 92),(zp true [11,37,47] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,18] [46] 0 1 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2956,(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),Z2956,Z2956⟩⟩,⟨⟨(R u92 Z607 92),(R (zp true [13,47] [32] 0 0 (by decide)) u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1529,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1529,Z1529⟩,⟨bk109.1.2.2.2.2.1,(zp false [20,29] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3181,(zp false [9,23,30] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (zp true [7,11,19] [] 0 0 (by decide)) u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1754,(R (zp true [19,21,61] [] 0 0 (by decide)) u84 84),Z1754,Z1754⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3415,(R (zp false [17,30,51] [] 0 0 (by decide)) u82 82),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 13 5 (by decide)),(R (zp false [17,33,53] [] 0 0 (by decide)) u82 82),bk1.1.1.1.2.1⟩,⟨Z990,(zp true [7,11,37] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1770,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87),Z1770,Z1770⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z189,(zb 38 5 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),Z189⟩,⟨Z1156,(zp true [7,35,47] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1981,(zp true [25,28,47] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R u120 Z2764 120),(zp false [3,39,54] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z385,(zp true [7,26] [32] 0 1 (by decide)),(zp false [24,29,63] [] 0 0 (by decide)),Z385⟩,⟨(R u92 Z1349 92),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2176,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),Z2176,Z2176⟩,⟨Z2971,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),Z2971,Z2971⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u32 Z1534 32),(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨bk109.2.1.1.2.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3199,(zp false [9,24,29] [] 0 0 (by decide)),Z3199,Z3199⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 21 3 (by decide)),(zp false [18,20,51] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1076,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z1076,Z1076⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [19,61,62] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u82 82),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z262,(zb 47 0 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),Z262⟩,⟨Z1202,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1202,Z1202⟩,⟨Z2035,(zp true [26,47,62] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨(R Z2809 u56 56),(R (R (zp false [5,9,17] [] 0 0 (by decide)) u70 70) u82 82),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z459,(zp true [11,21] [32] 0 1 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),Z459⟩,⟨Z1403,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),Z1403,Z1403⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,30] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk43.2.2.2.2.2.2,(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨Z750,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z750,Z750⟩,⟨(R u32 Z1574 32),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨bk45.2.1.2.1.2.2,(zp false [23,57] [46] 0 1 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3237,(R (zp false [17,18,23] [] 0 0 (by decide)) u82 82),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 26 0 (by decide)),(zp false [18,24,39] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1103,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),Z1103,Z1103⟩,⟨Z1875,(zp true [21,28,61] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R Z2652 u60 60),(zp false [3,18,63] [] 0 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z323,(zb 53 0 (by decide)),(zp false [23,24,54] [] 0 0 (by decide)),Z323⟩,⟨Z1279,(zp true [11,14,25] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2064,(zp true [37,61,62] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R u120 Z2876 120),(R (R (zp false [5,17,63] [] 0 0 (by decide)) u70 70) u82 82),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z505,(zp true [11,61] [32] 0 1 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),Z505⟩,⟨Z1493,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1493,Z1493⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [17,29] [40] 1 0 (by decide)) u82 82),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u124 Z3092 124),(zp false [6,23,29] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u16 Z792 16),(zp true [28,47] [32] 0 1 (by decide)),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1592,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1592,Z1592⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [30,53] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R u120 Z3292 120),(R (zp false [17,20,53] [] 0 0 (by decide)) u82 82),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨Z158,(zb 33 0 (by decide)),(zp false [18,33,51] [] 0 0 (by decide)),Z158⟩,⟨Z1125,(zp true [7,25,26] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨bk109.1.1.2.1.2,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,24,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z357,(zb 61 2 (by decide)),(zp false [23,33,57] [] 0 0 (by decide)),Z357⟩,⟨Z1316,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),Z1316,Z1316⟩,⟨Z2090,(zp false [3,30] [46] 0 1 (by decide)),Z2090,Z2090⟩,⟨(R u120 Z2892 120),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1516,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1516,Z1516⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [18,29] [40] 1 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [9,17,30] [] 0 0 (by decide)) u82 82),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z906,(zp true [41,47] [32] 0 0 (by decide)),Z906,Z906⟩,⟨(R u32 (R u16 Z1635 16) 32),(zp true [14,28,47] [] 0 0 (by decide)),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨bk113.1.1.1.2.1,(zp false [51,63] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3352,(R (zp false [17,24,63] [] 0 0 (by decide)) u82 82),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 17 2 (by decide)),(R (zp false [17,39,63] [] 0 0 (by decide)) u82 82),(R u1 Z18 1)⟩,⟨Z996,(zp true [7,11,61] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1775,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),Z1775,Z1775⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,6,18] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z193 u84 84),(zb 41 0 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),(R Z193 u84 84)⟩,⟨Z1160,(zp true [7,37,41] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R Z1992 u70 70),(zp true [25,38,47] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u120 Z2773 120),(zp false [3,51,54] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(zp true [7,47] [16] 1 0 (by decide)),(zp false [24,33,51] [] 0 0 (by decide)),(R (R Z400 u70 70) u80 80)⟩,⟨(R Z1381 u28 28),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2198,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),Z2198,Z2198⟩,⟨Z2978,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),Z2978,Z2978⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [19,22] [16] 1 0 (by decide)) u84 84) u87 87),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1544,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Z1544,Z1544⟩,⟨bk109.1.2.1.2.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3205,(zp false [9,29,33] [] 0 0 (by decide)),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z35,(zb 22 5 (by decide)),(zp false [18,23,29] [] 0 0 (by decide)),Z35⟩,⟨(R Z1090 u87 87),(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1849,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1849,Z1849⟩,⟨bk113.2.1.2.2.1,(R (zp false [3,17,53] [] 0 0 (by decide)) u82 82),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z269,(zb 47 4 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),Z269⟩,⟨(R u32 Z1209 32),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2046,(zp true [28,47,62] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u120 Z2818 120),(R (zp false [5,9,63] [] 0 0 (by decide)) u70 70),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z474,(zp true [11,26] [16] 1 0 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z474⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [9,17] [46] 0 1 (by decide)) u82 82),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R Z775 u80 80),(zp true [25,47] [16] 1 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u32 Z1578 32),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨bk109.2.2.1.1.1,(zp false [24,51] [40] 1 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3252,(R (zp false [17,18,39] [] 0 0 (by decide)) u82 82),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 28 0 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1107,(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),Z1107,Z1107⟩,⟨Z1879,(zp true [21,37,41] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u120 Z2660 120),(zp false [3,20,39] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z333,(zb 54 0 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),Z333⟩,⟨Z1293,(zp true [11,14,47] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2076,(zp true [41,47,62] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R u120 Z2880 120),(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z509,(R (R (zp true [13,19] [16] 1 0 (by decide)) u78 78) u84 84),(zp false [39,51,54] [] 0 0 (by decide)),Z509⟩,⟨Z1497,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87),Z1497,Z1497⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [17,33] [40] 1 0 (by decide)) u82 82),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u124 (R u92 Z3097 92) 124),(zp false [6,29,33] [] 0 0 (by decide)),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(zp true [35,38] [32] 0 1 (by decide)),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨Z1617,(R (zp true [14,22,25] [] 0 0 (by decide)) u87 87),Z1617,Z1617⟩,⟨(R u16 Z2455 16),(zp false [30,63] [40] 1 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u120 Z3298 120),(R (zp false [17,23,30] [] 0 0 (by decide)) u82 82),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨Z162,(zb 33 5 (by decide)),(zp false [18,39,53] [] 0 0 (by decide)),Z162⟩,⟨(R Z1143 u82 82),(zp true [7,25,41] [] 0 0 (by decide)),(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨Z1943,(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),Z1943,Z1943⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z361 16),(zb 62 1 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),(R u16 Z361 16)⟩,⟨Z1326,(zp true [11,26,28] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨(R u120 Z2094 120),(zp false [3,51] [40] 1 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z559,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),Z559,Z559⟩,⟨(R u32 Z1520 32),(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨bk45.2.1.1.1.1,(zp false [18,51] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3153,(zp false [9,18,23] [] 0 0 (by decide)),Z3153,Z3153⟩⟩,⟨⟨Z941,(zp true [47,62] [16] 1 0 (by decide)),Z941,Z941⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [14,41,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.1.2.1,(zp false [54,63] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3373,(R (zp false [17,29,51] [] 0 0 (by decide)) u82 82),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 18 0 (by decide)),(R (zp false [17,53,54] [] 0 0 (by decide)) u82 82),bk65.1.1.1.1.1⟩,⟨Z1005,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨Z1780,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1780,Z1780⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,6,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 41 4 (by decide)),(zp false [20,24,63] [] 0 0 (by decide)),bk1.2.2.1.2.1.1⟩,⟨Z1164,(zp true [7,38,41] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2006,(zp true [26,28,47] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2779,(zp false [3,53,63] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨(R Z404 u80 80),(zp true [7,62] [32] 0 1 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),(R Z404 u80 80)⟩,⟨(R u92 Z1387 92),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2202,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),Z2202,Z2202⟩,⟨(R u124 Z2986 124),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z676,(zp true [21,47] [16] 1 0 (by decide)),Z676,Z676⟩,⟨Z1563,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1563,Z1563⟩,⟨(R u109 Z2328 109),(zp false [23,24] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,(zp false [9,29,63] [] 0 0 (by decide)),Z3209,Z3209⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 24 0 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1095,(zp true [7,14,26] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1858,(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),Z1858,Z1858⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,18,24] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z273,(zb 48 1 (by decide)),(zp false [20,51,63] [] 0 0 (by decide)),Z273⟩,⟨(R u32 Z1218 32),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2050,(zp true [35,37,62] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u120 Z2867 120),(R (R (zp false [5,17,24] [] 0 0 (by decide)) u70 70) u82 82),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z484,(zp true [11,35] [16] 1 0 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),Z484⟩,⟨Z1466,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z1466,Z1466⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,30] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [6,17,29] [] 0 0 (by decide)) u82 82),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z781 16),(zp true [26,38] [32] 0 1 (by decide)),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u32 Z1582 32),(R (zp true [13,47,61] [] 0 0 (by decide)) u78 78),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨bk109.2.1.2.2.2.1,(zp false [29,30] [46] 0 1 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3262,(R (zp false [17,18,63] [] 0 0 (by decide)) u82 82),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 29 2 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1111,(zp true [7,21,47] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1885,(zp true [21,38,61] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u124 (R u120 Z2671 120) 124),(zp false [3,23,30] [] 0 0 (by decide)),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R Z349 u87 87),(m.conC 9 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),(R Z349 u87 87)⟩,⟨Z1304,(zp true [11,21,26] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨Z2082,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),Z2082,Z2082⟩,⟨(R u120 Z2884 120),(R (zp false [5,18,63] [] 0 0 (by decide)) u70 70),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87),(zp false [39,54,63] [] 0 0 (by decide)),bk43.1.1.2.1.2.1⟩,⟨Z1504,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),Z1504,Z1504⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [17,51] [46] 0 1 (by decide)) u82 82),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [6,29,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [37,47] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R Z1622 u87 87) u96 96),(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R Z2484 u80 80),(zp false [33,53] [40] 1 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (zp false [17,23,53] [] 0 0 (by decide)) u82 82),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨Z167,(zb 37 0 (by decide)),(zp false [18,51,57] [] 0 0 (by decide)),Z167⟩,⟨(R (R Z1147 u70 70) u82 82),(zp true [7,26,28] [] 0 0 (by decide)),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z1959,(R (zp true [22,37,47] [] 0 0 (by decide)) u87 87),Z1959,Z1959⟩,⟨Z2734,(zp false [3,29,63] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z366,(zb 62 5 (by decide)),(zp false [23,51,63] [] 0 0 (by decide)),Z366⟩,⟨(R Z1333 u28 28),(zp true [11,28,47] [] 0 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,63] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2946,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u92 Z594 92),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1525,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1525,Z1525⟩,⟨bk45.2.1.1.2.2.2,(zp false [20,23] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3173,(zp false [9,20,29] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨Z959,(zp true [61,62] [32] 0 1 (by decide)),Z959,Z959⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,21,26] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3384,(R (zp false [17,29,63] [] 0 0 (by decide)) u82 82),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 20 0 (by decide)),(zp false [18,20,24] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1063,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z1063,Z1063⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,9,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 44 0 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1169,(zp true [7,41,61] [] 0 0 (by decide)),Z1169,Z1169⟩,⟨Z2021,(zp true [26,37,47] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2801,(R (zp false [5,6,24] [] 0 0 (by decide)) u70 70),Z2801,Z2801⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(zp false [29,30,53] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨(R u92 Z1391 92),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,20] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2990,(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),Z2990,Z2990⟩⟩,⟨⟨Z688,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),Z688,Z688⟩,⟨(R (R Z1569 u78 78) u96 96),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨bk45.2.2.1.1.2.2,(zp false [23,51] [40] 1 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3232,(zp false [9,33,63] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 25 0 (by decide)),(zp false [18,23,63] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1099,(zp true [7,14,62] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1867,(zp true [21,25,62] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2628,(zp false [3,18,51] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z310,(zb 51 1 (by decide)),(zp false [23,24,30] [] 0 0 (by decide)),Z310⟩,⟨Z1254,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨Z2056,(zp true [37,38,47] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R u120 Z2872 120),(R (R (zp false [5,17,51] [] 0 0 (by decide)) u70 70) u82 82),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z495,(zp true [11,41] [32] 0 1 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),Z495⟩,⟨Z1487,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1487,Z1487⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [17,20] [46] 0 1 (by decide)) u82 82),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u124 (R u92 Z3082 92) 124),(zp false [6,18,29] [] 0 0 (by decide)),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(zp true [26,61] [32] 0 1 (by decide)),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨Z1587,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z1587,Z1587⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [29,53] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R u32 Z3268 32),(R (zp false [17,20,30] [] 0 0 (by decide)) u82 82),(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 31 3 (by decide)),(zp false [18,30,33] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1115,(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),Z1115,Z1115⟩,⟨Z1889,(zp true [21,47,61] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk49.2.2.1.2.2.1,(zp false [3,23,57] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z353,(m.conC 0 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),Z353⟩,⟨Z1312,(zp true [11,21,61] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2086,(zp false [3,23] [40] 1 0 (by decide)),Z2086,Z2086⟩,⟨(R u120 Z2888 120),(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(zp false [51,54,63] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨Z1510,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u87 87),Z1510,Z1510⟩,⟨bk107.2.1.2.1.1,(R (zp false [17,63] [40] 1 0 (by decide)) u82 82),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [6,51,54] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z894,(zp true [38,47] [32] 0 1 (by decide)),Z894,Z894⟩,⟨(R u32 (R u16 Z1628 16) 32),(zp true [14,26,28] [] 0 0 (by decide)),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨bk49.1.1.1.2.1,(zp false [39,63] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3325,(R (zp false [17,24,29] [] 0 0 (by decide)) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z180,(zb 38 1 (by decide)),(zp false [18,54,57] [] 0 0 (by decide)),Z180⟩,⟨Z1152,(zp true [7,28,41] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1967,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),Z1967,Z1967⟩,⟨(R Z2757 u56 56),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),(zp false [24,29,30] [] 0 0 (by decide)),(R u16 Z370 16)⟩,⟨Z1340,(zp true [11,38,47] [] 0 0 (by decide)),Z1340,Z1340⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2963,(R (zp false [5,24,30] [] 0 0 (by decide)) u70 70),Z2963,Z2963⟩⟩,⟨⟨(R u92 Z611 92),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u32 Z1530 32),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨bk109.1.2.2.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3182,(zp false [9,23,33] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1755,(R (zp true [19,21,62] [] 0 0 (by decide)) u84 84),Z1755,Z1755⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [3,5,24] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3417,(R (zp false [17,30,53] [] 0 0 (by decide)) u82 82),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 14 4 (by decide)),(R (zp false [17,33,57] [] 0 0 (by decide)) u82 82),bk1.1.1.2.1.2.1⟩,⟨Z992,(zp true [7,11,38] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1771,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u84 84) u87 87),Z1771,Z1771⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 39 1 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),(R Z190 u84 84)⟩,⟨Z1157,(zp true [7,35,61] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1986,(zp true [25,28,61] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2770,(zp false [3,39,57] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z386,(zp true [7,28] [32] 0 1 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),Z386⟩,⟨(R Z1358 u82 82),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2177,(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),Z2177,Z2177⟩,⟨(R u124 Z2973 124),(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [14,38] [32] 0 1 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R u32 Z1535 32),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨bk109.2.1.1.1.2,(zp false [20,53] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3200,(zp false [9,24,30] [] 0 0 (by decide)),Z3200,Z3200⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 22 2 (by decide)),(zp false [18,20,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1077,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z1077,Z1077⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [21,22,25] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [3,17,30] [] 0 0 (by decide)) u82 82),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z263,(zb 47 1 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),Z263⟩,⟨(R u32 Z1203 32),(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2041,(zp true [28,35,61] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R Z2810 u56 56),(R (zp false [5,9,18] [] 0 0 (by decide)) u70 70),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z463,(R (zp true [11,22] [16] 1 0 (by decide)) u87 87),(zp false [29,33,54] [] 0 0 (by decide)),Z463⟩,⟨Z1404,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),Z1404,Z1404⟩,⟨bk43.1.2.1.2.2.1,(zp false [6,54] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [22,61] [16] 1 0 (by decide)) u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u32 Z1575 32),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨bk45.2.1.2.1.2.1,(zp false [23,63] [46] 0 1 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3239,(R (zp false [17,18,29] [] 0 0 (by decide)) u82 82),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(zb 26 1 (by decide)),(zp false [18,24,51] [] 0 0 (by decide)),(R (R Z87 u70 70) u82 82)⟩,⟨Z1104,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),Z1104,Z1104⟩,⟨Z1876,(zp true [21,35,37] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R (R Z2653 u56 56) u60 60),(zp false [3,20,23] [] 0 0 (by decide)),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z328,(zb 53 2 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),Z328⟩,⟨Z1281,(zp true [11,14,35] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨Z2067,(zp true [38,41,47] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨(R u120 Z2877 120),(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z506 u78 78),(zp true [11,62] [32] 0 1 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),(R Z506 u78 78)⟩,⟨Z1494,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z1494,Z1494⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [17,29] [46] 0 1 (by decide)) u82 82),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u124 (R u92 Z3093 92) 124),(zp false [6,23,63] [] 0 0 (by decide)),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(zp true [28,61] [16] 1 0 (by decide)),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨Z1610,(zp true [14,21,28] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [30,54] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3293,(R (zp false [17,20,63] [] 0 0 (by decide)) u82 82),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z159,(zb 33 1 (by decide)),(zp false [18,33,57] [] 0 0 (by decide)),Z159⟩,⟨Z1130,(zp true [7,25,35] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.1,(zp false [3,29,30] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u16 Z358 16),(zb 61 4 (by decide)),(zp false [23,33,63] [] 0 0 (by decide)),(R u16 Z358 16)⟩,⟨Z1317,(R (zp true [11,22,61] [] 0 0 (by decide)) u87 87),Z1317,Z1317⟩,⟨(R u120 Z2091 120),(zp false [3,33] [40] 1 0 (by decide)),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2893,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z2893,Z2893⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1517,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1517,Z1517⟩,⟨bk107.2.1.1.2.2.1,(zp false [18,29] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk109.2.2.2.2.1,(R (zp false [9,17,33] [] 0 0 (by decide)) u82 82),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z907,(zp true [41,47] [32] 0 1 (by decide)),Z907,Z907⟩,⟨(R u32 (R u16 Z1641 16) 32),(zp true [14,28,62] [] 0 0 (by decide)),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨bk113.1.1.1.2.2.1,(zp false [51,63] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3357,(R (zp false [17,29,30] [] 0 0 (by decide)) u82 82),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 17 3 (by decide)),(R (zp false [17,51,53] [] 0 0 (by decide)) u82 82),bk65.1.1.1.1.2.1⟩,⟨Z999,(zp true [7,11,62] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1776,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),Z1776,Z1776⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,6,23] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z194,(zb 41 1 (by decide)),(zp false [20,23,63] [] 0 0 (by decide)),Z194⟩,⟨Z1161,(zp true [7,37,47] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R Z1993 u70 70),(zp true [25,41,47] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u120 Z2774 120),(zp false [3,51,57] [] 0 0 (by decide)),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zp true [7,47] [32] 0 0 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),(R (R Z401 u70 70) u80 80)⟩,⟨(R Z1382 u28 28),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2199,(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),Z2199,Z2199⟩,⟨(R u124 Z2983 124),(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1550,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1550,Z1550⟩,⟨bk109.1.2.1.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3206,(zp false [9,29,51] [] 0 0 (by decide)),Z3206,Z3206⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 23 0 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R Z1091 u87 87),(zp true [7,14,21] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1850,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1850,Z1850⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [3,17,54] [] 0 0 (by decide)) u82 82),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z270,(m.conC 10 (by decide)),(zp false [20,39,63] [] 0 0 (by decide)),Z270⟩,⟨(R u32 Z1212 32),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2047,(zp true [35,37,41] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u120 Z2819 120),(R (R (zp false [5,17,18] [] 0 0 (by decide)) u70 70) u82 82),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z475,(zp true [11,26] [32] 0 1 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),Z475⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨bk107.1.2.2.2.2.2,(zp false [9,20] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨Z776,(zp true [25,47] [32] 0 0 (by decide)),Z776,Z776⟩,⟨(R u32 Z1579 32),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨bk109.2.1.2.2.2.2,(zp false [24,51] [46] 0 1 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3258,(R (zp false [17,18,51] [] 0 0 (by decide)) u82 82),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 28 1 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1108,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),Z1108,Z1108⟩,⟨Z1880,(zp true [21,37,47] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R u124 Z2662 124),(zp false [3,20,54] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z335,(zb 54 1 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),Z335⟩,⟨Z1299,(R (zp true [11,19,21] [] 0 0 (by decide)) u84 84),Z1299,Z1299⟩,⟨(R u120 Z2078 120),(zp true [41,61,62] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2881 120),(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(zp false [39,51,57] [] 0 0 (by decide)),(R Z510 u78 78)⟩,⟨Z1498,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1498,Z1498⟩,⟨bk43.2.1.2.1.1,(R (zp false [17,39] [40] 1 0 (by decide)) u82 82),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u124 (R u92 Z3098 92) 124),(zp false [6,29,39] [] 0 0 (by decide)),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [35,41] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨Z2456,(zp false [30,63] [46] 0 1 (by decide)),Z2456,Z2456⟩,⟨(R u124 (R u120 Z3301 120) 124),(R (zp false [17,23,33] [] 0 0 (by decide)) u82 82),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩⟩,⟨⟨⟨Z163,(zb 35 0 (by decide)),(zp false [18,39,57] [] 0 0 (by decide)),Z163⟩,⟨(R (R Z1144 u70 70) u82 82),(zp true [7,25,47] [] 0 0 (by decide)),(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨Z1953,(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),Z1953,Z1953⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z363,(zb 62 2 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),Z363⟩,⟨Z1327,(zp true [11,26,47] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨(R u120 Z2095 120),(zp false [3,51] [46] 0 1 (by decide)),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z565,(R (zp true [13,38] [32] 0 0 (by decide)) u78 78),Z565,Z565⟩,⟨(R u32 Z1521 32),(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨bk45.1.2.2.1.2.1,(zp false [18,53] [46] 0 1 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3158,(zp false [9,18,29] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨Z945,(zp true [47,62] [32] 0 0 (by decide)),Z945,Z945⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [14,47,61] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.2.1.2.2,(zp false [54,63] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3375,(R (zp false [17,29,53] [] 0 0 (by decide)) u82 82),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 18 1 (by decide)),(R (zp false [17,53,63] [] 0 0 (by decide)) u82 82),bk65.1.1.1.1.2.2⟩,⟨Z1008,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z1008,Z1008⟩,⟨Z1781,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1781,Z1781⟩,⟨bk113.1.2.2.1.1,(zp false [3,6,63] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 41 5 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1166,(zp true [7,38,61] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z2017,(zp true [26,28,62] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2780,(zp false [3,57,63] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (zp true [11,13] [16] 0 0 (by decide)) u78 78),(zp false [24,51,63] [] 0 0 (by decide)),(R (R Z405 u70 70) u80 80)⟩,⟨(R u92 Z1388 92),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2203,(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),Z2203,Z2203⟩,⟨(R u124 Z2987 124),(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z682 16),(zp true [21,47] [32] 0 1 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R Z1566 u78 78) u96 96),(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨Z2329,(zp false [23,29] [40] 1 0 (by decide)),Z2329,Z2329⟩,⟨Z3210,(zp false [9,30,51] [] 0 0 (by decide)),Z3210,Z3210⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 24 2 (by decide)),(zp false [18,23,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1096,(zp true [7,14,41] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1859,(zp true [21,25,28] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z300,(zb 48 4 (by decide)),(zp false [20,53,63] [] 0 0 (by decide)),Z300⟩,⟨(R Z1224 u56 56),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2051,(zp true [35,47,61] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u120 Z2868 120),(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u82 82),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z485,(zp true [11,37] [32] 0 1 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),Z485⟩,⟨Z1467,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),Z1467,Z1467⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,63] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [6,17,53] [] 0 0 (by decide)) u82 82),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(zp true [26,47] [16] 1 0 (by decide)),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1583,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1583,Z1583⟩,⟨bk109.2.1.2.1.2,(zp false [29,51] [40] 1 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3263,(R (zp false [17,20,23] [] 0 0 (by decide)) u82 82),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 5 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1112,(zp true [7,21,61] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1886,(zp true [21,38,62] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2681,(zp false [3,23,39] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R Z350 u87 87),(zb 57 3 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),(R Z350 u87 87)⟩,⟨Z1305,(zp true [11,21,28] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨(R u120 Z2083 120),(R (zp false [3,17] [40] 1 0 (by decide)) u82 82),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2885 120),(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(zp false [39,57,63] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1506,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1506,Z1506⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [17,53] [40] 1 0 (by decide)) u82 82),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk45.2.2.2.1.1,(zp false [6,29,63] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [37,61] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R Z1623 u87 87) u96 96),(zp true [14,25,28] [] 0 0 (by decide)),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R Z2485 u80 80),(zp false [33,63] [40] 1 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3318,(R (zp false [17,23,54] [] 0 0 (by decide)) u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z172,(zb 37 1 (by decide)),(zp false [18,51,63] [] 0 0 (by decide)),Z172⟩,⟨Z1149,(zp true [7,26,41] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1962,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z1962,Z1962⟩,⟨Z2743,(zp false [3,30,39] [] 0 0 (by decide)),Z2743,Z2743⟩⟩,⟨⟨(R u16 Z367 16),(zp true [7,11] [16] 1 0 (by decide)),(zp false [23,53,63] [] 0 0 (by decide)),(R u16 Z367 16)⟩,⟨(R u92 Z1334 92),(zp true [11,28,61] [] 0 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp false [5,17] [40] 1 0 (by decide)) u70 70) u82 82),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2952,(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),Z2952,Z2952⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [13,47] [16] 0 0 (by decide)) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1526,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1526,Z1526⟩,⟨(R u45 Z2312 45),(zp false [20,23] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3176,(zp false [9,23,24] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z960,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1731,(R (zp true [19,21,41] [] 0 0 (by decide)) u84 84),Z1731,Z1731⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [3,5,17] [] 0 0 (by decide)) u70 70) u82 82),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3385,(R (zp false [17,30,33] [] 0 0 (by decide)) u82 82),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 20 1 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1064,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z1064,Z1064⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,17,18] [] 0 0 (by decide)) u82 82),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 44 1 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1172,(zp true [7,41,62] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z2022,(zp true [26,38,47] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2802,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),Z2802,Z2802⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [11,14] [16] 1 0 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨(R u92 Z1392 92),(R (R (zp true [13,19,21] [] 0 0 (by decide)) u78 78) u84 84),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk43.2.1.1.1.1,(zp false [6,20] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2997,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),Z2997,Z2997⟩⟩,⟨⟨Z696,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),Z696,Z696⟩,⟨(R (R Z1571 u78 78) u96 96),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨bk45.2.1.2.2.2.2,(zp false [23,51] [46] 0 1 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3234,(zp false [9,51,63] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 25 2 (by decide)),(zp false [18,24,29] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1100,(R (zp true [7,19,21] [] 0 0 (by decide)) u84 84),Z1100,Z1100⟩,⟨Z1869,(zp true [21,26,47] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R (R Z2649 u56 56) u60 60),(zp false [3,18,53] [] 0 0 (by decide)),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z316,(zb 51 2 (by decide)),(zp false [23,24,33] [] 0 0 (by decide)),Z316⟩,⟨Z1255,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1255,Z1255⟩,⟨Z2058,(zp true [37,41,47] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨(R u120 Z2873 120),(R (R (zp false [5,17,53] [] 0 0 (by decide)) u70 70) u82 82),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z499,(zp true [11,47] [16] 1 0 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),Z499⟩,⟨Z1488,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1488,Z1488⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [17,23] [40] 1 0 (by decide)) u82 82),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u124 (R u92 Z3085 92) 124),(zp false [6,18,53] [] 0 0 (by decide)),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(zp true [26,62] [32] 0 1 (by decide)),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨Z1589,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1589,Z1589⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [29,63] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R u32 Z3274 32),(R (zp false [17,20,33] [] 0 0 (by decide)) u82 82),(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 31 4 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1116,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z1116,Z1116⟩,⟨bk45.1.1.2.2.1,(zp true [21,47,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.2.1.2.1,(zp false [3,23,63] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z354,(m.conC 1 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),Z354⟩,⟨Z1313,(zp true [11,21,62] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨(R u120 Z2087 120),(zp false [3,23] [46] 0 1 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2889 120),(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(zp false [51,57,63] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨Z1513,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),Z1513,Z1513⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [17,63] [46] 0 1 (by decide)) u82 82),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk109.2.2.2.1.1,(R (zp false [9,17,23] [] 0 0 (by decide)) u82 82),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨Z897,(zp true [38,61] [32] 0 1 (by decide)),Z897,Z897⟩,⟨(R u32 Z1629 32),(zp true [14,26,37] [] 0 0 (by decide)),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨bk49.1.1.2.1.2.1,(zp false [51,53] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3326,(R (zp false [17,24,30] [] 0 0 (by decide)) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z182,(zb 38 2 (by decide)),(zp false [18,57,63] [] 0 0 (by decide)),Z182⟩,⟨Z1153,(zp true [7,28,47] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1970,(R (zp true [22,61,62] [] 0 0 (by decide)) u87 87),Z1970,Z1970⟩,⟨Z2759,(zp false [3,33,53] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(zp false [24,29,39] [] 0 0 (by decide)),(R u16 Z371 16)⟩,⟨Z1343,(zp true [11,41,47] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨Z2155,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z2155,Z2155⟩,⟨Z2965,(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),Z2965,Z2965⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u32 Z1531 32),(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨bk109.2.1.1.1.1,(zp false [20,30] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3184,(zp false [9,23,53] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(zp true [7,11,26] [] 0 0 (by decide)),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1756,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u84 84) u87 87),Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3418,(R (zp false [17,30,57] [] 0 0 (by decide)) u82 82),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 17 0 (by decide)),(R (zp false [17,39,51] [] 0 0 (by decide)) u82 82),bk1.1.1.2.2.2.1⟩,⟨Z993,(zp true [7,11,41] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1772,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u87 87),Z1772,Z1772⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,5,57] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R Z191 u84 84),(zb 39 4 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),(R Z191 u84 84)⟩,⟨Z1158,(zp true [7,35,62] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1990,(zp true [25,37,41] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R u120 Z2771 120),(zp false [3,39,63] [] 0 0 (by decide)),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z389,(zp true [7,37] [32] 0 1 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),Z389⟩,⟨Z1360,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),Z1360,Z1360⟩,⟨Z2178,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),Z2178,Z2178⟩,⟨(R u124 Z2975 124),(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [14,47] [16] 1 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1536,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1536,Z1536⟩,⟨bk109.1.2.1.2.2.2,(zp false [20,53] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3201,(zp false [9,24,57] [] 0 0 (by decide)),Z3201,Z3201⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 22 3 (by decide)),(zp false [18,20,63] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1088,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z1088,Z1088⟩,⟨Z1833,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1833,Z1833⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [3,17,39] [] 0 0 (by decide)) u82 82),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z267,(zb 47 2 (by decide)),(zp false [20,30,63] [] 0 0 (by decide)),Z267⟩,⟨(R u32 Z1206 32),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2043,(zp true [28,41,47] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u120 Z2815 120),(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z466,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(zp false [29,33,63] [] 0 0 (by decide)),Z466⟩,⟨Z1412,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Z1412,Z1412⟩,⟨bk43.2.1.1.2.1.2,(zp false [6,63] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(R (zp false [5,51,54] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [22,61] [32] 0 1 (by decide)) u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u32 Z1576 32),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨bk45.2.1.2.1.1,(zp false [24,29] [40] 1 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3241,(R (zp false [17,18,30] [] 0 0 (by decide)) u82 82),Z3241,Z3241⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 26 2 (by decide)),(zp false [18,24,54] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1105,(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),Z1105,Z1105⟩,⟨Z1877,(zp true [21,35,61] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R (R Z2654 u56 56) u60 60),(zp false [3,20,29] [] 0 0 (by decide)),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z330,(zb 53 4 (by decide)),(zp false [23,24,63] [] 0 0 (by decide)),Z330⟩,⟨Z1286,(zp true [11,14,37] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨(R Z2072 u56 56),(zp true [38,47,61] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 Z2878 120),(R (zp false [5,18,24] [] 0 0 (by decide)) u70 70),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(zp false [33,51,57] [] 0 0 (by decide)),(R Z507 u78 78)⟩,⟨Z1495,(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),Z1495,Z1495⟩,⟨(R u107 Z2241 107),(R (zp false [17,30] [40] 1 0 (by decide)) u82 82),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 (R u92 Z3094 92) 124),(zp false [6,24,29] [] 0 0 (by decide)),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(zp true [28,62] [32] 0 1 (by decide)),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨Z1611,(zp true [14,21,47] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [30,54] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (zp false [17,23,24] [] 0 0 (by decide)) u82 82),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨Z160,(zb 33 2 (by decide)),(zp false [18,33,63] [] 0 0 (by decide)),Z160⟩,⟨Z1136,(zp true [7,25,37] [] 0 0 (by decide)),Z1136,Z1136⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.2.1.1,(zp false [3,29,33] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z359,(zb 62 0 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),Z359⟩,⟨Z1324,(zp true [11,25,28] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨(R u120 Z2092 120),(zp false [3,39] [40] 1 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨bk49.2.2.2.1.1,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1518,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1518,Z1518⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [18,30] [46] 0 1 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [9,17,57] [] 0 0 (by decide)) u82 82),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z908,(zp true [47,61] [16] 1 0 (by decide)),Z908,Z908⟩,⟨(R u32 (R u16 Z1645 16) 32),(zp true [14,35,47] [] 0 0 (by decide)),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨bk113.1.1.1.2.2.2,(zp false [53,63] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3359,(R (zp false [17,29,33] [] 0 0 (by decide)) u82 82),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 17 4 (by decide)),(R (zp false [17,51,54] [] 0 0 (by decide)) u82 82),bk65.1.1.1.2.1⟩,⟨Z1001,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨Z1778,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Z1778,Z1778⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,6,29] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 41 2 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1162,(zp true [7,37,61] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨(R Z1994 u70 70),(zp true [25,47,61] [] 0 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2775 120),(zp false [3,51,63] [] 0 0 (by decide)),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z402 u70 70),(zp true [7,47] [32] 0 1 (by decide)),(zp false [24,39,63] [] 0 0 (by decide)),(R Z402 u70 70)⟩,⟨(R Z1383 u28 28),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2200,(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),Z2200,Z2200⟩,⟨(R u124 Z2984 124),(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1552,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1552,Z1552⟩,⟨bk109.1.2.1.1.2,(zp false [20,63] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3207,(zp false [9,29,53] [] 0 0 (by decide)),Z3207,Z3207⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 23 1 (by decide)),(zp false [18,23,33] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1093,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),Z1093,Z1093⟩,⟨Z1853,(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),Z1853,Z1853⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,17,63] [] 0 0 (by decide)) u82 82),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z271,(zb 47 5 (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),Z271⟩,⟨Z1213,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1213,Z1213⟩,⟨Z2048,(zp true [35,37,47] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u120 Z2821 120),(R (R (zp false [5,17,20] [] 0 0 (by decide)) u70 70) u82 82),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z478,(zp true [11,28] [16] 1 0 (by decide)),(zp false [29,39,63] [] 0 0 (by decide)),Z478⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,24] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.2.1.1,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z778 16),(zp true [25,47] [32] 0 1 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u32 Z1580 32),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨bk109.2.2.1.1.2,(zp false [24,63] [40] 1 0 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨Z3260,(R (zp false [17,18,53] [] 0 0 (by decide)) u82 82),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 28 2 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1109,(zp true [7,21,35] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1882,(zp true [21,37,62] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u124 (R u120 Z2665 120) 124),(zp false [3,23,24] [] 0 0 (by decide)),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z344,(m.conC 3 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),Z344⟩,⟨Z1301,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),Z1301,Z1301⟩,⟨Z2080,(zp true [47,61,62] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R u120 Z2882 120),(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(zp false [39,51,63] [] 0 0 (by decide)),(R Z511 u78 78)⟩,⟨Z1499,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z1499,Z1499⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [17,39] [46] 0 1 (by decide)) u82 82),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u124 Z3099 124),(zp false [6,29,51] [] 0 0 (by decide)),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [35,61] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1620 u87 87) u96 96),(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨Z2482,(zp false [33,39] [40] 1 0 (by decide)),Z2482,Z2482⟩,⟨(R u124 Z3302 124),(R (zp false [17,23,39] [] 0 0 (by decide)) u82 82),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨Z164,(zb 35 1 (by decide)),(zp false [18,39,63] [] 0 0 (by decide)),Z164⟩,⟨(R Z1145 u70 70),(zp true [7,25,61] [] 0 0 (by decide)),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1955,(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),Z1955,Z1955⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u16 Z364 16),(zb 62 3 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),(R u16 Z364 16)⟩,⟨(R Z1328 u28 28),(zp true [11,26,61] [] 0 0 (by decide)),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2097,(zp false [3,53] [40] 1 0 (by decide)),Z2097,Z2097⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u32 Z1522 32),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨bk45.1.2.1.2.2.1,(zp false [18,63] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3169,(zp false [9,18,30] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨Z957,(zp true [47,62] [32] 0 1 (by decide)),Z957,Z957⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [14,47,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.2.1,(zp false [57,63] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3378,(R (zp false [17,29,54] [] 0 0 (by decide)) u82 82),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 18 2 (by decide)),(R (zp false [17,57,63] [] 0 0 (by decide)) u82 82),bk65.1.1.2.1.2.1⟩,⟨Z1042,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1782,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),Z1782,Z1782⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 42 0 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1167,(zp true [7,38,62] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2018,(zp true [26,35,47] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2785,(R (R (zp false [5,6,17] [] 0 0 (by decide)) u70 70) u82 82),Z2785,Z2785⟩⟩,⟨⟨Z406,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),(zp false [24,57,63] [] 0 0 (by decide)),Z406⟩,⟨(R u92 Z1389 92),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2204,(R (zp false [5,63] [40] 1 0 (by decide)) u70 70),Z2204,Z2204⟩,⟨(R u124 Z2988 124),(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z683 16),(zp true [21,61] [16] 1 0 (by decide)),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R Z1567 u96 96),(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨bk45.2.2.1.1.2.1,(zp false [23,29] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3211,(zp false [9,30,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 24 4 (by decide)),(zp false [18,23,54] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1097,(zp true [7,14,47] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1864,(zp true [21,25,47] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,18,30] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z308,(zb 48 5 (by decide)),(zp false [20,57,63] [] 0 0 (by decide)),Z308⟩,⟨(R u120 Z1243 120),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2053,(zp true [35,47,62] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨(R u120 Z2869 120),(R (R (zp false [5,17,30] [] 0 0 (by decide)) u70 70) u82 82),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z488,(zp true [11,38] [16] 1 0 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z488⟩,⟨Z1468,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1468,Z1468⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [17,18] [46] 0 1 (by decide)) u82 82),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [6,17,54] [] 0 0 (by decide)) u82 82),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z784 16),(zp true [26,47] [32] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1584,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z1584,Z1584⟩,⟨(R Z2381 u78 78),(zp false [29,51] [46] 0 1 (by decide)),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3264,(R (zp false [17,20,24] [] 0 0 (by decide)) u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 31 0 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1113,(zp true [7,21,62] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1887,(zp true [21,41,47] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z351 u87 87),(m.conC 2 (by decide)),(zp false [23,29,63] [] 0 0 (by decide)),(R Z351 u87 87)⟩,⟨Z1306,(zp true [11,21,37] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2084,(R (zp false [3,17] [46] 0 1 (by decide)) u82 82),Z2084,Z2084⟩,⟨(R u120 Z2886 120),(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(zp false [51,53,63] [] 0 0 (by decide)),bk43.1.1.1.2.2.2⟩,⟨Z1507,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z1507,Z1507⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [17,53] [46] 0 1 (by decide)) u82 82),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [6,30,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [37,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1624 u87 87),(zp true [14,25,47] [] 0 0 (by decide)),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R Z2486 u80 80),(zp false [39,51] [40] 1 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3321,(R (zp false [17,23,57] [] 0 0 (by decide)) u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z176,(zb 37 3 (by decide)),(zp false [18,53,54] [] 0 0 (by decide)),Z176⟩,⟨Z1150,(zp true [7,26,47] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1964,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z1964,Z1964⟩,⟨Z2754,(zp false [3,30,51] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R u16 Z368 16),(zp true [7,11] [32] 0 1 (by decide)),(zp false [23,54,57] [] 0 0 (by decide)),(R u16 Z368 16)⟩,⟨(R u92 Z1336 92),(zp true [11,35,47] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [5,17] [46] 0 1 (by decide)) u70 70) u82 82),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2953,(R (zp false [5,23,63] [] 0 0 (by decide)) u70 70),Z2953,Z2953⟩⟩,⟨⟨(R u92 Z605 92),(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1528,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1528,Z1528⟩,⟨bk109.1.2.2.2.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3180,(zp false [9,23,29] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨Z982,(zp true [7,11,14] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1742,(R (zp true [19,21,47] [] 0 0 (by decide)) u84 84),Z1742,Z1742⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3390,(R (zp false [17,30,39] [] 0 0 (by decide)) u82 82),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 20 2 (by decide)),(zp false [18,20,30] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1065,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,17,20] [] 0 0 (by decide)) u82 82),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R Z244 u70 70),(zb 44 4 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),(R Z244 u70 70)⟩,⟨Z1173,(zp true [7,47,61] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z2029,(zp true [26,41,47] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2804,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),Z2804,Z2804⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [11,19] [16] 1 0 (by decide)) u84 84),(zp false [29,33,39] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨(R u92 Z1394 92),(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84) u87 87),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,23] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2999,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),Z2999,Z2999⟩⟩,⟨⟨Z724,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),Z724,Z724⟩,⟨Z1572,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Z1572,Z1572⟩,⟨bk45.2.1.2.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3235,(zp false [9,57,63] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 25 4 (by decide)),(zp false [18,24,30] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1101,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z1101,Z1101⟩,⟨Z1870,(zp true [21,26,61] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R (R Z2650 u56 56) u60 60),(zp false [3,18,54] [] 0 0 (by decide)),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z319,(zb 51 4 (by decide)),(zp false [23,24,39] [] 0 0 (by decide)),Z319⟩,⟨Z1275,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z1275,Z1275⟩,⟨Z2060,(zp true [37,47,61] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R u120 Z2874 120),(R (R (zp false [5,17,54] [] 0 0 (by decide)) u70 70) u82 82),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z500,(zp true [11,47] [32] 0 0 (by decide)),(zp false [30,39,63] [] 0 0 (by decide)),Z500⟩,⟨Z1489,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1489,Z1489⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [17,23] [46] 0 1 (by decide)) u82 82),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u124 (R u92 Z3087 92) 124),(zp false [6,20,29] [] 0 0 (by decide)),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u16 Z790 16),(zp true [28,37] [32] 0 1 (by decide)),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1590,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z1590,Z1590⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [29,63] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R u32 Z3280 32),(R (zp false [17,20,39] [] 0 0 (by decide)) u82 82),(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩⟩,⟨⟨⟨Z139,(zb 31 5 (by decide)),(zp false [18,30,57] [] 0 0 (by decide)),Z139⟩,⟨Z1121,(R (zp true [7,22,61] [] 0 0 (by decide)) u87 87),Z1121,Z1121⟩,⟨bk109.1.1.2.1.1,(zp true [21,61,62] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.1.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z355 16),(zb 61 1 (by decide)),(zp false [23,30,63] [] 0 0 (by decide)),(R u16 Z355 16)⟩,⟨Z1314,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),Z1314,Z1314⟩,⟨Z2088,(zp false [3,29] [40] 1 0 (by decide)),Z2088,Z2088⟩,⟨(R u120 Z2890 120),(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1514,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1514,Z1514⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp false [18,20] [40] 1 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [9,17,24] [] 0 0 (by decide)) u82 82),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨Z904,(zp true [38,62] [32] 0 1 (by decide)),Z904,Z904⟩,⟨(R u32 (R u16 Z1633 16) 32),(zp true [14,26,47] [] 0 0 (by decide)),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨bk49.1.1.2.2.2.2,(zp false [51,57] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3328,(R (zp false [17,24,33] [] 0 0 (by decide)) u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z185,(zb 38 3 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),Z185⟩,⟨Z1154,(zp true [7,35,37] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1975,(zp true [25,26,28] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨(R u120 Z2762 120),(zp false [3,39,51] [] 0 0 (by decide)),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z372,(zp true [7,14] [32] 0 1 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),Z372⟩,⟨(R u92 Z1345 92),(zp true [11,47,61] [] 0 0 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2171,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z2171,Z2171⟩,⟨Z2966,(R (zp false [5,24,54] [] 0 0 (by decide)) u70 70),Z2966,Z2966⟩⟩,⟨⟨Z618,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),Z618,Z618⟩,⟨(R u32 Z1532 32),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨bk109.1.2.2.1.2,(zp false [20,33] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3193,(zp false [9,23,57] [] 0 0 (by decide)),Z3193,Z3193⟩⟩,⟨⟨(R Z986 u84 84),(zp true [7,11,28] [] 0 0 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1768,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u87 87),Z1768,Z1768⟩,⟨Z2522,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),Z2522,Z2522⟩,⟨Z3433,(R (zp false [17,30,63] [] 0 0 (by decide)) u82 82),Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
