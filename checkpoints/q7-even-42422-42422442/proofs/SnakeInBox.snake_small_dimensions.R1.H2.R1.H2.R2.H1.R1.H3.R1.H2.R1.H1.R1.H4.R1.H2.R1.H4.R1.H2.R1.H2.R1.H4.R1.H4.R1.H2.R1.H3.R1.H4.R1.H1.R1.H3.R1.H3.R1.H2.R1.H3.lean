import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s35080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 8560118002699601379364) (lf 57349)) (node (lf 57728185999399) (lf 7822176171160722800656) (lf 57728185999399) (lf 57728185999399)) (node (lf 140200686117051) (lf 7084369473998944649260) (lf 140200686117051) (lf 140200686117051)) (node (lf 7449927719) (lf 765686706262343688) (lf 7449927719) (lf 7449927719))) (node (node (lf 92919001325703) (lf 3506557) (lf 1071971071664439334) (lf 92919001325703)) (node (lf 25841409253391) (lf 7822131139562495524888) (lf 25841409253391) (lf 25841409253391)) (node (lf 110514274869385) (lf 864791188308672564) (lf 110514274869385) (lf 110514274869385)) (node (lf 1067481769849749676) (lf 8707709954294892953608) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3422724115) (lf 92369915904040) (lf 9002866893062316474424) (lf 3422724115)) (node (lf 93089501971846011145191444) (lf 9372026936926361485336) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912858316945) (lf 7822338327135587500096) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577896681) (lf 1062950674377408524) (lf 16577896681) (lf 16577896681))) (node (node (lf 14832607381) (lf 102265521143866) (lf 14832607381) (lf 14832607381)) (node (lf 105016045559979) (lf 1144001175227432990) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810587) (lf 950360687451242532) (lf 1810587) (lf 1810587)) (node (lf 3293453) (lf 936838892378947604) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3440975) (lf 8707745998485074772004) (lf 1597579)) (node (lf 11342749833) (lf 79173159075856) (lf 11342749833) (lf 11342749833)) (node (lf 4362592317) (lf 8855301941074556616748) (lf 4362592317) (lf 4362592317)) (node (lf 13282160193960348811304) (lf 6936642379230459625480) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1006739467) (lf 927848735286345744) (lf 8781478934883053535274) (lf 1006739467)) (node (lf 12953428113) (lf 6715389545532692463640) (lf 12953428113) (lf 12953428113)) (node (lf 8560262138234951729288) (lf 1144024264971190324) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9372026984762366017742) (lf 846754799297871884) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268876933) (lf 918828892922937388) (lf 1044949475376562236) (lf 10268876933)) (node (lf 135802102669491) (lf 7084324430306089467934) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990867) (lf 8855392030659290234956) (lf 1990867) (lf 1990867)) (node (lf 8523833403) (lf 6789068429939049660430) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140077751713934) (lf 1144021520621748288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150619963546) (lf 1080956277062221864) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2089183) (lf 950352991003951142) (lf 2089183) (lf 2089183)) (node (lf 3309861) (lf 936846588960456724) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 6789203551122010554406) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 9371765723749927010320) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1663171) (lf 9372026947921477763116) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 9002749773083725561864) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797121270128132100) (lf 878304192119652376) (lf 936849889508655154) (lf 9887797121270128132100)) (node (lf 92484965266054652776169490) (lf 83571205636120) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1495254455082844172) (lf 9371783759039157452854) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16175194321) (lf 828752495148040204) (lf 16175194321) (lf 16175194321))) (node (node (lf 12282159239) (lf 131954482479150) (lf 1071986467645800556) (lf 12282159239)) (node (lf 1515577) (lf 864777994169122846) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 950362884595482632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204578824383) (lf 936839991487938574) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1351717) (lf 131954482577520) (lf 1351717) (lf 1351717)) (node (lf 11658900736126696767532) (lf 7379562412976084877352) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1990891) (lf 1062972119015325738) (lf 1990891) (lf 1990891)) (node (lf 3408175) (lf 6567788577942053109796) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3211631) (lf 7010609516003201613862) (lf 13355835527)) (node (lf 33538124849165) (lf 9371846788543219826704) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412670170696942895236) (lf 918839882200645678) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68727060930605) (lf 6789203534629336137736) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7600770206283894702214) (lf 107212987334686) (lf 9002893911361545863218) (lf 7600770206283894702214)) (node (lf 33538661834789) (lf 7822284261949826400280) (lf 33538661834789) (lf 33538661834789)) (node (lf 1504262753983479822) (lf 7600923351756606799930) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 13724936101522781798452) (lf 114360618139660) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 972861642219094152) (lf 139651063988276) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107875993) (lf 7600923336363444011038) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023623) (lf 14161674252) (lf 2023623) (lf 2023623)) (node (lf 3195139) (lf 936852086116024334) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120685952419553314) (lf 9371630615761105649680) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356146207) (lf 900814488306303020) (lf 35738356146207) (lf 35738356146207)) (node (lf 7852564517) (lf 1044951124644003900) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 8560054952304818077732) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 7010609514903689986084) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 6715389541134645952528) (lf 57727112224777) (lf 57727112224777)) (node (lf 105015911309471) (lf 7822239236948668891180) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638257831) (lf 1044909887320064008) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370117) (lf 3473791) (lf 9003074048749571244070) (lf 110511187370117)) (node (lf 61026049810447) (lf 6346436649659320827928) (lf 61026049810447) (lf 61026049810447)) (node (lf 119311039013061) (lf 864793387331960884) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826572574767) (lf 8560145008904202862600) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013723795) (lf 1080971124227833896) (lf 8707908139066776682552) (lf 12013723795)) (node (lf 34638441930803) (lf 756691602306826270) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178579145) (lf 927847084676726848) (lf 132505178579145) (lf 132505178579145)) (node (lf 16443580601) (lf 114361826246668) (lf 16443580601) (lf 16443580601))) (node (node (lf 14765490330) (lf 900827140743299136) (lf 14765490330) (lf 14765490330)) (node (lf 138001394393267) (lf 6862963506918730334248) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826971) (lf 950363985986175012) (lf 1826971) (lf 1826971)) (node (lf 3195157) (lf 6789149498030877360148) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3375445) (lf 1098992669294493732) (lf 1089541)) (node (lf 128104447385737) (lf 864770297587728400) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362575929) (lf 8855337969871575646252) (lf 4362575929) (lf 4362575929)) (node (lf 15638257865) (lf 9002677715489687502856) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476787339) (lf 89619862355984) (lf 936852087995072554) (lf 11476787339)) (node (lf 16174817449) (lf 774702707113295896) (lf 16174817449) (lf 16174817449)) (node (lf 5302231115) (lf 1144026463994478644) (lf 5302231115) (lf 5302231115)) (node (lf 1144046262788341966) (lf 747678904554258444) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 954846693886673028) (lf 1080971124496269356) (lf 8707908141265799938108) (lf 954846693886673028)) (node (lf 135802102669479) (lf 8855211861385427648542) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531287650685304900) (lf 9372026965513663807564) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16846315707) (lf 6567779558648170446862) (lf 16846315707) (lf 16846315707))) (node (node (lf 532511) (lf 954875284275494988) (lf 532511) (lf 532511)) (node (lf 35738222026805) (lf 864783491727261736) (lf 35738222026805) (lf 35738222026805)) (node (lf 876647) (lf 116012436733990) (lf 876647) (lf 876647)) (node (lf 3227943) (lf 7010591491709087449108) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 8560090982201348735014) (lf 13221798021)) (node (lf 837764100167843978) (lf 7822257235954015617040) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 97926681115941660810297348) (lf 112155286732846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846266603) (lf 6936723444023752441864) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789811215) (lf 927848735823216664) (lf 7010609522600271380530) (lf 43432789811215)) (node (lf 133603213631667) (lf 7527091320773662916632) (lf 133603213631667) (lf 133603213631667)) (node (lf 130306155323589) (lf 8855301946572114755638) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145169) (lf 114360215437324) (lf 16175145169) (lf 16175145169))) (node (node (lf 3825410069) (lf 100066497314868) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558569) (lf 1144001175226843166) (lf 35737953558569) (lf 35737953558569)) (node (lf 1540295949250248726) (lf 122609506254856) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 1148555359906676926) (lf 6936741461720796839950) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88255274378863047984037892) (lf 139651063988348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559227) (lf 864783495753891880) (lf 12953559227) (lf 12953559227)) (node (lf 1990819) (lf 1004403883919212594) (lf 1990819) (lf 1990819)) (node (lf 3522863) (lf 7231871364596804927524) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122313) (lf 3178869) (lf 8707709970787567370278) (lf 1122313)) (node (lf 11068532865973856059428) (lf 9371900831738748370960) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13893181639) (lf 1144019866924613678) (lf 13893181639) (lf 13893181639)) (node (lf 110016382146554406048989228) (lf 8560090965708674318344) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 927828394254614662) (lf 864780749256523806) (lf 9003056040948131495986) (lf 927828394254614662)) (node (lf 64324987412517) (lf 7527172385566955733016) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858267791) (lf 9371810782835944980538) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443547861) (lf 1098971775351734284) (lf 16443547861) (lf 16443547861))) (node (node (lf 972878684850651272) (lf 927848737836482614) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953526441) (lf 9371810767442782191646) (lf 12953526441) (lf 12953526441)) (node (lf 14564368585) (lf 122609506304014) (lf 14564368585) (lf 14564368585)) (node (lf 3293443) (lf 936856484162600974) (lf 3293443) (lf 3293443))) (node (node (lf 127005875314855) (lf 6862900443329807499280) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638576148511) (lf 94566321864748) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638241477) (lf 1071979319478042684) (lf 15638241477) (lf 15638241477)) (node (lf 3211577) (lf 6789203550022498926628) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 8707709969688055742500) (lf 1335429)) (node (lf 92919941079177) (lf 8855211853688846254096) (lf 92919941079177) (lf 92919941079177)) (node (lf 864796144299327646) (lf 7084387488397454164012) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16577781927) (lf 6936615357632695353352) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261243017) (lf 107212047761424) (lf 936846590436851754) (lf 110512261243017)) (node (lf 61027123585039) (lf 6862945483724127797272) (lf 61027123585039) (lf 61027123585039)) (node (lf 119310502109321) (lf 1144016568389681204) (lf 119310502109321) (lf 119310502109321)) (node (lf 110621361578709332567834670) (lf 1044949471886901256) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 46732801122323) (lf 94568939110444) (lf 8560145037491505184828) (lf 46732801122323)) (node (lf 65424633258023) (lf 7600815249972386922526) (lf 65424633258023) (lf 65424633258023)) (node (lf 1080978823360118984) (lf 9371900858127027437632) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 135256306679992) (lf 1098981670956531724) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 4228112399) (lf 927848738507571264) (lf 4228112399) (lf 4228112399)) (node (lf 105015911276699) (lf 8855211866882985787432) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056395) (lf 116012436717604) (lf 2056395) (lf 2056395)) (node (lf 3522841) (lf 8707610881700160389140) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3490133) (lf 9003074047650059616292) (lf 4630585349)) (node (lf 8560118005452542083208) (lf 79173159125008) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691421881) (lf 7822338316140471222316) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638241481) (lf 6789140484234552836104) (lf 15638241481) (lf 15638241481))) (node (node (lf 909820593553129611) (lf 878294296514854936) (lf 936853187506716714) (lf 909820593553129611)) (node (lf 131954281644200) (lf 900803493190025240) (lf 131954281644200) (lf 131954281644200)) (node (lf 15772278987) (lf 116556554731572) (lf 15772278987) (lf 15772278987)) (node (lf 7584211053) (lf 846758097832804364) (lf 7584211053) (lf 7584211053))) (node (node (lf 10268893331) (lf 1144021519279570988) (lf 9003074060844199149628) (lf 10268893331)) (node (lf 135801968418983) (lf 819741997224280094) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307415701) (lf 1080980467123880020) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566573) (lf 7231862345302922264590) (lf 8389566573) (lf 8389566573))) (node (node (lf 303139) (lf 1144026468625399884) (lf 303139) (lf 303139)) (node (lf 68723570860085) (lf 6863008542915004121128) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 950360687853895722) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 936852086518677524) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 6936804525309719674918) (lf 2617319431)) (node (lf 1053944578863022218) (lf 7379562399781945344016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 112713432342661) (lf 837769590141796398) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040943819) (lf 8560036922513145774088) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365067) (lf 107212585271320) (lf 9002857882564526833714) (lf 87420906365067)) (node (lf 1089973376620322978) (lf 7379535382582227583000) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 990906280989769924) (lf 7822338321638029361206) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16577896691) (lf 1098968476816801804) (lf 16577896691) (lf 16577896691))) (node (node (lf 84122774184073) (lf 112163272884276) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 819742001921966110) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023641) (lf 122606552645644) (lf 2023641) (lf 2023641)) (node (lf 1040509) (lf 936846588557803534) (lf 1040509) (lf 1040509))) (node (node (lf 774711505958748292) (lf 684626311284719632) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1564735) (lf 8855355982071061905448) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1098994319501459506) (lf 7315726437) (lf 7315726437)) (node (lf 3375413) (lf 8781397866791225835556) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 936853187238281254) (lf 40134926082057)) (node (lf 130303739125925) (lf 6198817661073102192664) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893165191) (lf 1080977167783411758) (lf 13893165191) (lf 13893165191)) (node (lf 132507057823949) (lf 7231952413996934955016) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140973577) (lf 1080971123556745246) (lf 936852088934596664) (lf 1140973577)) (node (lf 64325524332597) (lf 9371846792941266337816) (lf 64325524332597) (lf 64325524332597)) (node (lf 131405532684431) (lf 918836586887086138) (lf 131405532684431) (lf 131405532684431)) (node (lf 2089207) (lf 114361155076108) (lf 2089207) (lf 2089207))) (node (node (lf 1269899) (lf 107214598537270) (lf 1269899) (lf 1269899)) (node (lf 1531963) (lf 8855355976573503766558) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 950367283447365652) (lf 14564270233) (lf 14564270233)) (node (lf 3547567) (lf 1071971070053826574) (lf 3547567) (lf 3547567))) (node (node (lf 1035920284480454790) (lf 711647914283483152) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 69823216705567) (lf 864785690750517292) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906676901) (lf 1098994320709419076) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 936846590034198564) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 8560145024297365651492) (lf 1335431)) (node (lf 101716168335497) (lf 864770297587679248) (lf 101716168335497) (lf 101716168335497)) (node (lf 1144019871287656606) (lf 7379562415175108132908) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 13282160193960349040712) (lf 6124985639985762959368) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7379454317793297612932) (lf 878301992559493136) (lf 6936804527508742930474) (lf 7379454317793297612932)) (node (lf 91277957943849737030778894) (lf 756688308603781144) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 128107132035209) (lf 954868679756480564) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507192058063) (lf 8707908112678497615880) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10182981059645083369476) (lf 837764099630121004) (lf 8560172059089269456956) (lf 10182981059645083369476)) (node (lf 93696104730989123407757334) (lf 774706000413687838) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080978823225868432) (lf 8855355999663247949896) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 134155989614776) (lf 1062977062656868364) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 999886538786652302) (lf 1080971125838446656) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 138001260109995) (lf 819747494782418984) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832804045) (lf 1062972118612672548) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 9002776801278559600660) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 7010528451209908797478) (lf 2483200005)) (node (lf 58827026571307) (lf 7527091316375616405520) (lf 58827026571307) (lf 58827026571307)) (node (lf 106115624304824) (lf 927836089560449068) (lf 106115624304824) (lf 106115624304824)) (node (lf 132506789159081) (lf 936838891573641224) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9887652990688889487364) (lf 89620398637080) (lf 8781713122063677227050) (lf 9887652990688889487364)) (node (lf 1080969475229286544) (lf 819738698689445912) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 59928551710789) (lf 139646433460276) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192107217) (lf 1098959680723648524) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546515) (lf 107214866432046) (lf 9003056047545201262654) (lf 10671546515)) (node (lf 9076653869361651925142) (lf 86869740470302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 950349690455752712) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088513050675347516) (lf 6272640660667535507470) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351843) (lf 1080980469741125716) (lf 1351843) (lf 1351843)) (node (lf 68723839311917) (lf 7084387486198430908456) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925351) (lf 116012436766762) (lf 1925351) (lf 1925351)) (node (lf 3326251) (lf 1062963871201722388) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 8560118003799113007142) (lf 11208302727)) (node (lf 59926403964965) (lf 864770301614358544) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111747289221) (lf 864793387331960878) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224444023324234301610) (lf 6936741458422261956616) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113810124972175) (lf 774708756708950046) (lf 8707718984583891894322) (lf 113810124972175)) (node (lf 33538930286643) (lf 9371783742546483036184) (lf 33538930286643) (lf 33538930286643)) (node (lf 1062970472298815684) (lf 9372026953419035902006) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16846315699) (lf 801734195516096524) (lf 16846315699) (lf 16846315699))) (node (node (lf 119307280490633) (lf 131954482479156) (lf 119307280490633) (lf 119307280490633)) (node (lf 11511025036863824265240) (lf 837756400431480862) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1728663) (lf 116011093688332) (lf 1728663) (lf 1728663)) (node (lf 1024113) (lf 7010591488410552565774) (lf 1024113) (lf 1024113))) (node (node (lf 1026915284114751620) (lf 7084234350616960499728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 69823350956091) (lf 94561490026540) (lf 69823350956091) (lf 69823350956091)) (node (lf 7852630117) (lf 114361557999672) (lf 7852630117) (lf 7852630117)) (node (lf 3506485) (lf 6936741473815424745508) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79791760605869319544422404) (lf 3375485) (lf 8560172046994641551398) (lf 79791760605869319544422404)) (node (lf 15906349229) (lf 6715326495137909162008) (lf 15906349229) (lf 15906349229)) (node (lf 1477237857281687620) (lf 1144030862041055278) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1080994218402152652) (lf 7010609499510527197192) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14026940559) (lf 774711505823563816) (lf 9002857885863061717048) (lf 14026940559)) (node (lf 33538661720085) (lf 8855364980474223640600) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125265038) (lf 7527172407557188288576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880247) (lf 855785088431357964) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550660251) (lf 878307492936286266) (lf 12550660251) (lf 12550660251)) (node (lf 34638576115755) (lf 8855392005370522796062) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827037) (lf 950352990869733412) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 6567779561946705330196) (lf 3326217) (lf 3326217))) (node (node (lf 31338833174565) (lf 756683905725431824) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823216607263) (lf 954857684640104492) (lf 69823216607263) (lf 69823216607263)) (node (lf 9003074085041038983332) (lf 130856850686062) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244349) (lf 9002812838871671652388) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 8707691955289546227748) (lf 90117)) (node (lf 57727112241161) (lf 8855193839290336739344) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691372703) (lf 7379517379178834346028) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040927463) (lf 828737101985054728) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187370119) (lf 3539325) (lf 8707908129171172032550) (lf 110511187370119)) (node (lf 61026049810471) (lf 8855148807692109463576) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035271) (lf 918834384642424884) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080994217999302828) (lf 8781496930589865377800) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10134659219) (lf 864783498371137576) (lf 8560172056890246201400) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 1143997876692549656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178595529) (lf 8855355995265201438784) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577896633) (lf 1098979471933243404) (lf 16577896633) (lf 16577896633))) (node (node (lf 12617728148) (lf 1144016570873266234) (lf 12617728148) (lf 12617728148)) (node (lf 138001528627387) (lf 774711497971826728) (lf 138001528627387) (lf 138001528627387)) (node (lf 1827027) (lf 1004403882979688484) (lf 1827027) (lf 1827027)) (node (lf 3326221) (lf 8707601874500905631764) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3457359) (lf 9002893903664964468772) (lf 1335443)) (node (lf 15637749925) (lf 1143993478645399568) (lf 15637749925) (lf 15637749925)) (node (lf 4362592313) (lf 864785694777147436) (lf 4362592313) (lf 4362592313)) (node (lf 13282160193960214593576) (lf 936830095480487944) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 2885787659) (lf 954852740864573456) (lf 9002839863767970807850) (lf 2885787659)) (node (lf 16174817453) (lf 6862963498122637312024) (lf 16174817453) (lf 16174817453)) (node (lf 8560262142083443769480) (lf 954875276826345524) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1144046262788374758) (lf 114358738862092) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14295441557) (lf 918841537910636588) (lf 1062963873886076988) (lf 14295441557)) (node (lf 105015777091751) (lf 7379472335485979164702) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 954875279510765644) (lf 1728659) (lf 1728659)) (node (lf 17114816755) (lf 8707529813608332689422) (lf 17114816755) (lf 17114816755))) (node (node (lf 2080579601) (lf 918844286085726280) (lf 2080579601) (lf 2080579601)) (node (lf 9224218816401005428890) (lf 92367298609192) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826975) (lf 950357389050527782) (lf 1826975) (lf 1826975)) (node (lf 3326245) (lf 8707664924895688933396) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 6936777503711955402790) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 7084387473004291375120) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1613893) (lf 1144008871808827436) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 6272640657369000624136) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797121270329483268) (lf 864780748853870616) (lf 8707691962986127622194) (lf 9887797121270329483268)) (node (lf 92487031319406406334308386) (lf 1143997876691959832) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912724082885) (lf 7527136373262611120182) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057856721) (lf 846766893925957644) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6715326495144419672198) (lf 10939760686) (lf 1099008065410072684) (lf 6715326495144419672198)) (node (lf 35737953558581) (lf 927828389891833886) (lf 35737953558581) (lf 35737953558581)) (node (lf 974919) (lf 1004406080123928584) (lf 974919) (lf 974919)) (node (lf 140204310388927) (lf 8707610878401625505806) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 29140078370853) (lf 1144046257687216240) (lf 29140078370853) (lf 29140078370853)) (node (lf 11658900734477227950124) (lf 7527136365566029725736) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1925315) (lf 1071972721200316458) (lf 1925315) (lf 1925315)) (node (lf 3440943) (lf 6789149506826970382372) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208417415) (lf 3244399) (lf 7231970444888118886438) (lf 11208417415)) (node (lf 59927477723173) (lf 927820696397660176) (lf 59927477723173) (lf 59927477723173)) (node (lf 8412670172895966150788) (lf 927847081589604398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129722466349) (lf 6936777487219280986120) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927820697673220230) (lf 819744752982736926) (lf 1062963873214988338) (lf 927820697673220230)) (node (lf 33538661834773) (lf 8855301930079440338968) (lf 33538661834773) (lf 33538661834773)) (node (lf 1504262753983447054) (lf 7822284280641524072506) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 13724904574675183108148) (lf 1044928579017981964) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 972878684850667668) (lf 837769597188259894) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416639145) (lf 7822284265248361283614) (lf 12416639145) (lf 12416639145)) (node (lf 1630359) (lf 129756532932620) (lf 1630359) (lf 1630359)) (node (lf 3219847) (lf 8560136005003482988558) (lf 3219847) (lf 3219847))) (node (node (lf 88859811084653856798556166) (lf 6198817656675055681552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956079) (lf 918828887084220460) (lf 69823350956079) (lf 69823350956079)) (node (lf 6778560549) (lf 1044957721713770556) (lf 6778560549) (lf 6778560549)) (node (lf 3473719) (lf 8707628904894762926116) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 7231970443788607258660) (lf 1106053)) (node (lf 57728185999369) (lf 6862963493724590800912) (lf 57728185999369) (lf 57728185999369)) (node (lf 140200551866551) (lf 8855256905078282829868) (lf 140200551866551) (lf 140200551866551)) (node (lf 16577847527) (lf 1062924286097981448) (lf 16577847527) (lf 16577847527))) (node (node (lf 92919001391241) (lf 878285499884830736) (lf 6789203553321033809962) (lf 92919001391241)) (node (lf 34637770711055) (lf 756688303369289752) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035269) (lf 918836583665713204) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129856700463) (lf 9002866866674037407752) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12013756563) (lf 92369916493864) (lf 8781695115361749106744) (lf 12013756563)) (node (lf 31339772796967) (lf 6862945487022662680606) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912724066449) (lf 9371873836529263165504) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443449529) (lf 1044938474622779404) (lf 16443449529) (lf 16443449529))) (node (node (lf 120958896783508) (lf 918839888039215168) (lf 120958896783508) (lf 120958896783508)) (node (lf 103916399583387) (lf 7084324435803647606824) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728715) (lf 1004407181514620964) (lf 1728715) (lf 1728715)) (node (lf 3277077) (lf 6936723450620822208532) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3391829) (lf 8707908128071660404772) (lf 872488965)) (node (lf 12416524425) (lf 927820693310439440) (lf 12416524425) (lf 12416524425)) (node (lf 4362575929) (lf 900814491796176940) (lf 4362575929) (lf 4362575929)) (node (lf 15638257833) (lf 6125057697579801018376) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624270987) (lf 107212048400400) (lf 8560136020396645777450) (lf 13624270987)) (node (lf 16174620817) (lf 9371720692151699734552) (lf 16174620817) (lf 16174620817)) (node (lf 13893214411) (lf 1080977167783411764) (lf 13893214411) (lf 13893214411)) (node (lf 1144045712696983758) (lf 765693303332175884) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237015) (lf 94568939749420) (lf 8781695117560772362300) (lf 1237015)) (node (lf 105015642841255) (lf 774706005648179230) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531270608053633044) (lf 1144026463994871884) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16846250171) (lf 6789140487533087719438) (lf 16846250171) (lf 16846250171))) (node (node (lf 204817) (lf 1080976071694614604) (lf 204817) (lf 204817)) (node (lf 35738222026797) (lf 1080956277062271016) (lf 35738222026797) (lf 35738222026797)) (node (lf 942183) (lf 122609506500646) (lf 942183) (lf 942183)) (node (lf 3309863) (lf 936849887495389204) (lf 3309863) (lf 3309863)))) (node (node (node (lf 882795696851320965) (lf 3211625) (lf 8707664934791293583398) (lf 882795696851320965)) (node (lf 1053944578930204834) (lf 8855274904083629555728) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 97926681115943859833552900) (lf 131948911951918) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726091) (lf 7010510420318724866056) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863553039) (lf 1080953530968047640) (lf 936852088531943474) (lf 43433863553039)) (node (lf 133602945163411) (lf 8855256894083166552088) (lf 133602945163411) (lf 133602945163411)) (node (lf 130306960662733) (lf 864791192335286326) (lf 130306960662733) (lf 130306960662733)) (node (lf 1085498367919587536) (lf 1044925280483049484) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31337759285257) (lf 102265520603188) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 6863008537417445982238) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777875) (lf 1044957718224109576) (lf 1777875) (lf 1777875)) (node (lf 1148553160883421374) (lf 936842190511226894) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88255274414891845003001860) (lf 5829855753602429288464) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685107373) (lf 9371810772940340330536) (lf 12685107373) (lf 12685107373)) (node (lf 1597603) (lf 950363986925699122) (lf 1597603) (lf 1597603)) (node (lf 3162419) (lf 936839992964333604) (lf 3162419) (lf 3162419)))) (node (node (node (lf 22541666230281) (lf 3195253) (lf 8781496947082539794470) (lf 22541666230281)) (node (lf 11611234469) (lf 1080943083728535568) (lf 11611234469) (lf 11611234469)) (node (lf 15503794375) (lf 954875276826345518) (lf 15503794375) (lf 15503794375)) (node (lf 110016824868412175078228012) (lf 8707664918298619166728) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1187857) (lf 878307491057238046) (lf 9003074055346641010738) (lf 1187857)) (node (lf 64324987412501) (lf 7822320290746845429784) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405666967695) (lf 900822188377571386) (lf 131405666967695) (lf 131405666967695)) (node (lf 134706416615636) (lf 828760191729549324) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3959676955) (lf 1080963977066709046) (lf 3959676955) (lf 3959676955)) (node (lf 12953526425) (lf 7527172388865490616350) (lf 12953526425) (lf 12953526425)) (node (lf 1777877) (lf 950349691261059092) (lf 1777877) (lf 1777877)) (node (lf 3318163) (lf 8781532962685419290638) (lf 3318163) (lf 3318163))) (node (node (lf 127005875298439) (lf 7084261372214724771856) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823216705591) (lf 1144008871808188460) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638241445) (lf 1044957721847988286) (lf 15638241445) (lf 15638241445)) (node (lf 3277113) (lf 6936777502612443775012) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 8781496945983028166692) (lf 1597573)) (node (lf 12416524455) (lf 774698309066784784) (lf 12416524455) (lf 12416524455)) (node (lf 1144019871287689398) (lf 8855274919476792344620) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15503777959) (lf 936826796945555464) (lf 15503777959) (lf 15503777959))) (node (node (lf 6198790635083801870468) (lf 89619861766160) (lf 8707664936990316838954) (lf 6198790635083801870468)) (node (lf 11142112669538808283150) (lf 7084306412609045069848) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595131529) (lf 900825483422728244) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203907735787) (lf 1062963870396416008) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801155093) (lf 107213926809644) (lf 8707718990081450033212) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 8855193846986918133790) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 941365585509941392) (lf 1080969472007602240) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 135256306548920) (lf 1062953972912341004) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 10551816850382935736334) (lf 954868685058244672) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105015911211163) (lf 774711503206318120) (lf 105015911211163) (lf 105015911211163)) (node (lf 1663131) (lf 122609506484260) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 9002758786880050085908) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3539285) (lf 6567806593440074252326) (lf 1409392645)) (node (lf 1400875) (lf 1143993478645448720) (lf 1400875) (lf 1400875)) (node (lf 12953575613) (lf 8855355984270085161004) (lf 12953575613) (lf 12953575613)) (node (lf 15638241449) (lf 6936714436824497684488) (lf 15638241449) (lf 15638241449))) (node (node (lf 42332338626571) (lf 774708756306296856) (lf 8707718980185845383210) (lf 42332338626571)) (node (lf 131952939434128) (lf 1080947480969199640) (lf 131952939434128) (lf 131952939434128)) (node (lf 13893197963) (lf 1144030862041055284) (lf 13893197963) (lf 13893197963)) (node (lf 7584211049) (lf 855765297221763084) (lf 7584211049) (lf 7584211049))) (node (node (lf 10671562903) (lf 10939170862) (lf 936856487383826494) (lf 10671562903)) (node (lf 105015642742935) (lf 837756396002197534) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771093) (lf 1144030862041382996) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566525) (lf 936838891976294414) (lf 8389566525) (lf 8389566525))) (node (node (lf 319523) (lf 954876383787122766) (lf 319523) (lf 319523)) (node (lf 68723570860077) (lf 7084369471799921393704) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990885) (lf 950362886877184042) (lf 1990885) (lf 1990885)) (node (lf 3195179) (lf 9002857866071852417044) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 7010591501604692099110) (lf 2617368583)) (node (lf 1417261) (lf 7600923328666862616592) (lf 1417261) (lf 1417261)) (node (lf 125908377215173) (lf 864791188308672558) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943787) (lf 8707610875103090622472) (lf 16040943787) (lf 16040943787))) (node (node (lf 113809185431691) (lf 1144003925751349272) (lf 7231979458684443410482) (lf 113809185431691)) (node (lf 1089971177395601554) (lf 7527109335172172431384) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1062963875027697860) (lf 8855355989767643299894) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846332147) (lf 828753594659684364) (lf 16846332147) (lf 16846332147))) (node (node (lf 101715094462613) (lf 113260637044788) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638497305) (lf 9371765731446508404766) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777815) (lf 116009617113100) (lf 1777815) (lf 1777815)) (node (lf 8523849793) (lf 8781451897892126474254) (lf 8523849793) (lf 8523849793))) (node (node (lf 1026915284316102818) (lf 684626311687372816) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356244535) (lf 1080956277868068904) (lf 35738356244535) (lf 35738356244535)) (node (lf 7852597349) (lf 1099000916571226162) (lf 7852597349) (lf 7852597349)) (node (lf 3391797) (lf 9002758795676143108132) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 8560145025396877279270) (lf 79790579942186610048679940)) (node (lf 130304812884139) (lf 6346391613663047041048) (lf 130304812884139) (lf 130304812884139)) (node (lf 8486430125394151096454) (lf 113258019799086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507057823917) (lf 936849886690082824) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140957193) (lf 89620801880094) (lf 8560136028093227171896) (lf 1140957193)) (node (lf 31339638464533) (lf 7822338305145354944536) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125297862) (lf 1080966173472718906) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023655) (lf 1062947375842476044) (lf 2023655) (lf 2023655))) (node (node (lf 1532059) (lf 1144014371850010678) (lf 1532059) (lf 1532059)) (node (lf 34638710399027) (lf 918821193724297246) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777817) (lf 1062972117538930708) (lf 1777817) (lf 1777817)) (node (lf 3178761) (lf 8781695092272004923406) (lf 3178761) (lf 3178761))) (node (node (lf 8486322021408760414342) (lf 9371657637358869921808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638307647519) (lf 900814488306352172) (lf 34638307647519) (lf 34638307647519)) (node (lf 16443547845) (lf 127557510496360) (lf 16443547845) (lf 16443547845)) (node (lf 3440955) (lf 8560090981101837107236) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 8707718976887310499876) (lf 1597575)) (node (lf 128105521160359) (lf 900799095143514128) (lf 128105521160359) (lf 128105521160359)) (node (lf 1144019321196298398) (lf 7527136367765052981292) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 13282160193960349040680) (lf 6272559592575707807752) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7379454317793767399558) (lf 878304191582781456) (lf 7231952432688632627242) (lf 7379454317793767399558)) (node (lf 12953428137) (lf 9371702677753190219800) (lf 12953428137) (lf 12953428137)) (node (lf 8560262142083443769540) (lf 1080969471201902644) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140203907735759) (lf 8781695088973470040072) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268876947) (lf 864785697394393132) (lf 8707746011679214305340) (lf 10268876947)) (node (lf 105015777091763) (lf 774706000816341022) (lf 105015777091763) (lf 105015777091763)) (node (lf 696403) (lf 918844283468480584) (lf 696403) (lf 696403)) (node (lf 2056315) (lf 1071986461069115404) (lf 2056315) (lf 2056315))) (node (node (lf 999903581552459926) (lf 105564056027200) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7010609527555859234970) (lf 837761893560336424) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810645) (lf 1071979317867429924) (lf 1810645) (lf 1810645)) (node (lf 3195173) (lf 6789203541226405904404) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 7231889380094826070054) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 7822239221555506102288) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 565315) (lf 8855392013067104190508) (lf 565315) (lf 565315)) (node (lf 15638012073) (lf 8560027915313891016712) (lf 15638012073) (lf 15638012073))) (node (node (lf 9887797105876965343236) (lf 107212584681496) (lf 9003074050948594499626) (lf 9887797105876965343236)) (node (lf 32439284441139) (lf 837753097467363352) (lf 32439284441139) (lf 32439284441139)) (node (lf 59928551661581) (lf 7084387493895012302902) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194349) (lf 747687700647411724) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282159251) (lf 105564055535662) (lf 1062963874422947908) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 1144001175226794014) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406084) (lf 1004392885984198664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089087) (lf 6567788565847425204238) (lf 2089087) (lf 2089087))) (node (node (lf 1368227) (lf 1080980471888609364) (lf 1368227) (lf 1368227)) (node (lf 68723570810925) (lf 7379535391378320605224) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990887) (lf 122609506533418) (lf 1990887) (lf 1990887)) (node (lf 3440941) (lf 1098992668220751892) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13355786375) (lf 3309933) (lf 8707691956389057855526) (lf 13355786375)) (node (lf 33538124898317) (lf 9371810759746200797200) (lf 33538124898317) (lf 33538124898317)) (node (lf 8412670172896167502018) (lf 1080966172666970158) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1941613) (lf 936842190108573704) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955787) (lf 878296495940796446) (lf 9002866889763781591090) (lf 113810124955787)) (node (lf 31339638579237) (lf 7379562404179991855128) (lf 31339638579237) (lf 31339638579237)) (node (lf 1695823) (lf 1144014369366966326) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 828755793682972684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119309428007061) (lf 10939760692) (lf 119309428007061) (lf 119309428007061)) (node (lf 11511056563710483300376) (lf 9371783745845017919518) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1827015) (lf 122608163454988) (lf 1827015) (lf 1827015)) (node (lf 1024065) (lf 936849887092736014) (lf 1024065) (lf 1024065))) (node (node (lf 1368103) (lf 7822104113566684741648) (lf 1368103) (lf 1368103)) (node (lf 35738356211759) (lf 819749693805674540) (lf 35738356211759) (lf 35738356211759)) (node (lf 7315693637) (lf 116012436881464) (lf 7315693637) (lf 7315693637)) (node (lf 3522869) (lf 7010528450110397169700) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79791760605869320014209030) (lf 3391869) (lf 9002893904764476096550) (lf 79791760605869320014209030)) (node (lf 130304812884133) (lf 6862900447727854010392) (lf 130304812884133) (lf 130304812884133)) (node (lf 1477220814650114056) (lf 131949717749806) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1080994218402152620) (lf 7231970428395444469768) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14026940553) (lf 878296496611885096) (lf 936853188446240824) (lf 14026940553)) (node (lf 64325524299813) (lf 8855392002071987912728) (lf 64325524299813) (lf 64325524299813)) (node (lf 8781650092016033906830) (lf 8855337980866691924032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114783975) (lf 882806686598234124) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627475) (lf 927848738104918074) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 954849990743326750) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810643) (lf 1004396186398179364) (lf 1810643) (lf 1810643)) (node (lf 3178765) (lf 6789140490831622602772) (lf 3178765) (lf 3178765))) (node (node (lf 22542605918217) (lf 6862945479326081286160) (lf 22542605918217) (lf 22542605918217)) (node (lf 96111964126363120197550110) (lf 1080958476085526572) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 666607512983797768) (lf 1892455) (lf 1892455)) (node (lf 3277117) (lf 6936804524210208047140) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 8781478931584518651940) (lf 90119)) (node (lf 31338833158153) (lf 756683910557270032) (lf 31338833158153) (lf 31338833158153)) (node (lf 140200686117047) (lf 7527091331768779194412) (lf 140200686117047) (lf 140200686117047)) (node (lf 16577798375) (lf 846751500762972168) (lf 16577798375) (lf 16577798375))) (node (node (lf 84122371432581) (lf 3383707) (lf 8781695105466144456742) (lf 84122371432581)) (node (lf 34637770743823) (lf 711652312329994264) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912455614601) (lf 1080963973643681844) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 9002857859474782650376) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 927848736896958504) (lf 8707746009480191049784) (lf 10403094675)) (node (lf 93091568025198314593222676) (lf 6346436652957855711262) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912858284177) (lf 918839885421969472) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577798329) (lf 855787287454646284) (lf 16577798329) (lf 16577798329))) (node (node (lf 14765211796) (lf 1144021520219095098) (lf 14765211796) (lf 14765211796)) (node (lf 103916399648939) (lf 774711498374479912) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827019) (lf 950362886474530852) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 9002749779680795328532) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3490127) (lf 1044949473765949476) (lf 1597587)) (node (lf 101716168319113) (lf 819734300642934800) (lf 101716168319113) (lf 101716168319113)) (node (lf 4362592313) (lf 9371810775139363586092) (lf 4362592313) (lf 4362592313)) (node (lf 16175145191) (lf 8559955857719852957704) (lf 16175145191) (lf 16175145191))) (node (node (lf 2885804043) (lf 954870333050617872) (lf 7010609518202224869418) (lf 2885804043)) (node (lf 16174653585) (lf 7084324427007554584600) (lf 16174653585) (lf 16174653585)) (node (lf 8560262142083443753096) (lf 1080976068271767604) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080995317913796814) (lf 1062927584632881164) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 117108257235077) (lf 927848737165393964) (lf 1071971073140834364) (lf 117108257235077)) (node (lf 105015777091735) (lf 7527046288075924013086) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 9371900864724097204300) (lf 1744981) (lf 1744981)) (node (lf 17114816747) (lf 6125057700878335901710) (lf 17114816747) (lf 17114816747))) (node (node (lf 253977) (lf 1080973872671359048) (lf 253977) (lf 253977)) (node (lf 9224227823600260169882) (lf 1144006672784932904) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 950362886608748582) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 9002812830075578630164) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3195235) (lf 7010564480006927826982) (lf 11074183301)) (node (lf 102815948431499) (lf 7379535378184181071888) (lf 102815948431499) (lf 102815948431499)) (node (lf 46734412161093) (lf 100059182432302) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960491) (lf 6567788562548890320904) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 878307490654584856) (lf 8781478939281100046386) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 6863008534118911098904) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306155323595) (lf 7600923349557583544374) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177961) (lf 855774093314916364) (lf 16175177961) (lf 16175177961))) (node (node (lf 1253401) (lf 13087244334) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 1080950779504132126) (lf 31339772813353) (lf 31339772813353)) (node (lf 581655) (lf 1004407179635572744) (lf 581655) (lf 581655)) (node (lf 1148555360443678942) (lf 8781397854696597929998) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88253503491431971867082756) (lf 1144046259834699888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11658900736126696718380) (lf 7822284270745919422504) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1925283) (lf 1098994318964588586) (lf 1925283) (lf 1925283)) (node (lf 3457327) (lf 6936723459416915230756) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 936852087726637094) (lf 13356032135)) (node (lf 59926403915789) (lf 8855391997673941401616) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 1080969471201902638) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 7010564463514253410312) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927828394321764490) (lf 878301993499017246) (lf 1071971072469745714) (lf 927828394321764490)) (node (lf 64325524299827) (lf 864774699660869656) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405666967755) (lf 8855301948771138011194) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724936101521842143284) (lf 1062942977795899404) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 7969822186296669536392) (lf 864791194952532022) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416639129) (lf 8855301933377975222302) (lf 12416639129) (lf 12416639129)) (node (lf 2023575) (lf 129757338238988) (lf 2023575) (lf 2023575)) (node (lf 3252619) (lf 8707709957593427836942) (lf 3252619) (lf 3252619))) (node (node (lf 88859811120682653817520134) (lf 6346391609265000529936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956063) (lf 954857684640055340) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906709733) (lf 1062965523153518652) (lf 15906709733) (lf 15906709733)) (node (lf 3506487) (lf 8781415881189735350308) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 936852087592419364) (lf 1138821)) (node (lf 10920724715757726105608) (lf 7084324422609508073488) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 140200551866527) (lf 819749698503360556) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040911047) (lf 6124958618387998687240) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187435657) (lf 878288798419763216) (lf 6936777505910978658346) (lf 110511187435657)) (node (lf 61027123585063) (lf 756688303771942936) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912455598217) (lf 1080966172666970164) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438094895) (lf 936856483759947784) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7748434236364146507923) (lf 1144006675268616232) (lf 9003074058645175894072) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 7084306415907579953182) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178579089) (lf 8855392024062220468288) (lf 132505178579089) (lf 132505178579089)) (node (lf 15638143161) (lf 1062952873400696844) (lf 15638143161) (lf 15638143161))) (node (node (lf 14765490324) (lf 918841539252813888) (lf 14765490324) (lf 14765490324)) (node (lf 138001394393259) (lf 7527046293573482151976) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056403) (lf 950367284521107492) (lf 2056403) (lf 2056403)) (node (lf 3293461) (lf 936839991890591764) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 8781695104366632828964) (lf 1409359877)) (node (lf 15637881001) (lf 954842291477315600) (lf 15637881001) (lf 15637881001)) (node (lf 532541) (lf 9371846803936382615596) (lf 532541) (lf 532541)) (node (lf 16175145189) (lf 6272631650169745866760) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476885643) (lf 1144021517400522768) (lf 8707709972986590625834) (lf 11476885643)) (node (lf 16174817425) (lf 83566373748760) (lf 16174817425) (lf 16174817425)) (node (lf 15772262603) (lf 113258019799092) (lf 15772262603) (lf 15772262603)) (node (lf 1974385) (lf 801722100888010764) (lf 1974385) (lf 1974385))) (node (node (lf 3691192343) (lf 107213927448620) (lf 9003056046445689634876) (lf 3691192343)) (node (lf 105015642841239) (lf 9371720695450234617886) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531287650685304852) (lf 1080977168588996686) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1144052310303654074) (lf 6936714440123032567822) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 532505) (lf 1080976073842098252) (lf 532505) (lf 532505)) (node (lf 68723839311931) (lf 92367298658344) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 1044957720237375526) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 8707691946493453205524) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3228009) (lf 8781451911086266007590) (lf 1105927)) (node (lf 1053936882281627786) (lf 837748703850086416) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 117111747322053) (lf 8321925166) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906726059) (lf 7231871349203642138632) (lf 15906726059) (lf 15906726059))) (node (node (lf 43433863667727) (lf 1080971123154092056) (lf 8560136024794692288562) (lf 43433863667727)) (node (lf 133603213598867) (lf 819738703387082776) (lf 133603213598867) (lf 133603213598867)) (node (lf 130306960629957) (lf 9371810780636921724982) (lf 130306960629957) (lf 130306960629957)) (node (lf 1990771) (lf 1062939679260966924) (lf 1990771) (lf 1990771))) (node (node (lf 3825410057) (lf 105564055535668) (lf 3825410057) (lf 3825410057)) (node (lf 31339772715033) (lf 7084369466302363254814) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827033) (lf 122605478772748) (lf 1827033) (lf 1827033)) (node (lf 9408965512754617893054) (lf 8781415869095107444750) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414894044026257412) (lf 6198790635077291409424) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 7822320299542938452008) (lf 12953559213) (lf 12953559213)) (node (lf 8929278100447367282850) (lf 1004407182454145074) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195187) (lf 8560036937906308562980) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40133852274697) (lf 3228021) (lf 9002857875967457067046) (lf 40133852274697)) (node (lf 12684992683) (lf 9372026932528314974224) (lf 12684992683) (lf 12684992683)) (node (lf 13490512007) (lf 1080976068271767598) (lf 13490512007) (lf 13490512007)) (node (lf 132507057873101) (lf 9002812823478508863496) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9346855575561) (lf 918841536971112478) (lf 9003083062545895768114) (lf 9346855575561)) (node (lf 33538930286629) (lf 8855337958876459368472) (lf 33538930286629) (lf 33538930286629)) (node (lf 113813078204559) (lf 7822338323837052616762) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523800631) (lf 846774590507466764) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302683) (lf 1080971125167358006) (lf 1302683) (lf 1302683)) (node (lf 12416524441) (lf 8855337962174994251806) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 1004392886789505044) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 1044949472289554446) (lf 3350935) (lf 3350935))) (node (node (lf 819747502366670982) (lf 7822131135164449013776) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 34638576082975) (lf 819749693805723692) (lf 34638576082975) (lf 34638576082975)) (node (lf 16443613413) (lf 1062972120357503038) (lf 16443613413) (lf 16443613413)) (node (lf 3309881) (lf 7010564478907416199204) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 9002857874867945439268) (lf 1138823)) (node (lf 11342766217) (lf 9371720687753653223440) (lf 11342766217) (lf 11342766217)) (node (lf 9371810785588751548574) (lf 837764097012875308) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 9076870068535266164902) (lf 8781289765007005958152) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379382255801213173892) (lf 107212047810576) (lf 8781451913285289263146) (lf 7379382255801213173892)) (node (lf 11142328850567594852390) (lf 7822176175558769311768) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668971721) (lf 918839882200645684) (lf 128107668971721) (lf 128107668971721)) (node (lf 132507192090831) (lf 1071971069651173384) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10182836929063844724740) (lf 94568939159596) (lf 8781505966376422457404) (lf 10182836929063844724740)) (node (lf 93696104730989123407855654) (lf 756691607138664478) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080978823360118928) (lf 9372026958916594040896) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1108019664322756792) (lf 129756331606028) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 105014032031887) (lf 954870336271843392) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001528610987) (lf 9371720700947792756776) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056347) (lf 1044957720103157796) (lf 2056347) (lf 2056347)) (node (lf 3473695) (lf 6789167512429386874900) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3473751) (lf 6789167522324991524902) (lf 2483134469)) (node (lf 32438747504683) (lf 6863008529720864587792) (lf 32438747504683) (lf 32438747504683)) (node (lf 12953575609) (lf 9371864818334892130348) (lf 12953575609) (lf 12953575609)) (node (lf 16175145161) (lf 7010501413119470108680) (lf 16175145161) (lf 16175145161))) (node (node (lf 42334217707533) (lf 878296495538143256) (lf 936856486041649194) (lf 42334217707533)) (node (lf 131954281644176) (lf 83571205586968) (lf 131954281644176) (lf 131954281644176)) (node (lf 8634004080183119200394) (lf 131949717749812) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194665) (lf 114359141564428) (lf 7584194665) (lf 7584194665))) (node (node (lf 10268893319) (lf 13086654510) (lf 1044949475510779966) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 864777994169073694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206597) (lf 1144046255204171888) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389500989) (lf 8707601871202370748430) (lf 8389500989) (lf 8389500989))) (node (node (lf 352291) (lf 113262784905294) (lf 352291) (lf 352291)) (node (lf 35738221977645) (lf 819747499480105000) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876163) (lf 950363986388828202) (lf 1876163) (lf 1876163)) (node (lf 3244331) (lf 8707718968091217477652) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9597689991) (lf 3178861) (lf 7231952430489609371686) (lf 9597689991)) (node (lf 33538124898341) (lf 7822284257551779889168) (lf 33538124898341) (lf 33538124898341)) (node (lf 117111478853765) (lf 100063880069166) (lf 117111478853765) (lf 117111478853765)) (node (lf 16846250155) (lf 8781397851398063046664) (lf 16846250155) (lf 16846250155))) (node (node (lf 87420906365063) (lf 1144021517937393688) (lf 936853188043587634) (lf 87420906365063)) (node (lf 1089973376418857106) (lf 8855274908481676066840) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1062970472298815690) (lf 8855392018564662329398) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16443662515) (lf 846767993437601804) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462601) (lf 113262784528436) (lf 101715094462601) (lf 101715094462601)) (node (lf 94298575369917379513745432) (lf 7084387480700872769566) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728711) (lf 116009885581324) (lf 1728711) (lf 1728711)) (node (lf 1040497) (lf 9002812826777043746830) (lf 1040497) (lf 1040497))) (node (node (lf 8412490009117514285188) (lf 6715299469142098378768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356244527) (lf 9372026945722454507560) (lf 35738356244527) (lf 35738356244527)) (node (lf 7047258181) (lf 950363987328352312) (lf 7047258181) (lf 7047258181)) (node (lf 3424565) (lf 6567806592340562624548) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 8707718977986822127654) (lf 79791760533807327459983364)) (node (lf 12684992677) (lf 711652307095502872) (lf 12684992677) (lf 12684992677)) (node (lf 1646665) (lf 1144027563506122798) (lf 1646665) (lf 1646665)) (node (lf 132507057627309) (lf 8560117987306438590472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731956873) (lf 107212987924510) (lf 8707709980683172020280) (lf 9731956873)) (node (lf 64325255864357) (lf 8855355973274968883224) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191291231262545068174) (lf 9372026955618059157562) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023607) (lf 1098976173398310924) (lf 2023607) (lf 2023607))) (node (node (lf 10671579283) (lf 1144021519950659638) (lf 10671579283) (lf 10671579283)) (node (lf 34638710399019) (lf 927828392979054622) (lf 34638710399019) (lf 34638710399019)) (node (lf 614427) (lf 950350791846445092) (lf 614427) (lf 614427)) (node (lf 3211529) (lf 6125057704176870785044) (lf 3211529) (lf 3211529))) (node (node (lf 1035927981061849222) (lf 6346436645261274316816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823216672815) (lf 918828887084269612) (lf 69823216672815) (lf 69823216672815)) (node (lf 16443547813) (lf 129756533751916) (lf 16443547813) (lf 16443547813)) (node (lf 3506491) (lf 8707664933691781955620) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 9002866882067200196644) (lf 1204363)) (node (lf 128104447402121) (lf 954842291477266448) (lf 128104447402121) (lf 128104447402121)) (node (lf 1581121) (lf 7600923344060025405484) (lf 1581121) (lf 1581121)) (node (lf 108807456308923179341512744) (lf 6567707497755597504520) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379454317793767399556) (lf 864780748316999696) (lf 8560118005998136262698) (lf 7379454317793767399556)) (node (lf 11611218065) (lf 774702701878804504) (lf 11611218065) (lf 11611218065)) (node (lf 7969930299079227113608) (lf 105561438289972) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203773485263) (lf 666610811518697484) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117108257235091) (lf 878307491996762156) (lf 8781532987974186729532) (lf 117108257235091)) (node (lf 101717107957927) (lf 6715389548831227346974) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 1144024264971616328) (lf 1745107) (lf 1745107)) (node (lf 8523849851) (lf 1099008059235991564) (lf 8523849851) (lf 8523849851))) (node (node (lf 999903581552459918) (lf 107215269625920) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9224227824150620029098) (lf 864783491727212584) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810637) (lf 1098994318561935396) (lf 1810637) (lf 1810637)) (node (lf 3227941) (lf 6936777493816350752788) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 8560054953404329705510) (lf 4630814725)) (node (lf 90068884532267570048622626) (lf 8855256889685120040976) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1614019) (lf 954857687324721196) (lf 1614019) (lf 1614019)) (node (lf 8855486620552901755048) (lf 8707601867903835865096) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81000834017446539126980612) (lf 819744752580083736) (lf 6936804531906789441586) (lf 81000834017446539126980612)) (node (lf 30240126951443) (lf 864774695634239512) (lf 30240126951443) (lf 30240126951443)) (node (lf 1495254455082893380) (lf 8855274924974350483510) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 132507192074449) (lf 765702099425329164) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546503) (lf 107215269134382) (lf 1098992671441977412) (lf 10671546503)) (node (lf 9076653869361651826838) (lf 819741997224329246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8117540287063797563540) (lf 1004393985495842824) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523735103) (lf 6936723447322287325198) (lf 8523735103) (lf 8523735103))) (node (node (lf 1400995) (lf 131952335093872) (lf 1400995) (lf 1400995)) (node (lf 11658630518499585720364) (lf 837761897989619752) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1892547) (lf 1044951123436044330) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 9003074038853966594068) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134610055) (lf 3342701) (lf 8781478932684030279718) (lf 10134610055)) (node (lf 59927477723179) (lf 7822320286348798918672) (lf 59927477723179) (lf 59927477723179)) (node (lf 7822338331541218279556) (lf 102262903357486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930564993069) (lf 8560054936911655288840) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 113810124955783) (lf 107212987285534) (lf 936856486578520114) (lf 113810124955783)) (node (lf 31339638579221) (lf 7527136356769936703512) (lf 31339638579221) (lf 31339638579221)) (node (lf 1504262753983479878) (lf 7379562422871689527354) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 2007157) (lf 846770192460890124) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007049) (lf 13087244340) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719513) (lf 7379562407478526738462) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023647) (lf 116011227922444) (lf 2023647) (lf 2023647)) (node (lf 925761) (lf 8781478919489890746382) (lf 925761) (lf 925761))) (node (node (lf 30239724216359) (lf 8855121781696298680336) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356211743) (lf 837764092583591980) (lf 35738356211743) (lf 35738356211743)) (node (lf 7315693605) (lf 1098994319904112696) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 7231889378995314442276) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605869320014209028) (lf 3416479) (lf 1044949473900167206) (lf 79791760605869320014209028)) (node (lf 1062952877763674276) (lf 7084261376612771282968) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1477237857281687560) (lf 1144046255204073518) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 8855504637150434525356) (lf 936852085713371144) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114358941237384) (lf 92369915854888) (lf 8560145035292481929272) (lf 114358941237384)) (node (lf 64325524299797) (lf 954846692208443416) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912858317001) (lf 900825486912454720) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114783927) (lf 114361557778444) (lf 17114783927) (lf 17114783927))) (node (node (lf 12550627467) (lf 1080966176089964602) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 1080950780309930014) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810635) (lf 950357388916310052) (lf 1810635) (lf 1810635)) (node (lf 3195149) (lf 6936714443421567451156) (lf 3195149) (lf 3195149))) (node (node (lf 57727112241189) (lf 7084306408210998558736) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691405495) (lf 94566321913900) (lf 106115691405495) (lf 106115691405495)) (node (lf 7449944167) (lf 738665108095467528) (lf 7449944167) (lf 7449944167)) (node (lf 3162431) (lf 7010591500505180471332) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 9002839860469435924516) (lf 155655)) (node (lf 57728185999397) (lf 9371702673355143708688) (lf 57728185999397) (lf 57728185999397)) (node (lf 140200686117023) (lf 7600878308063751618604) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638257863) (lf 114358336192520) (lf 15638257863) (lf 15638257863))) (node (node (lf 92919001325701) (lf 3441023) (lf 8781713119864653971494) (lf 92919001325701)) (node (lf 61027123585067) (lf 9371657641756916432920) (lf 61027123585067) (lf 61027123585067)) (node (lf 128106595147913) (lf 100063880069172) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826572574799) (lf 936853185225015304) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013707411) (lf 1080956280485314600) (lf 1098992670636671032) (lf 12013707411)) (node (lf 1499191) (lf 756691601904173086) (lf 1499191) (lf 1499191)) (node (lf 132505178595473) (lf 9371864829330008408128) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443580633) (lf 882808885621522444) (lf 16443580633) (lf 16443580633))) (node (node (lf 120958896783508) (lf 900825489529700416) (lf 120958896783508) (lf 120958896783508)) (node (lf 103916399648923) (lf 6715389554328785485864) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056415) (lf 1004406082002976804) (lf 2056415) (lf 2056415)) (node (lf 3178773) (lf 6567788569145960087572) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 1062963872275464228) (lf 7158066364012550996100)) (node (lf 128105521160357) (lf 837748699420852240) (lf 128105521160357) (lf 128105521160357)) (node (lf 532543) (lf 7527172396562072010796) (lf 532543) (lf 532543)) (node (lf 132506789404873) (lf 8707529810309797806088) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403045515) (lf 1080971122617221136) (lf 7231970447087142141994) (lf 10403045515)) (node (lf 12953395345) (lf 8855211858086892765208) (lf 12953395345) (lf 12953395345)) (node (lf 1663051) (lf 112158508154932) (lf 1663051) (lf 1663051)) (node (lf 1144046262788374734) (lf 738671705165299724) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14295408773) (lf 1080958479508570156) (lf 1098992670905106492) (lf 14295408773)) (node (lf 101717107859607) (lf 7822194193255813709854) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 1080976069077368908) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114816699) (lf 6272631653468280750094) (lf 17114816699) (lf 17114816699))) (node (node (lf 253969) (lf 954875282128011340) (lf 253969) (lf 253969)) (node (lf 1548349) (lf 837761893560385576) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 1004407181648838694) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 6936804515414115024916) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 936846590168416294) (lf 13221666949)) (node (lf 129205167022219) (lf 7527109330774125920272) (lf 129205167022219) (lf 129205167022219)) (node (lf 97926681079912863791333380) (lf 105557411659822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960235) (lf 6789149491433807593480) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603766799) (lf 900827138058944536) (lf 9002839868166017318962) (lf 25840603766799)) (node (lf 102816619585683) (lf 7084369463003828371480) (lf 102816619585683) (lf 102816619585683)) (node (lf 130305886871749) (lf 7822284278442500816950) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177937) (lf 882795691481792524) (lf 16175177937) (lf 16175177937))) (node (node (lf 1677893641) (lf 139651063988270) (lf 1677893641) (lf 1677893641)) (node (lf 31339772813337) (lf 86869740519454) (lf 31339772813337) (lf 31339772813337)) (node (lf 974871) (lf 116012436488200) (lf 974871) (lf 974871)) (node (lf 1148555360443547838) (lf 6789167509130851991566) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88255274414894044227608610) (lf 139648916504700) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557187757) (lf 8855301938875533361192) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990851) (lf 950360688390766642) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 7010510435711887654948) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 8560136018197622521894) (lf 7305658333200028598407)) (node (lf 59927477723149) (lf 954842294161932304) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302198343) (lf 105561438289966) (lf 5302198343) (lf 5302198343)) (node (lf 110016824881924623630630956) (lf 936846588155150344) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 927828394321764486) (lf 878304192522305566) (lf 1098992670234017842) (lf 927828394321764486)) (node (lf 29140480991253) (lf 9371810764144247308312) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405666967751) (lf 864793391358541882) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662549) (lf 1071950177184858124) (lf 16443662549) (lf 16443662549))) (node (node (lf 972878684850667656) (lf 878307492667850806) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288604825) (lf 864777998195752990) (lf 106115288604825) (lf 106115288604825)) (node (lf 9076798002143725928598) (lf 950352989393338382) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3285391) (lf 8781496933888400261134) (lf 3285391) (lf 3285391))) (node (node (lf 88859811120685952352403462) (lf 711647909451644944) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576148527) (lf 1080958476085477420) (lf 34638576148527) (lf 34638576148527)) (node (lf 16443580645) (lf 1062972120223285308) (lf 16443580645) (lf 16443580645)) (node (lf 3178809) (lf 9002776810074652622884) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204357) (lf 3375433) (lf 8560136017098110894116) (lf 1204357)) (node (lf 11342766245) (lf 7822194185559232315408) (lf 11342766245) (lf 11342766245)) (node (lf 140200551833759) (lf 9371765739143089799212) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040911015) (lf 6272532570977943535624) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261177481) (lf 878296495001272336) (lf 7010564482205951082538) (lf 110512261177481)) (node (lf 61026049777679) (lf 6715371531134182948888) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906181) (lf 102262903357492) (lf 128107668906181) (lf 128107668906181)) (node (lf 110621361578709332567834702) (lf 8560172030501967134728) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1220629) (lf 1144021519011135528) (lf 7231979464182001549372) (lf 1220629)) (node (lf 34638307680295) (lf 7379454321087469649950) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178546321) (lf 954868682440998976) (lf 132505178546321) (lf 132505178546321)) (node (lf 135256306680024) (lf 1071960072789655564) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1302559) (lf 927847087293972544) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 7822194198753371848744) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728667) (lf 1004410480049553444) (lf 1728667) (lf 1728667)) (node (lf 3408153) (lf 8560036929110215540756) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 8781713118765142343716) (lf 2483101701)) (node (lf 15637749897) (lf 1080943082922737680) (lf 15637749897) (lf 15637749897)) (node (lf 532537) (lf 7600977387255553949740) (lf 532537) (lf 532537)) (node (lf 132506789388489) (lf 6567779555349635563528) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624500363) (lf 878288798956634136) (lf 8781496949281563050026) (lf 13624500363)) (node (lf 105564660367504) (lf 819738698689396760) (lf 105564660367504) (lf 105564660367504)) (node (lf 13758980235) (lf 1144027563506122804) (lf 13758980235) (lf 13758980235)) (node (lf 62129856946281) (lf 828743699054886924) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691241495) (lf 1144008874291871788) (lf 8781713131959281877052) (lf 3691241495)) (node (lf 100617327796375) (lf 86864908632094) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771141) (lf 1144027563506499662) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389615677) (lf 7010501416418004992014) (lf 8389615677) (lf 8389615677))) (node (node (lf 532497) (lf 112163273277516) (lf 532497) (lf 532497)) (node (lf 33539064504365) (lf 1144006672784982056) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892581) (lf 950357389318963242) (lf 1892581) (lf 1892581)) (node (lf 3457321) (lf 9002839851673342902292) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1006706695) (lf 3260777) (lf 9002812839971183280166) (lf 1006706695)) (node (lf 8633913990596238000266) (lf 9371783738148436525072) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 125907840344261) (lf 139646432870446) (lf 125907840344261) (lf 125907840344261)) (node (lf 16846282987) (lf 936839991085285384) (lf 16846282987) (lf 16846282987))) (node (node (lf 81605370723245044522893318) (lf 89620399226904) (lf 8707709977384637136946) (lf 81605370723245044522893318)) (node (lf 837769598262853778) (lf 9371765728147973521432) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8707854109071898132676) (lf 8855337975369133785142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852679219) (lf 1071946878649925644) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330428896601853558792) (lf 107215269134388) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953542185) (lf 8855256897381701435422) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777863) (lf 116009482878988) (lf 1777863) (lf 1777863)) (node (lf 8523849841) (lf 6789203537927871021070) (lf 8523849841) (lf 8523849841))) (node (node (lf 125905692598437) (lf 6346364587667236257808) (lf 125905692598437) (lf 125905692598437)) (node (lf 105565801365676) (lf 9371846801737359360040) (lf 105565801365676) (lf 105565801365676)) (node (lf 1876069) (lf 950367285460631602) (lf 1876069) (lf 1876069)) (node (lf 3227955) (lf 8707610890496253411364) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40134926016521) (lf 3277173) (lf 7231979452087373643814) (lf 40134926016521)) (node (lf 15906218155) (lf 1143993478646038544) (lf 15906218155) (lf 15906218155)) (node (lf 15503843527) (lf 1144026463994478638) (lf 15503843527) (lf 15503843527)) (node (lf 132507057873069) (lf 6936804508817045258248) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1140973581) (lf 927848736225869854) (lf 7231970454783723536440) (lf 1140973581)) (node (lf 33538930286613) (lf 900803496679899160) (lf 33538930286613) (lf 33538930286613)) (node (lf 131405532717199) (lf 8855355991966666555450) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023667) (lf 855781789896425484) (lf 2023667) (lf 2023667))) (node (node (lf 1269907) (lf 100066497888310) (lf 1269907) (lf 1269907)) (node (lf 864792845495894168) (lf 7822338308443889827870) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777865) (lf 950352989795991572) (lf 1777865) (lf 1777865)) (node (lf 3514795) (lf 1062963870799069198) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981128999074) (lf 8855148803294062952464) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 69823216705583) (lf 837764092583641132) (lf 69823216705583) (lf 69823216705583)) (node (lf 15906676933) (lf 116012436979780) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 7231925407792333471780) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 7231979450987862016036) (lf 1204359)) (node (lf 15637749927) (lf 79168327237648) (lf 15637749927) (lf 15637749927)) (node (lf 1144019871287689374) (lf 9371783753541599313964) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1908841) (lf 6051198663690790535176) (lf 1908841) (lf 1908841))) (node (node (lf 7379454313395251101828) (lf 819744752043212816) (lf 9002812842170206535722) (lf 7379454313395251101828)) (node (lf 11142328850567594819598) (lf 8855193843688383250456) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311039013001) (lf 927847081589604404) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203907735783) (lf 1098992667415445512) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83418980840614172431630340) (lf 819749701120606252) (lf 936856487249608764) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 9371702681051725103134) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080978823360086160) (lf 1144019866925105216) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 135255501242552) (lf 134154378182668) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 105014031999119) (lf 1080969474624847936) (lf 105014031999119) (lf 105014031999119)) (node (lf 102816351084699) (lf 92362466770984) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956932425629850) (lf 1062965521542905892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490079) (lf 8707628896098669903892) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 6936741474914936373286) (lf 4630618117)) (node (lf 25841543503883) (lf 7084369458605781860368) (lf 25841543503883) (lf 25841543503883)) (node (lf 12953559225) (lf 8855364991469339918380) (lf 12953559225) (lf 12953559225)) (node (lf 16175145129) (lf 7231862342004387381256) (lf 16175145129) (lf 16175145129))) (node (node (lf 42334217674757) (lf 107212584632344) (lf 1062963872678117418) (lf 42334217674757)) (node (lf 131954281611408) (lf 1143997876691910680) (lf 131954281611408) (lf 131954281611408)) (node (lf 1679437) (lf 1144046255204073524) (lf 1679437) (lf 1679437)) (node (lf 132507192107241) (lf 1062930883167813644) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282175639) (lf 102265520603182) (lf 8707908142365311565886) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 1080950779504082974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 116007603634184) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329366077) (lf 8781388847497343172622) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 417827) (lf 1144027568137027662) (lf 417827) (lf 417827)) (node (lf 68723839311925) (lf 9371765736944066543656) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876131) (lf 950367284923760682) (lf 1876131) (lf 1876131)) (node (lf 3309867) (lf 9002866873271107174420) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134560903) (lf 3195245) (lf 936849888703348774) (lf 10134560903)) (node (lf 24741897609229) (lf 8855301925681393827856) (lf 24741897609229) (lf 24741897609229)) (node (lf 125908377247941) (lf 1144014369366392878) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772246187) (lf 6789167505832317108232) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431687) (lf 878294296917508126) (lf 8560145031993947045938) (lf 113809185431687)) (node (lf 8929061901273685835922) (lf 837753101896597528) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1062970472097464516) (lf 1080963974449463350) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577880243) (lf 1044926379994693644) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094446217) (lf 131952334995508) (lf 101715094446217) (lf 101715094446217)) (node (lf 11511056563710617616424) (lf 8855274911780210950174) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2023635) (lf 122606955347980) (lf 2023635) (lf 2023635)) (node (lf 1040449) (lf 6936804512115580141582) (lf 1040449) (lf 1040449))) (node (node (lf 1026913085091496068) (lf 6862873421732043227152) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356244511) (lf 1144006672785571880) (lf 35738356244511) (lf 35738356244511)) (node (lf 7047258149) (lf 1004407182856798264) (lf 7047258149) (lf 7047258149)) (node (lf 3473717) (lf 6789167521225479897124) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 9002866883166711824422) (lf 79791760605864921497911300)) (node (lf 15906218149) (lf 711652307498156056) (lf 15906218149) (lf 15906218149)) (node (lf 57729259970569) (lf 116556554731566) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307497500845) (lf 8707691939896383438856) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114908697059465) (lf 1144021518340046878) (lf 8781496956978144444472) (lf 114908697059465)) (node (lf 64325255864341) (lf 918817895189413912) (lf 64325255864341) (lf 64325255864341)) (node (lf 8781650092566125297806) (lf 1144016568390221882) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114783987) (lf 846777889042399244) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579275) (lf 864793393975787578) (lf 10671579275) (lf 10671579275)) (node (lf 33539064487979) (lf 9371873817837565493278) (lf 33539064487979) (lf 33539064487979)) (node (lf 1558312546783019034) (lf 1004393987374891044) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 3293449) (lf 6272631656766815633428) (lf 3293449) (lf 3293449))) (node (node (lf 1384489) (lf 756683905322778640) (lf 1384489) (lf 1384489)) (node (lf 69823216672799) (lf 927836086473228332) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369543845) (lf 130856045379694) (lf 15369543845) (lf 15369543845)) (node (lf 3178813) (lf 8781451909986754379812) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 936856485638996004) (lf 1335435)) (node (lf 12416524453) (lf 1080943082922688528) (lf 12416524453) (lf 12416524453)) (node (lf 35738356260921) (lf 7822284272944942678060) (lf 35738356260921) (lf 35738356260921)) (node (lf 13282128667113555558440) (lf 6789068426640514777096) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1138699) (lf 878307490117713936) (lf 8707691958588081111082) (lf 1138699)) (node (lf 16174653609) (lf 774702702281457688) (lf 16174653609) (lf 16174653609)) (node (lf 8560226109437932765320) (lf 1144019866924613684) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203773452495) (lf 738668406630367244) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295408787) (lf 918828887084204067) (lf 9002893916859104002108) (lf 14295408787)) (node (lf 101717107957911) (lf 6862963501421172195358) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728707) (lf 9371873843126332932172) (lf 1728707) (lf 1728707)) (node (lf 8389615675) (lf 6124985643284297842702) (lf 8389615675) (lf 8389615675))) (node (node (lf 999903581552427150) (lf 1144019869408149568) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9224227824150620029082) (lf 900812289283047464) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 1099000915631702052) (lf 1827023) (lf 1827023)) (node (lf 3260709) (lf 7010564470111323176980) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 8707628905994274553894) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 819734305340571664) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630403) (lf 1080958476891324460) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 8781388844198808289288) (lf 1925227) (lf 1925227))) (node (node (lf 9887797121270329483274) (lf 878301993096364056) (lf 7010591508201761865778) (lf 9887797121270329483274)) (node (lf 63225610018867) (lf 1080947480969248792) (lf 63225610018867) (lf 63225610018867)) (node (lf 1495254455082893324) (lf 837769594571014198) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16175194345) (lf 801730896981164044) (lf 16175194345) (lf 16175194345))) (node (node (lf 12282224791) (lf 112163272884270) (lf 9003074065242245660740) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 837756396002246686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406036) (lf 950352988990685192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902529086) (lf 7010510423617259749390) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1466531) (lf 131949717749827) (lf 1466531) (lf 1466531)) (node (lf 95509714830349899919687724) (lf 9371783751342576058408) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1892515) (lf 1062965521945559082) (lf 1892515) (lf 1892515)) (node (lf 3359023) (lf 6272640672762163413028) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3162479) (lf 9002839861568947552294) (lf 11208351879)) (node (lf 59926403964941) (lf 900799098633388048) (lf 59926403964941) (lf 59926403964941)) (node (lf 8412634141899923931268) (lf 1144016568389681198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930637) (lf 8707628889501600137224) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 711647915559436422) (lf 89620801290270) (lf 8781532982476628590642) (lf 711647915559436422)) (node (lf 64325255864371) (lf 7600923333064909127704) (lf 64325255864371) (lf 64325255864371)) (node (lf 1504245711217672206) (lf 7527136375461634375738) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 68727329169461) (lf 855777391849848844) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 828746454143238280) (lf 139648916504628) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526455) (lf 7527136360068471586846) (lf 12953526455) (lf 12953526455)) (node (lf 1826967) (lf 122608297689100) (lf 1826967) (lf 1826967)) (node (lf 3187075) (lf 7231970431693979353102) (lf 3187075) (lf 3187075))) (node (node (lf 88858040197222780681601030) (lf 684626316519211024) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956087) (lf 864785690750468140) (lf 69823350956087) (lf 69823350956087)) (node (lf 7852564549) (lf 1099000916973879352) (lf 7852564549) (lf 7852564549)) (node (lf 3408183) (lf 936842191987621924) (lf 3408183) (lf 3408183)))) (node (node (node (lf 84122371432583) (lf 3441021) (lf 1062963872409681958) (lf 84122371432583)) (node (lf 34637770743847) (lf 7526983234382605828120) (lf 34637770743847) (lf 34637770743847)) (node (lf 128106595147973) (lf 139646433460270) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080994218401956012) (lf 8560136001704948105224) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1204243) (lf 107213658374184) (lf 8707718987882426777656) (lf 1204243)) (node (lf 64324987297813) (lf 1080947481775046680) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178595533) (lf 9371846814931498893376) (lf 132505178595533) (lf 132505178595533)) (node (lf 16577781943) (lf 1044936275599491084) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684845205) (lf 1080971125435793466) (lf 12684845205) (lf 12684845205)) (node (lf 105016045559987) (lf 9372026940224896368670) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056413) (lf 1004400584444756004) (lf 2056413) (lf 2056413)) (node (lf 3244301) (lf 7010501419716539875348) (lf 3244301) (lf 3244301))) (node (node (lf 31338833174537) (lf 7379454313390888255504) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691405471) (lf 1144008871808237612) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047274535) (lf 747672307484426248) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 936849888569131044) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p35080 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x174c401884910d2112c30d86e5096e1daa08bc4d91c4600cc5c68e7312423a3421d85df0076149c8e18e910bfe08048e286e5022e1e943af88031092112c30d84b70d5a1dae32f867f1d25045e73982010bfe06cc71184a5000e1dac356861b10961d8c3c4914d022d1dae7118e73056210741ab914d0fda045c3b5878ca38b08042ff886b0ec61fa442583570c36107435682b0a38700cc8dfc1b90bd6074a8cece071d1a351c74984d30976099c6188c838b361502436c8750f611b8e73e85df08763a6439986e510da21bc3b287670ff220241e2844b04ce096c25b8e931cb6193433e46cf836613647118033171a39cc08086cf06160b143e5875f10d2320c4908e8d0bbe149c3714c8380662e34739830b03661b3c26c8e2302020b143e5875f0fce07dc421d14d06b1136601981b9008a136474985f103b11366703865b008a00cc5c681b91086396c0ec81d109b2467c2d985eb0bee17d410782671d1a134c73e84bb233a39cc7278e670616320c37a833b0aa61c528d9c0150499210e12f84d98cb601140198b8d1ce606e40ec81d10b6617ac2fb85f5041e3a3474b84bb108639f42698bf505be399c083914705aa1bd41bf87150aa60cf2269c4d90afa134a421c73705e22ff2019c1b904a609dc13a826b1d2639f47038e5b0c86028c8d988431d1a10f42fb81d703ee083c10f82230536393c7398e910bfe00cc71191bf2386118429a91baa387174421e85250a723a5c39b82f10dca21ac43687630eca212c42c861f0cd611d425b845ea37710f48dd8462a37f06d407f81071cce0ddc18582410f6a21c416c87cf058146ee013859d236f12bc26a4535802e11b40948571094500ce74885d11ce610f43218e071cfa094c087803305de46dc8dd8e67237e12dc22f84630ad214d4251846d238345a40c551bf8daa028c32181b501821dec3c0875f0ed61ec442d82410cd60dc41d682d50dd632540858599031546ee74b87371c4600cc051864304a6351c8dd866b0182216c8dec83f0f0146ee21e84b708be118c2b491b98b3614fa8dbc033087a028c0da8377020209043d8875f0ef61e1c0608119096e1494231519b8efe465e43888069087381c01b82771d2612ec2ed843b04ea39f41358e5b2366028c32181b504a606e442181d70b6617d474b87370cd6215442c875f0eca1ec4403824108960dc41bb85271cce466c71148439c0e00dc13b8e93097609d41358e5b0146094c0dc820f0446393c74885ff10861d7c8cb48439d26381c2ed843b0146190c0da8e7d0f62210c12085ad06e20ddc3668e6705aa46d6083810b030546ce0518643036a094c0dc800f005201240228e8d1c4610ec2ed84bb01821dec3bf875f0eca1ec4403824108960dc41bb85271cce46c674b91af8daa0b525c6c21f037224847468b8d03a630be0228e231c0e00a4006843b037216c42e785f10bea3a4c74b84bb0a4e112c40387650efe093472d8c058146097c0604b8d843e2c960dc81d0924306e402485f703a9247e5f1892105060a3c72d8e13123e02a4124491f8ca63a543268e930c7e2f8c6178e4f051a3a1c1c0838f1cfa399c48f8b251809247e48f830b03ba39cc5c6821f045a38e474885dd05c21abc33481c7235b216461ac8710f392c961fe8409183606a45924c2f8ca6195c5f18c2f048e3a543268e930c7e16e4490805f03ea07c461a8e87041e085c71c8e910bba1abc2fe86691866215415582a90ebe038c60d885f09b60f8c3474c3587020c8c1fe8e7d1ce610a460d4c2f9d2a352470984f7052230bc743868d019a30d42068b24a357177401c81cca353195c057824ea34f041c8d1c6d5070a0b528cfd19f1c46468c739821f03a607442d885f5001a3a5c12782eb05fa399c8d2c3851cf9468e17782dd05ee39f47338e97070a46862fa86d505aa003c0ec519f808a07440ec821f0b6617d47398e9705e20b7c73e8e67233b0e148cdc10705a9466621b83cea32f1dec06051959c263a5405486530499464e33487b110ea21528c8c37f0d070b3c168800f0b66076233fc67f0b621a0a8c7c1b500a60a040f140e78b261342072c0e5002a039a8c6ce391cfa0be47114e999cfa10ac7394e8f837e05bc0b982d49c133a3c74c84bb1c11462e02885ff03c5462607e8e391c26396c7038e8701de095c0c889e4a30f15342a58171230b02bc2cb5183953a2f640898be4902b219c40a51818036002c2f98460a2ff03548be4e299cb60a0c74a4e179c2e38a41738e409c2f0bac1748e16a2fb05b40cc447f891e11fc2b34d5f8ca61a926aecd5d1abe159a8bdc655049945e61d191778e561ca42e6517582ee009a252c5ff03c9127e252854f093d45ce21e85390be6118a8b8c1b922df17dc0ec516d8ca2193c2cb516b8ae205928b4c16f02e2009a8b3c57102cd188e43e882a8c43188c2d28620a2cb05dc0585163896613ea412c1b9037608c23b7c76f104945862cf8469095613f427a515f8e4e1d228aec7270db20b52354c65304a11a9e35485b90d4d456e1b2857302cd4566124824d02e619540b4c6570b2d057e0b4855302bd0e761c580ad049d0e6e1ce85950735455e3218666a2ab05e40cd5153825a044c0a751518ac2154404884a0a29f05b40cd514d9c460524739514b808a07628a4c1b5050e0dd411e5147820e0b4a8a2c1b10391) (ReplayFast.packedGroup 6 0x399c2d391f1228a07dc8f68e8d23f63a4c8fe8e9705ea0bfc7398e23063a07cc8a3806300ca1b5c3868566a3fb3a340fb86d50d8a179421d863d08ea112429286eaa3f710ec0198e390f3200d48a281f710aa200c3218e29097621ac35684471d2e11d48fcc5e70c7947b60dd80331c7247b413e91f91d2e1c2473982f31c46041c1e591aea3f318240dd80331c720bd4739831d03dd47b60198e3923da3a5c8fbc2fb23eb09e473e51f38d6e18f28f6c5e9006647b471c51f1806638e42e785e10bc63a5c74691ed8daa1bac38485391ce60bcc71145a78c1206ec0198e390362351c6a481cd038a173c2ee85e10bc607dc7498e971d1a1b5421e85cd0cde18f4380847f065e018c0f942c3a3c63a443cc80331c7200d40d8837923da07342d385e105863a5c18491ef8e1239ca8f6d1e31d2200cc71c82db05d239cc8f5c7091d2d478e0dd88550f321dec05180331c7200d40d885d7228a07340fb82071ce6477c13c84371d2647ac35786ad1d2a183c15b81ef01d60c7405e8e67096e12ec8f18e8ca3d7190c6a38d490cd2199c71484b71d1a478c733831d06de15cc8f387311d2d47a603281f2a3cf0c740dd86d50e060b4c00b810903e647963098566a3c700cc71c82e705d2388c74b91e1808e45ca8efc1bb006638e473e918d05c20bec7338e97063a477636a91468e331b5416847118e22154438c484d90e221320bdc17d02f6009a3bec8770ef9476e39b8c4ca3b3028c70351d78b821a8a4a8ce071d2610f474684d3097625428eac1b306160b0a3b0c7610011474e36a8e96a3a317c433d51cf8dd63a5a8a5d14b1d2d47360cb80dea3973a4c8a5c737078513360dc914a898f133426385968f9721d43e5479186ea0ef23b8c7710f2147262c884d483af06e42f581d6a38f17c48e2c1b903ad470e2318e8ca34b01842b351a3887a118a8d0c0650acd467e301863c9c53190c0da80a3097638a28cec05f03e1465605486a8a32707b40f780150b7209428c8c6091d2145be2fa81d38372074a714d193047d320e0dc91a08d0706e43414c2f820e46ba3b6c76d10b92fe643a87a4971b1c24748493f90da090248fc1b9009217dc0eb486b8bb210ec01b84bb08961b7c335484f896e030208bc1170f491ea63b287a889e310fc03084f10c1a11ca3e6d1a51cb51d9e321823c8ebf1924325859683d706042cb41d98b9a009c0f581d889b3381c749843d1d1a134c25d893e83b3173401386ff02820cf20e8c1b90bea1b540ec800f05a5045e3af88490c3500ce0dc8033171a39cc26c8e23022e0b748cf82ef05ee07447338e5b1cfa3a5c0fb820f04461b540da85f51c9e3a440ec85ff001e46bc1698e0706e20dfc1838e870f0e078442786e38f4e21dc3d94117822e083c0e845df801600340f885b90499074601989211d1a06e40e98c2f03a1045e26c8e2300662e3473981b91c9e06cc08b8e970bea177c743830d0dc639f40e981d903ee088c006800f1d22381c2ff87670f0e07843d387630f661f344278e5b10d6468c733486b82020b02427c0a3048618fc32286431d2a3a4c35d867a8f0f09fc3c38e5a8ecf0dc48d78e6706f2092472d46e38066393c3718e5b022e3a5c3b38033022e3a5c2fa8809837200340ec4767837217d4126864d0ecd1fb60b9839e8f0f0a3414591948dc700cc5c68e730bbe3a1c20f8e4f036609fc1ba8e070146096c1de823b10da1fda2efc1171d2e00cc2ef8e930dc639f43c38e5b04ba1fb40248e071d1a134c25d8bf48fdb045c74b85f500661e260dc81d88f0f045c74b85df0dc639f42fa8e4f006606e43b3c1d91d2606e40068049049a381c74684d30ca612ec133891f1d291b8e74985f5006606e40ec800d0092381c74684d309762fd412f8e5b070209222efc1171d2e17d472781b309b2388c0198b8d1ce606e42ef8e7d086607641e7802906e20dfc733810106160b043e5875f0f0e1b3e8a681148bbf177c08b8e970bea00cc0dc8d471a921b3c72d864d049609341c98395015e165c2ce86808d9f096c70345df89b200cc5c6914d02be2a7a08bce4f09b2388c0198b8d1ce606e436e86cf1cce045c183830d1d0e1b9473e85df1d22088c2f5892103aa3a3401485271c0e467436286e28bbf00cc3678e67060e2e34739830d1d0e1b9473e87330bbd1b960dc91908bbf00cc5c68e730ba6136471182010bfe177c30f84750f121b9443787671012186c36e8d470fda21a4746843b0076112c641884f17f2198c7494869887a01242fb845e909f1ab42f8867d0c8e1acc74a48438952137a3f6c4d91c4612dc3f68e8d087600ec22547ed89b2351c21e80490bee11842cc856b0a7d1e2629285271d1a1dae21e80490bee11822efc0330ba6136471181b910961d8c43586e50a4e1daa08bce4f09b2388c0198b8d022e07dc1118e910ba617fc2ef85250a4e3a3421e80490bee118423a861f109e1d9c3f587ec8bbf393c01981b90bbe1dae746804922dd177e08b82231d2217fc2e981f703661364711803b0bbe1ab430d884910961d7c3b187a50f12129400381188bbf1364711803b0886045c1118e910bfe00cc5c685d303ee06cc2ef875f0f4a07843f687e90fd61d8c3b3886b109e1b943b5861a8fdb210c739476b80661b7426c8d470ed63a4c3308c8317f11dae2f8867b0c8e193471445df8876)) (q (ReplayFast.packedGroup 6 0x381c01a83c31d260b3490f8e970bc20ae41b881b123a61cdc90252238e6e2ff2910c3c31d2600cc71c82cd243e3a5c2f082b906e206fc0d88387072e0e4473e8e5b1d0e474c32186e1039a08f490ec86d0f310f0e15c921d02e60f0a90fc1bf0daa0b4a370c28504fe1b84709805f1c9d4876166877b837e1b6416943c3859a0ae40df80331c72351c6a483c3096e131c7468e070bc600f48f892130ef5486e41f880aa42700cc71c825704c21f323bdc371037e00cc71c81b101821dfc3bd887110ea1e743d881c9039a07dc8e982d31cfa16ec1c2837f1cb63a1c11d827f03de393a8f8c09f0146396c137893f8c9a09321e1c2cd05720dc40198e39036247c4129827904de39f41d08e5b1c0e00d4051893f2426090431f92151d22477c3ce88710ff248641e191d3837e00cc71c82fb23a60b4a90cc6790bda1ccc74b521781d602e290ac5e50cf1484e0198e39006a10d43da87b710e220fc3ce878123be3a4411680b901d60ada49fc26f1cb6381c05180331c7200d413c825303621b1435d8e911d2a477c322893f0f31477e0198e390bae06c48ef520d837e16cc1695205839a1e7443887f90785477e0e681c923be46d28f8c2cd037e0b4c8f3c5b30b821a02166c2b9006638e416692111cfa0e148ccce5b0ec7095c7034421806638e46a38d490bc6175c7468e91098e1b1433e42cd8066041c71182b9059a042c07f8025001e0dc40df91991cfa46342108e930ec63a5c2f6914b806638e401c81b1242d1e363c681cd107e1e823b1c0331c7200e40d885e1039a1e743cf887110ca1fe43c58119022a0ef429285270ec6051420e8e8d0c920dbc2f784610b9a15bc116846b0945108608380332332463473e8e2305720dc471c81b123561e7443887f92296041c0199199231a38e40d88e2323561e7443887f910b239f40198e390bba0ae41b887091d221ad439a83bf22ae108472d838f1d0d46660198e39020e388c01c82b9059a042c00b8371037e06c46a38d49171a0e141bf83891cb63a1c370919505fe3a5c8cc8e930ece1ed4438879d039207dc384870b1d22479c8dac1fd1c9d466613c85ed0dd61c2c2cd853d0b2e131c3258680a32b00cc71c81b1039a1e6443a87b10ece3a4c13c8bd88ec7351c6a485250a4e3a342f787628dc309fc727821303d90b2e32180a3058621b411f42b9857210dc1af81bf236a0b3a15cd199037e00cc71c81b124260c1c18d831d1d0e393c8fa82b91d22175c2ff81fd03921e6443a87a503ca0784029827f051a384c72d91951d290ae68f5822d059647d4909831b06420c7c8cc81bf006638e46a38d490bc20bec17f8e7d1c4606040bf81071c0e0b542d985bb0b82171c36c85970dc23a3421d91f108ea481425b84d3095e111c13c86c5101a093c15c87ff1cb603ac3c180a30171481636e8d471a920d942b785670a7611a4094800d096947c67468e07045a3a1c6a4863d0d7e1b143a38e951d26134c39e8731097634aa370c22d1d0e351c6a4847f008e117c31e84c70d7e1d1c7498e95084e1cc439e8d16859746640df80331c7206c416582d5235e3a5c2f086e110df47c40e646e18f3e219443780331c72178436692051cfa1b8439883cf04f23a4a348c6ad0d7e1b1474a8e930c021904146873d0d210b2e909831d1c9e0c6c7438321063e0c1c8cc80331c7206c4007802501fe041c1658e230072485474b920d242f1bac29281190f1621943cf8b8d039948360198e39036216c42e785e7039a3a443cc85ff03fa21d43d2920ca42b00cc71c8039036217840e687990f3a1e7c43a887110ca1e943bf878b023214942938e8d094a16c42f48e910bfe07f4906d20d03c209fc72d44a5806638e40d88d471a92118c23084b708fe3a440fe84a5000a03047035213a33206fc0198e3903620b4416785b30b8e1b5400780ff020e3a5c71185e100720bfc0e6879b0f3e21dc432884b0f16046408a85250a4e0514746836f08c207dc116821308ea3a4472785ff0c3d46661299211233239f2908c0331c720984703520f84fe0dd411e823b0b5200140f3520d837e00cc71c81b104a2007405482d71c260c1c02981e4a41710d415b47cf8d5e1f3a904c46d004d481e05180c0a40b1b340198e390bc21ccc37052038876149c2245201837e005c16951ff8d4a063c26d80cea3fb06fc2dc85c103ea005c16b51fb9d2a3a1c8a4c645229147de00a801d03ea16ec16b4b8d806638e42f08e97006638e42eb8b8ca3eb00cc71c91f1806a381a8f1c1b10bc20bec0e347cf8c82199a3b2c7b10f4a08f411d85a9000a078a3b1c4c708c51c163fc83bc8587028c0198e391d0e06c4161823f0476190c1ba91f51d250b0e3cc80331c7200d40d887b50eca1f3c1618e4f0e0a07340e285e10bae07e48f88e968e0b1ed43b287cf0586393c3d987630f4e21544018799046600cc71c80351d0e351c6a491e31d2609f432185dd228a07dc0fc81fd1ce63a4421b91ef1d2e0ba417f886b1cce388c746843d0bd2011c38287310cd612dc22f847f063e054c1b751ef9c9e00cc71c8799006a17748fb9144a3c700cc71c81b123c63a5c8fd91450b4a175c0f08e91061a47ba8fdc0331c7247de0fc81fd23e32e3473951ed8ad2159a8f1c03323ee38e2161c8030f3208cc0198e39006a3a1c6a38d490376478c74886090586) (ReplayFast.packedGroup 6 0x6c42d38781059a09e41bf8e931c0e177401a81c90f3621dc3f48391085e4534252810705ea46c2166c0051d3200cc71c80051ce639f41768e07006a0fec16647b380ba159a3c0c5a7060e001473980331c7207e412981bf085e0e441a3914d0ece0dc41bf8e7d0f021e368ee8e968f03478c399879f077e21943fd4767820e1b860df82ce872339cc21780331c7207e4549829f15c61d6457241958722065420845a7800a39cc0198e3903f20a6c21982a11cfa0bb42d38a8c8d9f1d6450245a7800a39cc0198e391cfa0bb40fc81ab13f114de30186a2894b00141ab8e72884306c42eb81c707f70d5c3cd88770fd1046608c8e0681ff0294140823e807303fc08380331c72388c01c8e7305da1b3a1cbc1bf065607ba08cc63f0572396c12980051ce600cc71c81b1006a028c08c8e9304f2191c73e8e9505da0b343cc88750f62090411f914906e20a0c7438e4f065647f2166c253000a39cc0198e39036207340e285d703f23a442d38e4e823300cc15c865b04fa38e42ee80350b82094c0028e73037e06c4166852507960b5407f81071c460bcc3c68118859b00cc15c8e390bba396c05180350c7e170c2e085b104a6001473981bf03620e5c25d82cd1d1a003c0238e2305e607343cc88750f6209041b882d4878315bc31d8714872f00cc71c85dd006a17042d881b101821dfc438879d039a0bd48e742cd896e12ec8e142b99c0e09b473e825304de3a4c39a82b8858f01940f842b9806638e40d885dd006a00147398e7d05da07343ce88710ff23a641e241e7836207e414681e0800b352415c82cd063e0c6c18e82c71d0e393c370800506ba45540f3842105420f0413f828b1cb6384c1cb824501be002c34843c1800a108415081e70a6e3524166831b05720c7c8aa835d083a1b8473e831d1c9e3a1c163830706e2129472d839704de0914749873507821fdc348887500161ff406f83fb0322384a348c1290cd7166c0c444a59d0e00cc71c81b106420b0e43a82c31c0d108629b8d49059a0c6c15c831f000a45541ae831d1c9e3a1c0df8787153a0e660d28b1886c302a412641e78a6e001420e86e11cfa0b3418e8e4f06363a1c18382b906e200cc71c81b11c46463401c83bd0ff21fdc43888750f3a0c848d581cd1cb63a4c2e78397073209bc3268420800b1b84166831d1c9e0c6c74382b9058e0b2418381bf000a0f0c1b08e5b0066463473e837103ce1e643ce887510e21e943fc84a51d2e19ac3c38bd88cd709bc8e544a59c4600cc71c81b10e123a440fe85ff03c207943c3804d000e09bc1228951004e012c2f9914a83cf00cc71c8e23007246340d881e686c300cc71c8e230072463473e81b104aa0c8443a879903cf0d840e640058dc239f4166831d1c9e0c6c7438307006638e40d8800503ce094c1378e5b1c0e09fc190887505850d868ef85e10ecd0c863d287b1241d079e0df82cd063a393c18d86e105720f0c74387871cfa2f645ef83b717d100163708e7d059a0c74727831b1d0e0ae41638321063e0c1c0df80331c7206c474982630f021e643ce887510e21e943d8877f241e381c72d80050f0e079c74684d309762f8a0f3c787006638e470380351cfa3a4c1318307087a011c0f384a5025202a41b0846381fa0aba0f3ce7d006638e474982630a723a5c17d9222800b00cc71c81bf05720b3418f831b058e0c7472786e11d261e043cc88750f4a381c01a81b1060e39f413187b11d0e483c72d87a1107e202c2ee83211a8e352412281e70516384c002852508963a3421e80470a6246940134005806638e40d882cd060e1b8473e82630f021e6443a87b1063a393c18d8e870f4a483c72d82b9048a06fc1638e070f3a21c43bf885910be001425b84bb1d1a10f4023846308ba009c2f48534800b00cc71c803503620304061800501d619ac0f281f703fa0adc3488e908cd700cc71c85dd0b5217fc3348e910d5a136611682b683cf00cc71c81b1059a0c1c3708e7d1d26098c3c0879910ea1ec418e8e4f06363a1c3d2920f1cb60ae412281bf063e0b1c70380350f4220fc405879d10e21dfc42c85dd064213643d984a51d1a134c25d8c61189203041db80050cd616a40f344a5806638e40d88047004e013425281e70bd217fc74847b3806638e401a8e930bba39f4292844b1d1a14e474b82fb23b51e063708e7d006638e413185dd0362381c01a81cd23be0bec3b3d1eb1d21112e21d84bb08951b86166831d1c9e0c6c74382b906420c7c1b881bf171a0e1472d827f0a6e1b847498e07006638e40d88e871c9e09fc3b387b90ffe21743db883f0f021ecc43b88610f6a21c4403879d0f6221d432184371a8e352401a80a3058646540e491ef03fa3a5c74882ff10d61a447118e8d056a10f4023847f0bd203ac22f84b701791b8621b80331c7206c413c8e07006a47c411d87b50f6e21c441f879d0f0207240fe8e910d8a485c15a453785720f0e9098e06859b0ae40198e3907863a4c166826304b21f32166c3c31d2600cc71c82cd243e3a5c2f082b906e206fc0d88d471a92381c01a922123a639f41c2837f071210dc1698e5b1d0e16cc2e386d70c86028c3708241232a1ed43dc87b105fe21c43ff88751c461e74403885d0586072443581f71d1a0dbc023857302a6159c8aa918900c2009c8dd80ab0a6e165a8e9c0331c72))) (q (q (ReplayFast.packedGroup 6 0x21c43ce81c6865b3a1c0028e731a92017c0318e13050a2f7c5ed841f07ba39f458c838703410ae60528e870072001473980331c720e1473e82ed083e2fc208cc60f0ca646cc0fa40a58232033c0528e8705723a4400280391ce607dc0198e3917de109421083e717b104660198e39037e00e408c8e9323320b3e326824a857307dc0678039000a39cc0df80331c72085c727830d0f0e0ae421284a4814b3a1c16780051ce600cc71c82071d2200e46a38d49014a3a4c36285e50cf619fc2e0864b0c92167474785968643170433d42cf806638e41678e5b0ec60c82167c1bf00720b3c0678005151a453408382d50b82092a190c0cf00722e12167c005037e057c08382cf059b04dc8ad42c380720f3a15cc1b10fce1fac43a88650f4a1e7c0f081df0b4a00040e540a5806638e42ee80cf0072001473981bf036207dc0fc8e4f0c121e0470981190572396c32180a5050a08fc3da88710f3a21ba15cc249002a07c208cc0331c72099470340cf800a39cc01982c31c7100e60028e73006638e40d88253019e051401c826d04f2396c7498e070bba190c01a80a302323a4410381c90f321e6c43a88770f621fa411f824106e20ae474383e707aa0d54161c2f305ea388c1218e96857300e41368e5b1c0e028c12980331c7206c413c8e930c8600d42ee80051ce60464748820703921e6443a87b104820dc43ce887110b2033c21982b91d1a0b0c35a915685870b0c00287311d2e1b542f982430dd614bc0b242b9806638e401a85dd03620014739820703921e74438877f06410466166803904da396c70380a3006638e401a82791d2617740678253000a39cc0d88d471a9204641bf84330596393c0fc81c90f3a21c43bf82c305723a34190c4bb01810ae642782b8859706fc1958609042e07ba08cc03904da396c0028e73037e3a1c19082cb1c9e0a1408c42cd807209b472d80cf000a39cc0df85510aca1b5c0b2810705aa451c1bf83310642393a161c133065a104215cc5e9087a11fc22d845f0ada011c0b24243837e30ba08cc7811c2500e601c8e5b04a639f41378e931c0e00cc71c81b1000a39cc17685dd006a07343ce88710ff210ac39a83c48073094c73e80051ce600cc71c82ed0072393c0fc83910f3621dc3f480cf028a10a41ad404d8c8e09f201cc0051ce600cc71c8e7d04a606fc0d88039009a081c74886090f020e5c7098e87014a0a14161404d800a39cc0198e3905da033c0a2825307221e643cd887510ee1ec43f48119037e00cc71c81b10f6e07bc00b805f0b76183c16b8e131d2a0dc405286450512090a01cc0051ce600cc71c8e7d05da094c0d881f707221e6443a87b1009a183c01c8e951c2608ee3228289014a08fa026c0cf028a39f40fb8253000a39cc0198e3905da0e443cd88770fd204643cc88750f0a1ec414f829b037e06c46a481f5002e013402f80651c26029415c8e8704760a2474a86e106e2090431f86430d4a3a4c27a84ab0b4d08ee05280331c7206c411d823f06e218fc322841123fe3a5215cc0a507a20a141ba4119800a39cc0198e3905da0c1c1958355083e3a1a067c253037e0ae472d82cd1c9e033c02f81191cfa1edc14d8357007207d208cc1190572396c8ec83fa86af04641668e4f0572396c0028e73006638e41958e87059639f4176841f188d04660df82cd1c9e033c02f83570572396c12980051ce600cc71c81191cfa0bb41c8879d10e21fe401c81f506563a1c20f87908073017c3db8357000a39cc0198e3905da0e443cf88650f161e6443a87b10b7607a43078e950c8a00e40df80331c7206c416b837123b209023dbc357000a39cc0198e3905da0e443cc88750f6206fc0f881ed0c1e0cac8fd47818c12085c8ce4357800a39cc0df80331c7207dc103919103e1046615c8e5b1c0e028c0198e39006a09e474986430bba0b3472780cf00be094c0028e73037e06c40e487990f3621d443b87b10fd209041b881191d0e0f9c14383d51d2a183c0fa919d065e0a743c091af1d2e0bd41ab47819a920074085819b01bd046615c8e5b04f23a4c3218253006638e40d88e0701461ec4120837110be0b3472780cf00be06fc195843303da07d4209829d042e16ec2fd860f0e763a4416b8e950d5e007434784db01c5033e1668e4f02320ae472d81bf1a92384c067828505123a1c74a832b0c1e0e5c0fa81f705360a7c10b801700ca1a9474884f509561e0473e837f059d1e060028e730856169c74987350d6a344a2d3c253000a39cc0198e3905da0e443ce88710ff210ac90c83c4819f0ae472d80a5059a393c08c8253000a39cc0df80331c7206c41fd8e7d05da169c1ba832b07221e6443a87b10f0a08fc11d86430c8a0dc47498e950d76183c352839703ea136c14d804d019e063c2084391806638e40d8839086eb094c0198e3903620dd22d3c0051ce600cc71c83fb1cfa0b3472782b91cb6094c0d881f7040e3a44304839706eb3a1c161c37504760b0c3d843fb859a393c15c8e5b04a6001473980331c7206c413c82cb1d26381c19584330bba190c01a823f0f6a21c43ce81cd03920d3c1a28c52859b0ae472d80051ce60b34190c0331c7207e412981b11d0e09fc18682cb1cfa0bb419088750f320e468fa81c48597094c0198e39036209e474982cb1c0d0b360028e73006638e40fc8253037e) (ReplayFast.packedGroup 6 0x154c2b2871297271bcc312870e9723411483b82e91f8d2e3e2b3870f0c6a11ca1dec40d0b420ef25c6c5a322a91f2640087c89717077418c4b8990ce1f1219bc4ab0b2d0cd619a8565066d2e1e09181370ada058a5c2c57f0b020e7a31fc5a30c7d0cbe205832e970713ac0724b19811a459a582d16903092a26042807f004d1fc61bd87df10fa1fc24fac51b088a14a23eec8850fb9254637b86fb0b9923ee2d0885d080e15943a348f98a3a46e2411c867104521ee2d1840d22a91f9e0b687e690eb14842cb48718c1218f227cc50709f121be37a87128fc3168c3f0485f8b46100c42f8055033d217e2d184030fce0e440ba8026909f015404b47e187fe45523a9c08d0c79027604e875317291e3e43987e087f71bcc37785cc813b0fec378809d17161e3c38985530ae62a2442787f98b421fe23c7c09d17161bc42d083fb06d62a243c7870f0aa6069458287f9880e1d1c2ca819a8f1f02745c58b8506d62a24386884f013a2e2c2528b890de216841fd88f911f6101c3fc8b8f17260ec436f878e90bb1684203914e909f0694582482d8e4a1c8c2e6482b8a421c8c36d48118b421c9c206874c8a7f14742cc853e9017147429f48078b3a140425584d08ffb179433d453b8a3a14ea3fcc51d0b421d1c3a5857f0e4a1c8c301853b0bd2173204ec09d083a168447c88fb035206b45828a890f3a05b4099914f0332103406887b7079e060a04ec1af13e9026e04d800b0139108631684208f2f180c2f291f287f70fec3cb8b0487f71ff41e88753172a0fec3fc8b8b094a10e45c4835f170e0f9c5c147fd8f2e2c143fe87f917151ff63a98b950de216841fd88f9094a101c5c4874708721b4c1af8b93170e2e1416883b10ff70aec86447f98ea62e542d083fb11f223ec0d681af151227d4099879d02da45f406887b703051e5e0d48b8b1726069c4fa82ad0f2d1fde34986970b991fa62b98162862f0d1c18b47e78b46100c09f819a883f15cc20f47cd82da06223cec13d22fd05de0bb80d10331169e2d3852c8f2315bc31a87168ea71d445c9471986de1c5a1fdcb930f3a0fec5c5871903522c121fdc719160a0fec5c78b930dd21b9c2b588f911f606943a8875915122e545c8836b0de2108438b471987f62e3c2cd8b9302da1d4c2b287190f222e4c37388f911f61d2c1e286970f2f1d645c84753a29e1c665c987190f2e2e2a38ccb93083a0f3c206875317290fee47c88fb07f62e2c0d681a9035e2a2458289f50ae604cc2d1816d22fe453c8be80d10f6e058c0b08365010a009c291810d06fe1c623dbc1210236009a3d8c46909451e9643e887a87f70fec5c9879d8b421e421fdcb9307922e245c283a70dba1e3c58283fb034a2a223c7c16d0f1e2a24099914f0f2f101c3c8c75117291e3e28d81130a5a20c442087d90ea22e54203819b027e2e1c1a3878d85760c0a3c3c82b10fa20423c2c2bb06f51d962b9876386d610a2382c873105918fe204813f22a9169e415887d0f1d129639386f1085716842008746885304cc0b144258c061d12210c6f10b4218942e687250d261d121fdc36b0ae61d445ca86f107f5107e09b816287f714942d087170bce1bac39184330e8d0f1628e86e922da17321e1c8410f2d0efe09b86fd06710ef60999154872f15ac389439182ee066a0e4c03d03910dd62b4859b0a790d6e2cc844d0a790d5e03b87a510ea1dca198c6530d450cbe39386fd0e8d0cb62e9861a865306ec30991e8858f06ec19683290ace184c163432d837607bc161c6f323c909062e085c502160b5211ec5c50b7201640f841e78bca19f2067c2530cf50296186860103cd00e62f68680800b001473980331c7200e405282ed019e0dfc73e40a5806638e47038035014a00e400281b1047a0dc41c7837f2426396c0e280a30f321e7443a88710f621dfc3fc82410c7e190c3228e931d2a1aec4278e7d24323a641df423d814a00141618e7d24220e443cd88770fd23a6411e8307094908f61618e7d242202941c8879b10ee1fa4002876704790b2e0568596858700e421982c2847b39cc8a6842f06b5071e0df91f6814b00e40028e73006638e40fc82071c9e0b2c7484039814a0f0c05280051ce600cc71c81c700720bb41e48e7c8073029411e81c7083a0dc47438039000a39cc0df80331c7235241e481731cfa0ef43fc88710f3a0e440fc82071c9e3a4419787811c2606840c88b1a847b071c052832d03ee10741b8823d07221e741e488710e0a39f211ec0051ce606fc019823d1c710cb601c832d000a39cc0df80331c7208f45c2432d800a39cc0df80331c7207e41038e4f1d2218240f742b98ade159a0e3ce870072001473981c7084a2fc20e3c1c71d0e00e40028e73037e00cc71c82f305ea0bb47118e971cfa469c72d8423171607e41038e4f1d221e04709828517bd071e05283711d0e00e40028e73037e00cc71c81b11a8e35240fb82b91cb6071c72787870eca21d43cc839105e60bd41768e231d2e39f48fa8389070e07242f185dd1d1a3a4c02384c722e5071e0fb8217038d08f617982f50f1a388a0e3c0331c723a442eb82b91cb602947438039000a39cc6a481c7065e0cc42118bf117be0bb473e83890e8e30941fc91551641071e1b88e87000a39cc0df80331c7206c419681f50c1e3a543228287047a2f7c5ed87b50686)) (q (ReplayFast.packedGroup 6 0x30943788e932476306c22285291052207492787450afe165439383cf030d493e342869b183a493623384dca49715cc31b836d0e2d492631b836d0e21491e23085ef09a949163788716a48704cc0bb879d0f6d4906378874485930b2436d523f8c66173291ec5f7234547d6099917c889f30842d3844f011a024415745ad8aca059a29ac13302cd113e2d38571183e308c2278c1b247a16b4414881d0c6a14d42878a0d0ea2069c6128b210de204cc8be870f018a47848fa84a08a6b169c2b8891d0c6a128c24f85350ac615842aa855b08d211ac8f08b8ea47b169c2b8816102662c8491f850f247948fe2d3857102c2158c31a84a2889f169c48d891d0a1216742b8923b0c6a046c09084a3093e14d401391690aaa156c235844f095e06242cb9177079d48f60d38a0ca477167491a5239826a4642552c4690a2916b608785ac8b4f169c50681ab154948de0968347029d48d60c2818d02e60f3a919c0dd22f948c62b2819aa45f011c0c2522d822648ae36f852ca45304fc37e840f0671489e2c884d6a44b015404a5223881a48863938746a433208c3ca5217894220562b087168a93010c269447d8a92205423e52138b9a4846258869509e5483e01f8094a40b1e1c29444efa2da13bc25a51ff88d213d28fdc0cb1ee147d6232846923e947de25784d09077186c41d884aa3eb210c60e51f3808611728f8c5ed0cf547be256859690cb0504432517f8b3a2c12047c08f0ade18ec8bf51eb888a14ac25e91e9903620ba72dc4451cb614aa8f2c16d0309478e0828198a3bf04e401351dd8be6117a8edc00505b638e28ecc4ab09e5474e0b691cf8b3606128e5c139021930866118759184116b6749852c8b4f16b42d351c38c1e07d28ddd16d0d4916b6611875905563082004c0090b5946e637e8746a32717a422f5171809245c226ec4a909b9462e023845ea2b312ac27a4e99898a165a72ac5e908b538a63d091bd01852e2e37a8714910b11a424d487d807e010c29e4877828221ce02d856688af115c29d48678bda17bc38785610935219609d8026878b1b9c1e2485f827e217a29ac00b0a69215e0de915890a715c472a48478dda2e2a422c25f1c51210617e8e9889f3167c27c41c98bc60722167c1bb059d20fe0de91928f9f17443e74801837a0b3a07fc1b301fd112e2ed844a823306f408c45df8406462a162c1bd0bbd092e0dd824a83bf06cc0ef41b7836e0b12160c1b70581078e0d981e283c306cc0f0423f836a08fa223c43b088d112621d8448839b06c40e6452d8a3614b2294c51b0a51072e0d881ca838b06c40e247db90021f6a2bbc8410aed20de4208836907721dc41d476190ee1d82402c87710091e6e43b879a907b21dc42b481b90ce206a3dec8670f791ebe43387ae8fab21cc3ea483590fa20d240cc87d10311f4e43e87d29073221441c47ef910a1fba3dfc8850f7d1ffe3ff8852901b1ffc4064777907e1dda3f5c8650fd51e2e432878a8b5b211c2d6483b908a16b22bbc83d0aed20e641c8576906b20ec2bb4549906a152241bc8370a9146ce2ff81e5836607928d8ce670b82092400e82d4863f1b54084831f05a546be0b691ab8266066a212c5a1084938fe2b98e3e9c9f15c472743918b460e4220fc365083d0dd628e8374847706d411d4361837a0d828cec1bb23391e762d1879ca2fb168c8be51a9837e46ba8ccc60f1abd45ee0de917aa2bf16848af51638b3e458a8aec1bf22b91aa60de86a888b710f422d4461887a118236dc5210db50e760de839c821b148c08641d5837207520f9c1bb03e507d60dd81f4849306f412441f1837607c20f7c1bb03dd07b60dd81ec8a8314742a0453d8a3a14f225ac4410969117621e845c88bf10f422f44f58b3e13d2239c43f08e509460de82509ccf06f4125424f837a093a126c1bd049913de2cf84f689e7167c27944fb8b3e13ea3a6c5a10e991d162d087448e9316843a44e39806638e2002c0051ccd0b560df82d485af06fc16b42d3837e0b4a168c1bf05a1451e0df9146833f168c0cf41998b4606620cdc5a303351d1e2d087468e9716843a5482b8dee20aa3c0c1bb0f0146560de91a8a323009c3db813102c13a5e02184d08b4f2a9404e9191034a06ac5908a0d05623a5c600834d0b4d3a5e8aa91948b4f02748cc8c1900e2168c3ce891b1802169c2a9917d17be07b40ee905701ee391a2d3cc230ea23a5c6128c1f0de2146c3898bf10dba454c08985a6a34f15bc31a8714a34b043c0c241a18b4606828ccc56f0c6a1c5c3789195984a1d44611514f8b46453a8c8caa518461d4461281a5164245541b7518d821e46262ce8184a2ff11a428284a2a2e7005c094515b8c6a1c3a0cec5a3033945562d0813f081e453a212c6fb084945362cd81270309452e2b28162a293167c23485669d330bdc17f8ffa9d2f15ac48d891d0ea21d646128c210de21c4c38b86e7084105de2d181769d2b0aec8214e938dbe2fc272dc78708f1035606880d5004d3956287808d02c2158c251481390e6204a727c133011a058271fc6f506ca1c5a711c81d101d14ae28d852a9a93119c23e47c590ce1f1414b47698de21c4a004c009107e1da2197c5a1065d31262b18160906321044184c2f9d3638fc0fe8e54903b221440e493f837a24fa5c5c3f517152f8e387882b08410d6e28e835a972b) (q (ReplayFast.packedGroup 6 0x168c50f8b37019231c2631cc63019228629afc6410cd14d762d085a326ba317c1f28b32a6bb16842d183d707b22cea99bc5a10b464a3c59d933718ad4d6e3a88c68a6b300fc04b535780b207c29aac05903d94d4e02c93518c1207c29a7c0ed009e01ca588c0cb018e2c429a5c5a326964d361f283df07b22d2a9a5c5a10b464d2c66083d716a54d2e2d085a307a60f745ad5349a52e02e29a3c3f707d62d529a2c5a10b46316459a83f118d118060288600a6870fa467453418c1e07c299fc5a10b460f8c1f083d516b5278e02881e4939b27344f1533d80a60a3c30053398c824ce299dc059004d4ce635887350ccd4cde1f48c5ea66b14e49835333829a01ca300c60103c54a3e2d085a3251d4cc605486a8a65f078c996c61d0ffe1eb2995c9cd14e206ac4f149cd834a069c4e653298c1e46720e2c03503894c9e2cf85a30152017c07453258ae61c5a2a3c2ef05e6405218ac57315390c4e18a854706254c8e2b785730131040e0a88102a64300dc223919b01754c7e0179144a63b019402f84f4a63719341378360a633177498a91ad0cd14c5e323860f0d7213ac3525315806a45127cdd3151f360be47f4531585c60b847bd531388ce137a988c1a503522b82199c5650e8a1d1c307833303e94c3e9878fab1ffe0b9c860530fa61e3e841798ff0a61f0b6c16e8f80a61b4c3417982dd1fe94c3680182e721854c2e32386788d331a6423784f2a613036c8b25307892617a40218460a60b158c243816090a7023442981610c5e158c8d1849c820b17942f6870e814f04140538026a60704fc201819e824b15b4042812502c14c0609191cea5ff010c2f4849308bd4bf613892dca5f707741fa9052a0930a8c3514e51824614f271dce5120023f340ff8e3a9ca341240fc82051ca1412673a81fb20b139a67f681911e513916734820903fa3912734d04903f639a297cc03f01314bde27a86a49db34bdc97c908d04c23b6297cc25504ae3bb297bcfd51fd6096c75f52f5a5ea403412b8f08a5eb096c12a8ec8a5e742a477082611fbd4bc608382d6a5d74bc49758edd04b23b0a975c25f25d54bc6786901104ae42b2772cee504b609847f14ee59dca095476652efa1963bc413390e2a5db419c7e68255207929ee53d92ed2166096c78952ed84ba099c76f4a7ba226429412f8f049233245448b82bb123127a653d81ab034a27a2975c2651fb14ba641987db06094b9e3298e66810f021c0408026a5cb08845925093a1264b9412c82571de54b967fa825f1d7d424e8498fd504ca3b62971c3451fd14b7e96f92e11ff20bdc7bc52e185ea0bcc7d252dfa18e3e6c17f8fe8a5bb17c40e952db8e921d2c37d882ca5b3037406d8026a5af0114024853ca5ab16f42e186a4a5a716c435252d18b3614ea5fad2d10cc2197c5fa52d1994e198c5fe45758aea064a967c59b25494b360df81bd0736252a965c17303114b2616886d90dae1d1a963c57f0b020e82962c5170a2a0d6e2b4835a831b166c093818c81ab4ae406a5175a2d219aa06ac0d5027b4ae40cf819d027a45d2961c9510e95060e0c18581031915d62ba84e088571c9c21552c18ffe1e8a95fc59d030d133e2c884cea57b05e40ce52bb8aa6158c2504a7b94f6069c4eb52b982ea04e40cd51cb82ea472a95bc1390fc149c60b681868f1b14b4938878ca56b187403b92b38eee2142958c4eb0a294abe25484e0a3bf04f48ef52ad853619fa955c5510aa61fe2918c5810afe101c91892a9880e1d1a23ec46708f94a9e0669219a432064a952c1730792061a260c44509814a8e0d28ac0a5432a1494fc1ab13e14a760d58a30a53714b49388302a5330aec8475297986a1dfa94ad27124dd423e1f38235211d040e0818142a2e7002c8b95293808a4a462fa8788a51f4a2c946d28d07f20fbc5a5528d96620fc4628528ba5120fac1fb8b32a5130fcc1f383f516b54a1e006801d02514a1602391a28c0f12a472d86b523d5125624a84830acd181630386050acd1e361d7878ca5072c040d28b7ea503069c0d289d2a4ff28cc0d58ac2a4fb168c2d0841aa4f7111429552798daa451a93bc39f22f60e6a93ac00d049921fe43f8738a4e716740c4527190621f62937c3b10f191156234850309450dd622a812706e949b61af86f50f2149ae2b78635093549a61af886ea4cf02a4013526589d6145a931c6530499474632691d0a433486427152618882165a92fc69b09e54976301882ca4b71c5c392872324b3180c2f385cca4af20b43a252558c8e173291ac6fd0d3e308a8e0c00d238147a6393839ea38316748e04e938c761c5a612c59d0b2d308e202882d0e8d308631b8710983f1a7c34e85cc983b11cc2b344c18a5247a426048398e3e20e260dcefd05ea3b2260cc5f308b5304625784d68b4f04d404b444f889e169c091859b24693006393874c97e311a42794bdf826e059a590c13502c12836046815e889f113c611491d8a1a135248dc6ef0db5113e60d810f1842113c60c8c1f0ea230943788e930a5a20a4419881d0fb6246c50687449237169c48e891b17e215cc3938723182210841d88e3f248a30041a0878c941b169c48d891d0d0a1a6c60e8bdf08ce138c06680cb1642490c50652538aa215940b052518ae60db48a5924aa49f164c26a523b8be6118260dcc21089e306460f8c230ea2) (ReplayFast.packedGroup 6 0x16f421f85c308824f1aa23c26f0cfd511602a80dea8872a5403789daa47b012491e544188ba011c0c146b98d721d12a1fc045238950960229424a87b16c42d9872ca877041c16a543983da07bc03182c2a86f02bc12854358c9a093aa13c3cd0cfd389e7139426a32715442a9833a9483122c8c94a3594820fc41fb8a34a86701540495431886a1d1aa17d1092006082473b4e2782920534713413b866a0cf409d82d4a85b4b1c952530da61a3eb47c182db1f4550ae2a68596a85316cc2e08678a84f3eb40a38e76a84b17c43c454238bea4712a10c47109f5507e2cd8596a3db167c23491eca83b10048af541b879a060aa0cc1ab13cd505e0d389de8cdf19bc2e65415835627caa09caa1034a2c7225fc665016a12faa08d2431c9d503e0d58afea81b03648be540b835628f2552c4a1154a127a069c46901a5502602c8096a7d313dc27d84690a314f8e2b693e886fb08d41be534d82e60f2c0c44cc187ba0f5c6605143a69a4f8c5ad4fb9a2863ee4293913aa80f0b5419f5405823e049c01343ab87520eb41d58bfca807198c3328cf2a80305c40c453ff887e147c2b353fd9ca215b48ee93e8a473154c91c52e9a5d214b2086c1310219452e2a8914a80cf04d403353fb8afe16540c253f982e212cc05853f7837e06ec19d53f58aae14849f9c2d5067531262a78c48a7c70f5c9f153f1894612742f491a2a7df06a40d789f0a40b06bc0d489ec88f306bc0d489e680fb481423c407b80f6000403e483982d620e2092ce5127d204948ee48e591c6239401353ed91e623d401353eb826a020c0b053e9824623e29f3c50523fd4f9637e86f705a54f8e1e983d916a54e960d481af13954c661329318a6d302a412444ef8afa13ba433c5e510cd4d1e32693a487bf0f7c9a35345a6d24d12982c1390331151e17b8546a5c3153c982528d85b64b82945d28d0e764a2a48ec59d1239454e1a39152a1df168487753998be64e62199c0630665040e02b8102a61312cc98452e580824b929f0c59d23ed07260d881c8859f09bc167444b806e112a3a6c6d70b8216ec35286d90e994f7e09987e08df71bec37b882d0fee1d228f6c51d23d94f762cb84ef815613ba9edc05b090211ca9ecc17903314f5e099816702ee2a229eac4a9262543be28f843f0ae61bc42b349afa1ea3bdc25d90ee8ea710f472885c70b6a1bac3a94923924624b44d7866313814f4e15d92dea5a3022c31e51318b8616d49e8867b223f10f4220859d0a1a13423a9c36b0ae61c4438985650ea6059a788d11f226212ec78849ad8ad64b42491c9230cbe19944944923935a198449153d18b3a4f2a8f4c3c902e610048f44e9b9ca2171c2da86ea9ca3166c7284c2f9d3630bc10182091fa14f3e1b586f126494f363968596a79710f422084d6a7934b7c7d782db1f094f1e35184faa05b08840ea4947834a069c44546878d161a1c4a34e9b9d3642140fd902ca77f143c9df53c585c2391297ac43d087e15c425052f3a5ea4bca3a9c22f0b7a16d41568752a787070497582631dc94f061c98596a7671bf49d94e518ada39429dfc43d087e02342b8849ca77b141c9dd48538ae2214a9ddc441087e497a9d8c50f012549ae21e843f24d54eae3aa875d0eb217344ce93b113924eac91891e4a757168421e86f127564ede2b5859b0a794eae47a86eb275615cc0d288d0a7574eac9db53b98ad614f29dbc51f004a10fc00d85670e260dac0a153b18eaa1d6435693b0a76b15cc28f843f0dea4ece09b8566a7631734009802513921bc49d8812311a206ac0d288ab11ea101c0b6874b033a036496a53b18dd604a49d7c36b0ae61da29d6c36b0fd14eae1af8712a753069c44f53a7834a23aa9d2c26f0cf94e8e1bf82d4a5c70aec97153a18dea1d2a9cfc34503ba41029cec789053647129cdc98d088a2652069c0d3096613d2985d30b0cf219243a248858a0622129ccc53908c148fe315923ea6ef180c32785cca4b71d2c92d8746a66f02a493149cf834e273a4f2c1ab13c94a3e59581a5155136560d389d89483293c1f48a40928b16842d1928f266e365494483ed1981250e4a189450b9937b6304820f0bd607546d6c00b03e136562d085a3266e4a249478b529acb2d9c0d28ae49ab70924733800d1bd935460d28a9296eb032c5ba4d4ba6ee356c6a882631ac934f68f0849a8db71b6c2e646598cb217322efc1b30bbd34ee69e8d771b2a080c69d4d3d9b5a34f40fe8d4a9b5b07ec1048daca72f016404953958abe15340b053938b7209329c8c5890b0e16842d19387073d4e3e960861aa71b06b4538538b8bea07526f6c5b103a937066c58d5d8ab615742af854d1bda35726abcdc11aae09646b24dc184ae09946e053899aa235ec12f8d98a70f0c8c20c538586464e0e30481eea7031d5c621537f8bd608a49bec04103a94db610e936ca6ef4ddc13282611bcd4dee3d0877700e54de62dc867ca6ef361c1338d989bdb09946f653758eae34d29b9d34903994dc65b1844516b94d2e2d085a326964dc49a39343a6862da29b8d34b0b42168c5a68ccd26df0fc465d48458bb621129b6c60900b207ca9b5c643047d4da62d1933f26d20fe41f78b54a6d316842d18b6907da33a29b3c1a716cd4d963438c72a6c7183c0f7535d80be07b299fd33f26b94d861fc8ce898e31d4463e4a1f8b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc45288a30de21684a6f84210c4a28b4a7a8a0126721b54a858a1caa8704fc8a74083826a020c8b355418ce21732a9fc5e50e2154f639383ce865b1ad4196553b8de21d2aa21c7572482310a5e6c6092339196628f85210b16163432c4a5da8862f34038806b14b9510ea218aeaaa7317a423055378aa60c9c99c55358b7218f2a99c27503a54ce619481f300c6159a8d6c263267246b40e650d1802a003404b4fa582ae060a17ec2fd21a254cc17d82e11f490bf6a9a82fd202a0bac7f542fd85c60bf47fc55359ef23df41728f84aa6743447ce82e91f65434617f82f905ce4342975c015001a024a772d2eb1dca099c12e8ebc8397175c0e5553183f2072aa97c69b12a2495aa96c3cd0f9954ae311810f0a59469631191a48b4f01549ac416382c6169c0af41258ada4fac22c8124a59f048c96741158202045223cc4791682069c51453a593a606bc55e4aa5aa4e2a9428c4d95a74a365453e552988d61282a93c56f0a31549625884faaa471b843b3810902c1548625d9318aa3f02a412841a1881a05e4910915f0aca4cdc0d0551d82662172a8dc57306d654660b38163014f015401f80a6aa2f01040eb5515a0a240d412d8ed28f8b22240ee87c4aa271b5416851a5a34a49ea0c9c16b025e0fa40c9545f8b3a12ac27f945ea2cb51bc2cd851d0b4605b43ce87cd231250141e680d1095e4594a7c8596aa2317542ef8447100a1e9a87cc655049d431e87c8ff921a20bb486350f9aa22405416d90f8aa230b641709006aa1f0ff4a7054a582be059c09085590abe04d4a524a3d834e28f2a62c1b9298a4e72930c5a302da4982a86c2bb068a4102a85c34503ba0aec82052e383864b8aa84c3af0576070c7f555078242060a5c3c35d170d49c68d79271086210a2616c5510ac21bbc37986f1185a18d444285030e2210f490885f30b9a24bc3a8892aaa0b077414b4c2d8de230b43a88c2aaa0700540f855018ae61c4aa7fd3b90dd553f602c821101313dee7bd82eb200d53ee0b6819ca9f3195473354f78da650f437554f58a3a148437554f382da0f240c454f1865e1bf412886550e8953be2b181988ec31c9c3a240b388761e9c3d588050ec21ddc22380b300ed53b60b98690a9d700ac2e884bb29d311dc22354e7871e1aa2a72cfa71f5e0bec7bd54e386d64c92a70c36b0ae604dc166841f0dea38fc934824326a708bc9a9833aa9bf1bc492546578cae0932a6ec1410671536e633875918c953666648759199550de4b28d33826e1bd469953458ea2332a699c36527ed347631886291059344668887570eb634ca688cd0f0ea2344267fcd1d0ea21d6c67f533f802a09428a1d23f0e2d115e374856b08ad3306660914289df164c27748678ade219a164c6f905914c1699f9344a3fb05d4982432b8cae50da0e3c32b071e071c8fe8250971f2e4c5c75175831a45d2611c6fd1845535e36a86ea977701ac5dd48158a9e2052a6ac60f0661534e33a84d6a57f05cc1e592be9a6334c43ae8d0e9a5b34b43ae8d08a96752cc58154d18eae271a68eccfd0eae3472a67c351068e332aa66d1db1ce5532e2918128a99317d437554c7804a004c09454c5802617325e6ca0100da2f32a61c5eb099918be29c862ea9830dfc19e54bf8bda1baaa5ec5230a420b4aa5dc6f10ed21c3ca5cc63706dd3456a5c8d170eb23452a5cc7550ea2344aa5bc75115c932dea5b8cb90eb232daa5bc7550ea232d2a5ad4b316021d6458154b38eaa52c63a88afea95f0d3442354218956508229fc56b0a7d52b631a849e8c5f47c426b40d38a0a034a313c62f0c4d52ae2a9833ea9530fb465d46278c4e1732a53c50d28c1498628f9260a94b45a42cb54a381da3c2aa50c4d709a612ac28b549f875e339aa4ec5f309ad526e25584ff09a90cde2cf8336a93303345315497900a212a74bce9703154e662c884d50a1216542c89399031521d62e6917710e9525637e84050e95497e25584ff24bd524e283925ea923119c0b592a6a91f3a4481281fb20f952362c98184a91711bc2b354898246057a2d6c5510b59204e410881328f11bee37d8746a90f447c4cc54858bde468aa41c1a515b552068c280ad04991506592891f024e1502a3fc02f0bba072a9ccc4d718a3011c9cc43dd87ba3142405c53d23ba202aa3ec045164933061f28cc0a8f70114a11547988ce11ea90cc467019a4862a3bc4110e8d51d62809158a8e70fb463452af819a4aba56ec1a515b951c62dc867aa8df05cca37439d8c9a0e72a37c3c924e53a5e2ce85931d2e45a2a36c593031148661f6868b243151ae285844d09a11ece03087b2a48f491c2684c7398e6032451054698a1a134a628c3e118a1519e255850109a95196332865f18152c868b9920e88b34c042b681231ca205c40b78459004e2a24590546382e649caa30c3cf28bf19d426a545d89e2159a9b7c3f726dd516e1d68a2698031bf42058c00a8af17bc22d53eb8ae2048c1ba93eb1ca210f4a2b54598796060aa2bd16926011ea63d4877ea8ab445c25d8f08a41316bc3524835887e48223c9c8350f2546168c2885686af177c0288356a89f15fca2754538d5250dc0b88596a8a3208c417544f8b2a062aa26d0f905f2401a7cdcf9b1ff642f41738fa6a89750e42c584faa5774aec0b053cd8b8e170c22093cca893110425987b6a78f) (ReplayFast.packedGroup 6 0x45f41b5816700aa0aa49ac81770ea65604544945d8ea2257a919c5730de222943874e4fa486517226ec133275a022472784dd2465209e0d78c9689bb54b441384dca8a307741064e4f826615cc0b080f522f9209e3ad945d1c9e514465c44dd82661fa41b6841f22fa54b42b980c5235e0f440b685a3193e32046238ba90de24fec0c2857b0b3a49042b38c950d0a119426e95050f931f24413552d8266107c8d7873b08261d5c3a8952ca467325c0d78a2a8ec71d4464e4089811204cc8be80db24661d443b1958192b625743db476381121d5c3a887630e7604cc8d7952d275a104aa96c7e119394f5e0b69188a4e3166c091856d24e11d8e099917d01b21d8ca968763026645f406c80db2466107c3db81af11291d8e8d78403026645f406d9233129e25343db841e811302249eb8571026645f406c946501b648cc42e895f0f6e1d8a044d58127ae15c4099917d01b2519406d9233193e25343db816101121bc40138523229156069eb84690ae204cc8be80d928ca036c91985a32b021edc0b08089004e148c2b386f1035e28caac0c13322fa0364a96c1af11254f5e099917d01b251948d793d712be224c20381af129951968d78961112a101c0d7894ea7af04cc8be80db24661edca2893d6a8bb06bc5185451826645f40b685a30ae61bc49fd8185248215eca2e53d7a35e04cc8be80d9146606bc9eb8c9ea81712a4a2884dea47320a440e924c99b31bc49104cd78e1e1c4c91f836e99ab1bc49114cd38c7655e21e0c6f10781333e346873e9993181431e416f82de335a5a7c65109692b2e20991ae82df05bc3ad8cc882df05bc5658881034a2d3a4b6c56f0e2d25ae2f4870e910305bc565896b12da220466b875119b223eca9d87230e4a502c8a785650aa653ec0b680d501b245343528cbd8b5e180c375870e947b15bc8a44881880e22020b7ccbd169e05bc51e4cbd82662174440ccd90ea2335a22cc59d2a5905be4b5896d02de1164ac0416f99a605bc2cd8cd505422202642c1310fd1283691c8166910315cc1b58c0b19ae51943a88cd9094a1da465e86dd07661c7c39c8881106214b4294810f088a2834667416f990a05bc0c4818526020e9c1e483cd021e335465e8cd728ca1c7c36f8739110220c4296416f92d625b42c9859502de05c4544836b0ae65292ac0c96b12da1674a378cbd2afe2d3c1b585732b02164c2ca816f02e22a24a5255818ae60dac66a8c850a3606140878cd70dbe14b43a8882919b220e42d087690de2129caa294f50dd61b4c2cb557f8b3a05b49218184aafb11649f593fcaaf70fbc34687210e7d55e62b784a2aaef13ac35355758b3a4d32ab9c59d28da135aab8d2c725952c5e2b3848702cd2c1e4fb81a703562c1c8d78a8a96172c5c1f783f907ea2c2c3f38bb0962f2e945038bbf034e0f9c58b87e7176d55be0df81bb066955b6146873d174953a62ea94e8a66705e4393840d0741463e07993329ee703cc05c45a997f221b48c785a901fd3db62ad854f0ac61554302822f090e18f27b5c22d0c79078e855906705023d8a0e0c1c11f96080ca4741c183820824a474117822e078a70ace150d823da47b64e159ee63dac23b8e149ed3384c23b8f68a03f082423b901eaad722943654a5b8ea2296aab4c6f506ca15cc71f87130bce535a8b3c09122cd559e87789a0a46704d4919556585b643aaab1c52105a938a6117815e969701649ac4b318156038a1eec2651c5229921e9c3dd07a62d2c1ea8b3087a70f4c1ed8b32a337466c060532188ee4c829d9c5a1276555860b688eb11d245a2aafc13510e50f761eb83dca8e307cc0aa82c2a6e7028407782650bba4dca242c5af28e1016e242805b08e5314e62c8b3507d2314aaaec13702661042aadc6170e1d55661979557a9f24b9c3a255558ad6118215cc63d0dea0ae29ebc4330305478e099816727ae03d48f155538d7e2292aa8c1230305553e1ff840305ad539610281ff1f89513683281f920192106a7288412899553617d8fe8aa970b948635549aa920b7c17a8feaaa933fec17490bcaa8f088c8df515d820e451c1fe82d497e3101437e83bf22ba1d1a34ac69517e15516a7185e7275d54ce03f808d02aa3072a8dc57306da3a4a35ec6bd1149546601685d308ee149c22494970c3d0c9e0ab8326a7b305cc1c69184a54f087ca994a6984ea4b92193c03f045603d4a1942c7a8720c9c1634a67870a0b52532c5dd04ca4c5252ac13327b129261af86f5067128ee09b8338941f0ffc21c4139aa8a295409c84a5141d28b60ee906093db119c95348a3880e04cc8d5819f0ff21544a8c4139aa8a29545168a650272228c3aa8a6893b7546c0cf41398272551452a89db0fce06944f64a2d8272551452a8a2d0fce27b2516d54514aa04e437a835f034a276c09b950129c6492c312862d0dd61b5419d81f100b20b3250ec6f506be04dca8094e324960cf419c862503e2005c8d441398272551452a88a3141d04e609c89ed034a276a09cc139141f29a43a88a66827329245168a3b02da551452a82bb10ba101c09c94fb0dc248c40c483cd141e4da48478a1c86fb1c7c1d9837caa8b1d6c53351efa3de1732500c06503e1229621087232481228e45288a3279e4ebc2f38a011476308c2dd86ea9403299c500875914c9280618393cf275e179c2528a4906d6)) (q (ReplayFast.packedGroup 6 0x300c60480cd08ce138c987952b103d1c1618a870517ba2fbc0ee834520ad1c1618a816b025e15dc5ec8bf713da2fca2bbc2bb068a43021bdc75b089e1bc4aa283152a020dec92085950e464c04375437b8eb6113ca8e875916524f3c37895450fe210140b7812f094a304c0b58be707da0c54a8086850c060dec60f85cd186e194432380cd03261e5441192af1866069c50889ed1852167425cc50b09a90dee6098b2902d61c7c5f383ed0dba170437386a517f630ec0d383b10576146c508837b0fe61fd43f787050aee21e42948739088612e44038c328fe31bc4a9d925d0e8d0eae37888a526490c5618a836506be54421ccc59503350c56acb9581013a0e642b983150756113ca699581013a0e6418a95972b320eae2b992ab14124a3c2b992ab094a0d041d58aa3154229cc38f83e705760ec40ee87f0875715ac9558b270dbe15bc0d287f900e22c8a18ac56b0ade565cac0809d17d20c545f08be500e22f6436f87f88733568cacb86f12b020d043fd83ab17d22f9c5ed875b089e0dac2528a9d17ba569448992a90731244e34b8bd9153a244448986f10b4215fc2ca872308421c3c36e83c517ca460ca9647fb8b424d8ca1c86838b1a49021d5d5970de21fec1d5842b081a113c3ad81a916550eae3fd959707560dac21884072826560404e81dd0d062a8c0d28b1e8d074a3c3418a09a2a62a7a341c2bb0762410c16887670d061b547c58fc505fe41b21d5c7fb2b2e1bc42d09581013a113cac3875b181a30540ee8a0b0e821a6c34b836f079e0eac5048bfc9417113c3ad959728861c8c5054c0b835a2aa2505cc15181a113c1e783ab17fa0b4474a4a099b4a0aec64990432a66548a3fdd5a32b2e560404e953b19b24b9c504844f0eb6113c66c92c9079e1fec5fe4a0999b20dac5048c13154606ac1568a0a94133364964836b2b1e10dc504958d17da0ec482190c904fe4232504c3771542302c0d582ad14110dde0ee83e720720ddc830558d83ba5632ac7cc0d2b1e2ff2ad1c6ad2b0e113c21b95a2ab1f0774ac755a3ab46569e2ca857f0311569621a953aab471ab4ac3844f2b2e1bc4a1855a186464d8a593c1a5164d454e0d28b1a8ff3044c3788341034a14b4419877122a6053c0d6812b089e1fe41af8b1cab3f00fc094559d808e1172acbd5972702113aacdc15723c21282accc1ad089d2aae55587511551565e1b595970ea22aa40d5875114261d443aa82ad187d565e1b58aab18861d646209595835628561568a148fe305ac3f88312ab271b7c827419f82b6054c2b3419d833e06742b28595255156460f7935d03da16f4005813cab1f0aecac6c3e7208915068b78540ab17069459555898356284aac3c75b0eba30fa3fdcc0d182a0f6c1d587faab030da41b69511889e06b4a88552da52a48b29c0c75b2701544622794d38eb62aa2a4bc5e50d6e19eaa32c37f05a14f5632386bb23e14cbe32386bb0cf94cb62458f6a98cb31943ad8c7a973b2e8c3ad8b9c822f17fc10080530502045a901d14b2649176e10185ff08ee00c42ed95110bbe198c996403b8076480a989c0510bfe080c0f2523980ae0554049523383fa17fc029932e90e34c1c117849327c6026a406c21710e11de6406877900f1079e36281e6a42f17fc08b502d808240b2727d43b1d1e0612659c5c10bda0f3c375859b02e61d7a658c5610e1d32be38786f50dde0b4a656c61f256601e2654c21f25b9328610f871099271d1c21a82ae9457525c310452f899a4a4437594ff0a5e4b5a417c08b09b9209e9fe845c903715bc90b47c58ade1bd41b18e928ec74fec3a3473fa41e0612390d23924f515c68ef85668a8b1bd42b98e3f23f21c4a2a1c35d0dfa0cf226ec57327a912fe40f86230a590c6609990ee81131c844138e4f09ba048c0878089026645f40b685a306324f7c42e896112be32cc6508543248632dc65c836b0c6a0aa404187910e2251ec07185570dde1b74a7b80a901561bac29685970bda20bc2ce818104fa206c6548bff095212fa18cc4dd02460c6464c875b19610c6618c854509ba25344a79243145115163ad8a3109ba04cc3ce81772b01150e26e896112be490c5194319835e0c64342872101d651944138e4f09ba048c087813322fa03142d18c9f129a324c2b88c470d16326c91986dd0a5a20a440e86f1248215fc2c685910e46159c37584650bda17cc26f84d70952325218cc319035e311a18cc1af104e1c8472784dd021e04cc8be80c5235e0f4464f8c9322aa32042b886f12a362ea40ee95050f821f1c3e186230ede1e3c29684e30dba15142a1871306820c62390c7570ec61d448d793df0fce1cec413813322fa03141e88c8f196e3134643872105521a343768bad0f8a1cfa4a9c7511461209e0448827195e1d446564827811213744aa8953248628ac41391ae9c9f137404491af1c9e25544a9924314564c4c6578827880e209a9eac36d02cd4c4e23a873b2a59393e23a84dd0246043c099917d018a46bc1e8952d080e0ef48aa87670ae643bc727875b0eb2253464c8c891902311c64d94df175207745f186dd18a214b441487bf103a0a4c9ea9313046a3254253844f0b3a534a5f1c6f117c5393e23a952d026646bc20390ef09ba32744ad8e4eaa5b54b4ac2d583193a1d5c65c55838ea21d6c64f552d8ae632dc26e811b0266) (ReplayFast.packedGroup 6 0x228254ec1a5034e23243a988a0951716342c385668193032463a4a739d823b6c12c8f00948309d48b7466f8ce619ba50ed09f06f2430a50ac26d056100ee2e984770075284e2fa94d694230894a1149cf8cfe191c33d85af0bde201c3524939808a0752180c9390602101c638875912730c0463d84070eaa31fa49bc2772a8d2466a11870e91ff119c22284a928f2388c26f48fd91fa2a2c0368b9e91fb01ac0378ab086030c0447e83ff18b90c06180843306d61d9447e840312323154154836b05461d942b9813302ce00fc5928ba3189a5424002430191fa2ad418088fd0356288247ec301080e23f43a88a2291fb1d4415483ff0806101c62b8c5f174a23fc63c88fd0eca022408782bb068a0ec436f929a91fb101c47e48ff880e49c447ec1ab156d1f4e0d58a1686031f4c15382a106011f4e201840718ae1d4462a478d82665032335c16d24e50c061ff80050cd60c040df81b911fa24dc3c6950912651e360dc81bf08624b8c499466b800a16d400988ff03aa10cc1ff8939004a171caa7950912690c061808133139d0c060b683ff07a200143c68a110dda19ac8a68c5d156a31345d18c77075e0aec1a3812d0386044c3e983008cd71e341ff8c5d08662c943c6816d000a19ac5098ab5189a2e8c63b83af0386044c7be4a1382da19ac592878d060e0ffc00292870ece092462682bb1db128462038c7e8f1b10cc0b683ff080e00143358a110ea231e455b8c4f02261b7c1a3878c94231d4462f4a0b94163e9c0a68e20941705240a38e6e941349dc12685c105a50dde1bb958c88a3128c24f8451106921de43b887d01250c5e37a863706c61c5a096c12d05760c5a4f6c12323a527961ae8bde939f490c9d6492f808e290247cc56b11f124b620793a0925715443a2479382d61e4c0c94929a5ae4a4203ec44508ce01f2493cc1b1e2d24668ae92790dde54020b4c1690749245e121833a922302aca2248a3a0be3f0c1749040911f3f0c173904090bf04dc19d83fd0485203e0ee834525f63f0c820843305c24142047c13726ae059a002c08f2702113c451891110be310c48b891900090c5609a8166800b001418a82ad0d92538c2b28a13229616b49ac8055034e45f45954005800a223a3dfc6f30c4a1c5a002cc2b013a24ac4968573062a01bc00295010e2249a45c985610dde185c3168c0d0b9a484461c8d49101e1efc5f4802983ba0fd434680cb052d001604e8c2b00de03ac04e8573062a2fa449386250e021b1435f8929000a4d5c4978c0d03ba0fd482b907f21023f2c6d48dab20e20d142ee955f0866025c8328029235924be09b950f0679001618a8e39000a39cc16d8bfc92534dfc019492797d202742b9831529c638fc2b285570aba3034a1c81dd20fa415c1038fcb25264eb248cc917013a217c04789112702113c4518573062a1e4431a926d0ac21bcc6068919093624845f481ef03ba41f47e5820720ad246642f808f062a24443c88475185a30e49c0844f24da303431a87110de6159448b809d1886228c9d68083252607cc3608be903ba1a347e8905d040e421248bc08f2702113c1548910922b15948a8809123c245aa489c59f0acd217e047875110be2cb44889381089e069c50a485f811e1d44497893112224e0422788a30ae60c549ef8133182e4eb40b38beb007e217c60782a9013a4d540ee89152a021bbc9788912922b305c1218913aa1a2ffa451c08f1146244648887510eb23102488cc430eaa30fa451c08f15564e042279595011e4e0455588a3089d236e09694ae91471d44488488f855a284a3e9c7d30fbd1fce0508f728aef0b5419c437b87fa10e2047c37b11b6023c2279587125624b4aa9837b11b6023c22786f1062a4c94605408f925624b418a86f1011e2cac20392ab24b61da2292c5e70fe1023e3f9888f1426129460a86f1125624b42928315034a2aa49d79545264a1fc42028bfd0dd63034a8985bb0b821b4c92086a5011e0a9c31e408f8a0a023c2bb809c911f223c495892d062a228c0d58aa88fe71fcc5548911855a56223f9c7f3275d223e0d38b2a8fe71494495892d062a1bc42528791182a2fa461587f3181a0f9c44786eb0b761704369952f2552490461c8b2b0d0a04bca48488f8de20c5431695450e2e2aa4955958a8fe71294356841d125624b4202888f143a18b455481a50fe5236e1bd8c3d125624b418a86f10ad60e5c37387170dd21fc42109587089e101c595856b0b3624ac49681a51552048c9d6815f026a21f458248d9806253a2459c4070871223e20293a10d2e308a1bdc37b062a1bc43ac875b089e223c3f988b32552101ca9d86bf0c06249c494882d0bce4aac3b448b391b2236caa98b288fe71fcc22786f1062a1c5c9558b29055a27923f9c44f0de20c5453987f3116a22ccaa98aa6911f0dec0d2875b089e1d6455382ad139d208e00d802502864ffa3fcc6df022648b41a392948fe74aac38b47958ad61c5a382c6f10ade347438b44e3a9ca39221bdc75b089e1d6425284e306f6249c48894df013a008c0dd81bf062a2fc448a8919273e245a271c75b089e547446d81a70ea6223a1bdc6f1062a540436e875b089e5514a8e8573279e12943f8840506f60f44a6f83ab0f22108435e809d0ff645bc342869b0dce1b542718b1d163e15dc58d44e3862a1c145f68bdb180e))) (q (q (ReplayFast.packedGroup 6 0x10142bb42d78042006c07185c30b7a0aa428b86a51e963d041418f708287038429e88810de222540a185530e2e170c2de82d70c6e1a9216bc5bd0b6a1afc31e4143825a038400d853d0de216841b885c70a3e00942de835f06d254dc16b8143080e06ac45888bf11760aecac688b6910314f437885a101c215bc9ff8881112b009400d94950e96101c0a148818a7a1bc42d0856f27fe04b4075888125a922262b783691d2522062b7843d002610fc3c8863506d248e42504839835623123edc7e7110114f6070812d0a7a1d44070812d0356234229ec1ab11a9137e2e185bd055a1a92096c4df025a14f445680e11116008400d81a5111a101c07194fa8a7b137c09680e10a7a23543ed82a11392170c2da893122621a044d8866506e2171c01282d512c220e44ba87e7034a23da41cc3470576430a3edc3710026171c01285b506be0da416b8975121e47144b087db126210dca8447db91aa004c012941b079a1a440d2816d11ed14f6150853d01c20ab43ed482391424b7c16f82e91ef51f6e2e185b50d021bc42d0843d0026171c01285cb0b7a1a9449194950e96101c411856b0ade04a437585111f724eac4dd453da23e4b5492091310b2a0f3493944df825a220c2e185c70b9616f42da889f134225a444180e1118a4e9c441899d131a093c41c898901c223141b885c3004216f400d915502da259c444893d04a207d426f8665054a113a26fc98d087a14f426f89948a7b1c7c21e856b135a166c29e894f0dba043c1d882bb068e0c0c3ed87389113220c4b38371004a171c16b899d131a170c2da89990cf2144432f90e30576253a41cc8830b86171c2e585bd0b6a23bc14cd3ab133104b6441812d0ea22672096c12d1122170c2e385cb0b7a16d415693ab128104b639d80e1049e170c2de868d0d5620e40968899116a031414c835f12490a6634683ef06e2171c01282d7117e1bb4abd8889171222542e183710042094414c909503ba0c2c4588369214122d62e18371004209442e3802526060b5c45f8895212a0aec45d48998b7a170c355837100420944070824f003622bc07480cd1e9a225611a82a1116904b6127812d034a217e3a8885e825b1f9c1f788950dda55ec443878f025a1d444ae48958ea225c241cc8951072223244ac0e1128d20e63f380e111160fbc12788990dda55ec443878f025a2252343cf531eba0c2c7a242fda7863b92070c68706d60dc401285c701c20c1c16b88390ae610f400985c30b6a394417e83cd0f121bac9d7872d119225544c893d311c125562ae8712919304cc4aa42fd8d0e20e407088c913660bf41b58371004a171c18382d7153a0544114895511c20aec50f4a9d8b8616f4343883901c226cc1b58371004a171c18382d70ae616d429a88e10576531450fd0c7136e5534aa449b7a18e0bc4aa449b3887a3a6a17ec43d1ca20dac2e385730b6a10a40af82290dd60dc401285c7060e0b5c17e88e1912a069c47048c991921a1a4c8c4410a3e07ae0bf81ea92ab008400d897a919310f4728836b0b8e16d443fc6eb0e211a1e41c8883113e069c47589551339038641c85731106038444f896710fe069c47540e1907215cc1b8824f0b86147c21f80210b7a006c4c889b311924ecc9da86f510fe492c07082510d5626d428b8686936b024431d92f48d0f37e46b48dbb0d0e0a2450f48c986d6093c00985c3004a00842de801b11320aa40b781a711ca547409983010d42459c0718687119126ce1b888391366226400980250042006c4da499190720dc44c849b5834e46bc47249b386d6171c01281370dea15da4c8c013004a008400d89911132069c54f88e493230dac2e380250b7a006c09b86f503e24fca41cc883049e1d4c41c485f80260094010801b27d9023e1b585730dea107c047885f24d120e64ce85c30b8e172c2de85b5107226344b4d3ab290d255609987512acd20e6254843d0b86171c2e585bd0b6a39444ca87512756559c4cc8133277e23ac4c4851b088a20e440bc817105212f43988528910725543ad81a911e91f6e3ed888292ab1d6c0d68955063223424aac7570b4606b420e837111aa4ed456544df8952119c22288130d0a49042bf91a5103e137c144828f2075204e2228721249a051c40948ef8a1e49aa464c51723f5093e47788c9049e06b44c8490582e61052477c24f132224144db90ef026623ba482c24f0eae2642477c1a911dd228696f93c905ba0b9c803424f920a25a41278955298e1d4c3f388a092ab24144b48955083e2322114c2292a2d25562da85c7049e1bac4d98955136a1b7c0098113153a3e14a0d8788914322844774a9d920a25a41af824f136625544da86df0b6a171c37581131f5e0094176928d1f660f2416a490592aa093c4d980130b8e00942de85b500360c1c54e88c90252044c1a389b50dd61b7c9168faf10660da43b8890503e6471491b8f9303f63e1254ec02100361d4c54e88ef153f04cc4bdc0e322f924962de801b0dea04fc201833d054e07c2127c43d1ca2093c464859b034a1f34477487f8dea2a7a127c56b049e25a437a8a9f153a23ba127c24f079225ea127c955057610f44da871f06e200942e3830705a60e9c00985c3004216d41e68e510b3626b4492824f0f1223249dc86dd068e043c18190930faa196c43f4a9f8b4604fc9ff48a1834e) (ReplayFast.packedGroup 6 0xfc094814506b1271629085232745169605281e11b6e00f43d0877703f2169469f41cb8b1614742bd81ca83c31e843bb8d5503c21e8c3ff81f90a3a36e44e28d3f260e12348f98dbd247613242ff8dc5065a36fa4e2c03503f21696028918e83c3010c0238d3f1ade014407989c48397491c22e41c588ea187a052c0a50b9e1784a7a8dc4800307e40ed83410aae156419e81df00021e9c3cd81cb0bc617742eb8db71b7e36f46aa81c504a61b1433f84c91b71072e00087a70f36155c1a0855903b60cf40ef80a5aa6200d46aa40018aae0d042ac81db067a077c6da830d03f2147405287cb0f3200048d981e51b7a1694a98803d005e36dc9838d3e800307e428e800100a254c40e58d3f0bc636f49838db683bf0b6ca5e8dae814b36d40528dc3061a07e42c7858d0b1615ec0ef81e113c60a2c69f8d6701ea22645c18db883bf36d41868557068215640ed833d03f2163c2c6858b0af616ac5088daf036e475400381df07de0fb43a3889916a528462ab83410ab2076c19e94bc941f152ca1549c583f600bc179814b26f654c24ddc77d017526d617a956493671b8c38a49b1897637ba4d0c5ed29e926762d785b10d45265628e941e92d7006c01080de9083167492347438ac21d0c27944ed8b3e155427685968a8f21044b585471efa0bd47d9498d99fa1114687497f92fe5524863497faa96287a026c6a3066201324b5c8410a8e0bb41788f848c03191414186008dc71bd437884188c031804371823e927b0e549e04387842a0e1a46ecf0f2026099489748b798e6031ca4c489188b630644b5478d912225fc49e8025035a06a445b878d11b925fe4bf88dd112206943a988b692ff224401280d9060253ea448c89112fe06ac0d388b711ba261618091ae92ff22440d7893c889311dc22449798d824ac24bac3d318a5181e01a937288cf119c303497180564d3a0cec4070339150e09b854292d31bf4aac49618792283a4aec6f12a89239629188e491c30084470494f84e247424a0c647292d1a5618d9464896312c434a4935808253f210dc21b270924c69e3802489df162c2774925808228421cec2730739195e057865688af166422b4923a7760092487d3bd004923d68ce85b906c123c60128b8e83b355bc0ec48ed8ca6514a429c50f10a5239e91a949491cb15649fa48e1803e470246bc59928d523561f2936e918f28bc0d381ab168a022455f48c1a79e24d449988c12aa6312a460c759189922fe93e81f500c6468210ec609043a4d5a45dc6f30c124c9245ac5af0b761bcc31587958f2a1baa164c729059101e60a58078870f01649a0410b870e042c8d448ada002080c7e1489b861e3fa244cc5a30b2e15640cd48958c9a00e243dc5c10b621baa09ec1bd001a0084054813c90330f349b4881890bf177498f4819886653ea408ca070ea22812350c36b0ae614d2317c5990c5d14f6a76818289bf147c9e6424f9022159443d40e1816a3c52012c53d004a093c07084df19aa22d226fc0e10b86171c2e585bd0b6a137c66a93ab1389137e66a84bd855a2682070c0e1130a12f44bc840709be54ea25ec319035a2302127c53d0ea2171c2e585b50b8616f49d5873b11620ab44e04025913214f425e8025118e06a44cc81a50ea62332012c0e111ce23c440c88f1049e23ac012868b11b9009696a80250026006c01086a111ca23c42e185bd0b6a19e445688dd03ea45048438511035a077445789b511ad1a862e185bd11e20384473885f11d6226c35085a11129226e600889a912b4ed40d688ae90bf23c407088e71033129444d44bd81c2226429e84bd112a232442f88b1034a20643a988d4903306943a8875311a112f60708895097a22ec252885e897b12f40d488bf131912f6477824f09521a1421e81a5035222fc4c488c5249a394440f89952736206431184bd0a521cc44ce48bf8b8616f425286aa912b239c0d281a9117e230229ec0e10a7a225447088ed094a069c45548ed834e217a464c6f10ec122b6476865f11e922ae0d788ea91371d5447b48958a7a0384010801b113624940d581af112a2312450c56f0941226e29e889b01c22324491489b8042006c498453d81c2226c29e84a5115a1d44455453d913e038444d853d05ad226644c88a1115622844a0890f05ae227a487c8a1121e12943a888ac9283243c450853d8042006c44a8021003614f4498889e9133243c45080210036069c0d581af113222bc462893187fe038c95e4899921e2284010801b113222544754899921e22649ef885f90be23da492c1af12f1243e45080e11136243c491c1ab1181243e070889b119223860d388e69143447c07088a112fe231e2e385cb0b6a170c2de93aa917f1d4c4bc48bb91ea1d6c47548b1916222d63ab875b139122c64ce8751134122862e185b5223e4f44aba867a91331c9c2d084410a3e05cc612489581c62952441c40723552206094818290730d745f8453d835a13860d7888a85af06a40d7888c828705ac90c412d81961382070c88301c204b441c824f025a03ac0708371087a004c2e180210b7a006c44080951132231c0a188b100de094407181f1116e032c7098e0f1c1a145c14186c91c29050e44c8143025a03ac070801b1102093c29e83710b8600842de8251116e225406581f505ad22660d5812c912b0da437885c7004a)) (q (ReplayFast.packedGroup 6 0x1c8c39386fd0276525430781f1002e05042bb47cb8a8e50ec4bf47ab9d0a1cc4740479f8eb205ba374c7230e4a1fdc961451fa8f6147a1acc3591c911b0e2b586c30dd21c3a1dfc405077e52523c5c3e7217e10dc86447738aa617845ca47378e4654ec9e7895d26ed1b0e2f485e70a75150e1798fec877f0d742a18839077e041c1c3815e8287050c5b346078ac21d2a2f1c00f012d17862f387168b5717d441643738b4234cc9da837286b30d6483345279512058228fc91f0bea53fa26cc04503ad0eb6140828920d50dce39187250b1a168409b83650ae638fc38283ab247e18142a2435984123f12178c5232ac50b064d88df4842312348f941df83e2005435441db8a42147c92c41cda43a4daa0e2c5fb0389052e1089356805b15642a58166800f089c0eb4001800235e42908523039a34fc01682751aaa36cc003820f043e0a746d08db102960b544728daf05b20c2c0798a248297073469f80011af2001c1078da100a2088c6de802d03ee355401582771b7e09d42c7858d0a42147429183a301e60b4c18391b30f4e1eac402877729d601dc6db84750ed5001e0008d79005a09d42c7858d0a42148c003814b05aa0b4c18d83a0829700046bc802d04ea36cc6d7814b0b1a163c1d1800704ee36fc6aa858b0af6247c6db84d70976322c0ed8373192a10d46da41db8af6162c48f84d7075a329a0a5c0011af20b8c1728d6f28f63712003c007000235e4016827500f3163c2bd947b031500b60008d79029645bc0e68d3f000235e40a592931ade00b40fb820f043e088c6d08db11b7a01442ff81db1b6e11dc03c877317f20794183830b03a236ba0edc00122e235e20a5c0011af2155c2a58dc50296076c10f82230e29076e000947d1af1052e0008d790b1e15ec0a58db103b636f42f592a70315076e6b780011af2052c6d8821f124236dc29381cd0ab2152c0b085550a96073430b84a11a7e36dc23b851d028e2baa0a5c1cd1a7e35bc01680011af214742ac854b0682052c0b281db03ee083c1118da11b7a01442ff85d32a3236dc3b584751959076e0e68d3f029600046bc851d124236dc2938a9503fe082c6d08ded1b7907360008d7925ca00046bc822103be51ec6e281cd1b62162c28e857b04ea09dc6d98dbf05e21cdc0ed8dbf1aaa162c2bd8db709ae12ec65341df800235e42c7857b03be07340008d790aae152c816937f03c317d438a41cd800235e497280011af207342c7857b03bf09d40c541dba47a1dac24684d4839b010428e852302ae04a20dbc0432909013e2eb81fd0bfe1872000c0011b62013c0ed8072809f013c6dc4191a4d24e0a027c0011b62013c1168d3f0b1e16342ab86c9032203e43c0920b1b4236d40fd82b7086e1d1c1d08b0b160d06460ef8d3f036e00046d8858f0b1a155c2ac8d67039a10d415081991b6a1d1c07881910eaa27ca0e6c04f0d9200046d8822d056e34fc6b3804f0d9200046d8822d005e06dc12980eb1aaa02840f081fb1b4218249c1831d1b5e0b041ac81cd0b9e178c9968db686b300046d882e90e123712160c0a12691078669f802f036e094c0f041df809e1b240008db1045a34fc01781b704a6163c2ac81df1ace0b0407582a11aaa066405083591b4207ec0f0d34903c10d662c7858d2706086c18e8db5074a06445b28b5707aa2cda160cd671a7e00046d8858f0ab20b0421a81991b6a03c40c889ee858300046d884d9009d077e02786c9000236c41168d3f0b1e16342c5857b01f21e049058da11b6a07ec5d0828d11322e0c6e1404f9b7a013c0ef8d3e809f34fc017820903c21e843bb91bd036e094c0008db11b720b046e1835900ee013c0288d671b42084c99443598d8211d46aa8359096e02f40508d670b4b03e493243599a7e11dc6db84750a3a567403942c19a7e00bc2eb820903c21e8c3ff8db90bfa0d641608dbf0d5e186a1acc5fd0d6618721aac5e50d8618f2160c51d08ea11dc6db84c928ad07860db8253000236c48a285e10bae37143848dbc83bf03cc6aa41158c0604520edc51d0a46055cacf41b783b606dc0ef81e10dba152c2ab870f17261b143168dbf0e621afc32c94d1133507860ed81b70dba00046d885570a9607820efc1b7000236c42ab81db0dba152c0ef81e1856208b438741df836e16342ab87450dba152c35f870e83b706dc0008db10b1e16342c585570af610d421b8db50e8e0e8444c8db30e660bec5a38cb907e2323a0dbcdc5134200146df82651aa90456290851f0bca4952052c6bb0c8e1a92039c58f0af6061201ec5f329e900060008341000f155c2a587128003355401a8007000236844d08dbf0bba181c1328d67039a1e8490d878129ea36f42d785f3233a36dc10a94eb1a7d001e29082ed05e60bd416d8db31ade37146d789c5287636d44d08dbf1aaa09941e583c90846113a000c34103b6000400382ed05b6077c4728db306fe36ba003c1f90a3a02943d08777000e178c2f085d71b6e37146de93071aaa34fc01a805101e601dc0398475029631446b740079aaa07e400080a50f322fe43e581e11b6e00f42d2879f0f161fac00383a70203163c2bd8188800f076c1a085570ab236cc4e2833b1b5e0c2c08085ab03ca001c1608371036e35bc0a48114836f1474291803f025205140448355083a1042080c30b0a3a148c0db81011ade) (q (ReplayFast.packedGroup 6 0x2dbc0d48d01134e129467649a78f162dbc0d48d0116f22bcc9e789a9134e25743f8840519a231ac9d78d2306e2069c09c82a1186208d465195130dd60aec2e087591cce348435e909096f31e2c0d28b6e8f172e3c68087e719a22e3c68084072a3a2bcc6918b7919da328c964834707620aec3c58c6a971f26a44d381ad035e2bcc09c813323ea15cc92180f502c12de65bc83bd15e52de625281ad1a012db65b68b79201e099c7654b7984c609947854b6d9e3240ac130912896d707f4723468b96d634bc3458c7e96d71a249b24b3180c215542cb84ed16610d261a48ab8966f00fc07e4b2d84be39da547cb2d06a20d0c5474b2d97660d1c549488f911e3e22595d4b715cd29ce3a88bca91a73ea47fe82e7217d13de15680d909ee0aac35f917d0aa6159409f81330e311916322909f14e6095c80144f9835a234a27bc0d90a0e13dc27c859329dd2ca62c083a282bb0574a994b279ad635f41758d9c964735fc6b682eb1b3d2c7e23b80510bfe4ad2585c44116152c762be858101612c6e21f844109e6009258bc54f19612c5699b865709e906de0db849a961710fc5858024962716ec37f94069617141c27a4b098492399c00a801d0b7217040f882d5066923064608aac949315cc9348137083e090c5244b07960e051c0a48e56960f386c0a68f94960b09249b480ad033124a6020937f25221c4235bce67049216c4404453b925214ea19ec6f5172a0cf229bc6470d6e14da574c75502dd073605181cd14c92ac66c08d9d05e22a8616f8d7c8a872a842a18f9e95430b6c16e8f7e953f2e5452449f980822c9204ec6a1013925b6378896c925724aca1c46cf8eb252ca350c29b05421a8415186cf14051a860d3829b0d420a8c589875916291d3e57489f881b7036c8b146a19562101c15082a305362a7c3a78ab108060ffc2198aa124e204cc8be816d0b460a8414d89bb275a1a842b9812100aa025c0c4857b160e25fc58286d1162e4c92583d47b04521c42582c97f0dd616c42f6951f04f91d3e14d82a317562ac42038baf0e9e2eb257dc5bb23ad1dee1cd877b07412bb60f781f10dfa5372575c045287616cc8e24ae9834e2c22558caa1079a10e20a0c14123712aae378874695532aa45cc8b9b07d62e92554caa907de0f9c5db4aa997620fd45df4aa1886a2a848d782a105460a6c5548a9f953e2aac3aa8a9a955706ac4084aa9954210dc553d2310f992a8e3ac8bd695430a8414d836b26552a7e54b81ab14052a76042815e952b16443a084fa93b704cc4ed91aa94ab166460849bb85a2544c4dcc6d72a010d9e06a816d2299021e1b3808702bd26ae0998160934b1c9c1d241e79b2a06ac0f349758aca154407d816687a70f4c4ba89a507ce0fcc5aa49a5a9522d324d1c9a3134a3f6c12f8ec4934b099412c8ede93473c4c80d825721651916539825f04ca3f5a1abc56f0de2456a13dc369247e1c420f3cd95035a06944f540f780aa13ac07b807483971abc9af40758152038a039c36f0f2100062b3858b0a3a15ec07c80f5152a079c03a80011a9e48f432284d4800300040e5804700e5072e2c7857b13460612000c0f51a6e03e42bd858b02c2059c02381cb04f6128c26a8781045a4c6c6a9800103f60d5c04e82551ab210dc15843578b1e15ec4d2407583ce159c2bd80f901ea163c2c5851d06ae12dc26a931b000219140398047039611d425189a3028a01d44d2c279031101d63c080f501d601d469c8257000901d6051802b00ea26ec3ba4075805601d4028800504ae35d24d1c51d2995191613b876b1242088c251449d8bae08248a2435783ce159c2bd80f901ea163c917827b8a3a4fc40e5423f8c8a0a0c11f41e7952a03d407c80eb0ace162c2bd849d09a22a846f78d4704f60a9c15081e71be611dc1ab82c1153e37d21abd31b00020f748ce8da904060d5c04e8df704ae4cbc2f88d9087bb16bc9bc435784060a0c1ab41e7854203e46f7803701ea351c2c5857b09a212741ee82c10bca079c9978df687bb03e43c08da9054e03d46a3858b1516268c3aa83dd09e637dc3a28d1f0d1631ba4d1cd1918da2f4403881dd03fe2bd40b7835d1bb509ee07a80f90ace351c6f793ff152a2a842c5857b09a2127413d89a308ee37cc4d28d03135606b40d48af5153a2dc24d2c0f501f2351c3c08da91bde00dc2c5857b09a212741ee8df703ce1ac46fa41e78f0236a498d8001089e364413b88990b72079a227c0a303f6095c30043dd81d6180c44c8d9103f60f746fa85e5265e0a7431e427b81ea03e42b38def27fe2a54550849d0a3a0b044d2931b000203e43ae858f0af606240c2827904f6295422749a5937211144d28cfb035a06a45768a9d16d926e668689b9035a06a457d8a9d16f12a8607c8d60953f346461386611a352a562b380f91ac2159c54a82ab054a00142bd80f90b1e37d41328d9128fa06124d1ccf9134606b40d48ae916d62a769218160952b03e42bd82ab054a163c98d8001152a17c40ea804503092a566b0800514ab095c6c84a1f854a0012508c5a10b3e1a9a1abc02b06ad278ea7a870e938b17a423f95550acd1b6e0de94e70db526c62b5856691cb51ec0c148998bd6088c31e483980ba47323fbc56f09391faea6d875b0eba31ea2bbd0b71e2a095c813427b8be209ec266434d955a2e5c1a68c448283) (ReplayFast.packedGroup 6 0x6f458d88a5017e18b4a2a8ced0b36116a7bdd38326a2002c00a94f1017e18b431a845f28a93dce03a80df09e6158c3f04f678c6e0aba1d6c3ad20d640dc1448f3c9ebb4494854828905063d843c09064875b3d741d682831ecd3d76857828f1e913d5e892828f1ec13d3634e8c1f275626627a2cc271a053c666138d031a0b1d646824f178b3a4f2c7234cfb814203b467d4c6597a631940ee816e8133005400680989dcb12ec76a4ed98dce0e5a236c46d03e13a6e4ca846097a32f445b24cbd8b76182c65e4e478b3a12ac34f8c1f105a14847234e958afe5002749c5bb197939ce6198a569c8f23b43a34e2384a6399a710d0cb201a0b9c7d84da5933a369270dc8e1257e094270ac16d03cd384e45a87109447288c3a88a209c1f1d6c51849e18ade37dc0248e0e927b27843a889de91db24f44764e0f8ade54a40208df69c1b443c88984bb1e0937e667f84451a21342e68587511a1115c62d185709bef508c5c94df5a3be45f252dca5b14b137ce30586aa9bdf0054126411992d204626f6c0e524464cc26edc6530c1e1aaa6e2c6d3072a32a26d5cd070ea2503a683c1ab16012f4e5e3875b17a526664cc89c18eb62702061c865067502fe6d58d06800702fc00180c29b8712e46284dbf8dea0dba6decdbb248129b633580e494d729b43a88a6a9b7716549394db98e4e1c9441692c303d2104263dc91f2ae531c66388c7a9b6f45cc0494d759aea2f4a03bc02b00ed36d630a92569b6747843874db1893a36bead39240982b3b5460a90689b571d6c3ab8d2a9a0f34143a88d069b5313640c14da5a87e060a5e6cbcd270607c41fe8065065613ea6d0c49d289e49026cace051d0212ec73d4d918e22490437887230f2935f62a7870e95372a6c0368751179d2a6e3a88a9a9af34d6c6334d758ea22f526b7c17322f135a645288109acf10245c64d558f6e024a6a9d0631c92123441392249a93167442b4d478c8e1aec137880129021c9c4ce867a9a7f124c269409d845a027415b47a9805603b43d44d39927e02b49394d319a624a5c98a4d378b3a0cda698c035240d34be1b5809a9a4b094c4a047a9a67a1ea405d4d2384a62c92515ca2b11b1299636484991a01013e0fe804f25822992690c25322e1347e2f882772059111e01b919b088d346e0ea8d19808a060a2bec57d28d934567d2809a9a0303ec28c4cfb8ba212ec9904cf984a619fa676c5e92316062a668d47d0305332634d88c898c755a45ff4a458caa547a4fdca4500e227ea50dc9d915b601bc54949f7943601c44fb4a539992318c06380cd14a533264f58b6101962cd2658c1130a5909061208596995b15cc5d84baf8de2549c5d743218b660c82654c6550e59329e9b88b5e99473bdc7fd82572131324e77b8ffb04ca43d2645c68d192d31e64fc8b25008a057a2a2c8bb0a892bd663c8aff0cca2bd263cc6610cc62bda63bcc770cc2198c6824c779a2619946814c7599f611146814c73a0263c3c12b90ae97830dac09b86f513ca55a49a98e3e8193031c0644a51978227f40388a50978301b40358bc090eb140c43a91ec9617009406c8b0b126131b60ee831298d70f8c1ec8b32989f01b40378a9a97ef01b40378a90936f19d462741cb8ba2072a0e6c259039911262ea844892f303e44bc4895868226da24ecbf71a2905e63938178805f00bc24e47738aca1dca139c2731129315e13b8ca891c3005447044b18a0612c2277c58509dd2e0e07c8b82816700ac0594c5582b6566a629cb1b2ad5313e2bf9398988b0f2c9ec452f8bea14ba621c1bb2b2120d62eb9232838301a40e0405b8c1a016a251c835094521d62b086f9242505f60be84af10e91bde37b94769883472c29349a98a1a46da37fc59f0dfe522a274c4e90acd149e09981770a4d10fe21f8441135130fe87b909905123d5a61ed17702d2173261dd1011ffa0ba485f4c398eae1d6c5c04c3788d21fda43bc51d10ed30ce3ae875b14d530c634d9240985b147422b8599185745dc8f74c298dea15ac28e8339067e0d8c1634c278eba1d6c69342fd85fa0012612c75f0cf5308e2a98198983b0234287957898370ceca7a8a00982f1bcc377866e95e7158431b8af31229305625d906280f71884959807a9827448480681fd20c9303e2a985650e1d3036287849a981718d42b7888498131d5c3ad8cda980f1d6c5814c039662159a51dc6f51475300600a81f497ff280419d4bfd826a01fc0b34a018ace0b0c5004bfb8e2647e438b4bf78eba1d6c9ba4bf3849a00340ea4b9997320b525f8c27310010e662a88553073105e6206817907492fbe00b813118390e661cc8746911706b44454bdb8b762f6a1b9c37324812fb6416924097d7163c0cc4be985764a6a5f3c4bb21b92f9683386b520d12f86a1c905297bf17a423f8cc897bb15bc3874bdb8b821a925ecc75d0eb62bfa5e8c75d0eb62df25dfc75d0eb633ca5dbc75d02dd11ae23586aa97631bc45d7c10526152eae9f48514873f16442c9839e974b1c4437786ea8df7180c38b46e98dd21bea5cfd4f9248105061af8405054e05025cdc3650dea54025ccc01703e12e5e2bf859109a12e3e04692d096f338fc31b836b0ae61efc0478a4896df19b4aa04af38a12024466941e18bd607824d4c4fb0049269e698875b0eb234323c5c78b1a4a1d44691478b8f16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x350e15782532242403483286551e11350635f86c11825118e17e86530d7e1ab41ac8463053e08c400292e7266e195c1268d4b16da3d9c58f8173001a00745eb8053242e0a2c7068395132a0db444044638d7e0d6417e865314e61bc434d846306c20a946f644638d821afc3568c6f04a6118a637c3592242403483286550bfe401c7024bd78ba2175c8084a9ba24240341048e7c94e72f5c3ad8a7293c324d47f582dd1ef924d616d82f31f3924667ec8fc505023cb2333c6671f1122961488285215d21fe43f900f1c66082c7fd487f90fe08141038e7e90ff43cc1048e6e90d344ac85582891ec520d66ca94e5135d199e10081fd1ff5052e07780f31c2102de05b814b05520a8c66845ab9e1e3b741448ea0892f07bc0f685af001607520a5c0b70296088c10f829f08db1c449498182885f3c3c76a82831db9052e05b85ab04d60a946d78d7902961b2424b414b923e35e405f86cb0cce10bc6bc814b1f6620d44088bd71f7215bca94846d0941052e020814b00b24c8c6fb48359af23ecc41a8e3f0dea3f442b795291b5a246241ac1ed03de002c4f08fe8885f02fc9ae919d1c7e278449a8869085d199e1d6818328f61c44a1f83270bee3654788837510222f5c07987311e190dd67d483751dca41a2310d455224516ae66880b6892f3d7436543759f523654101912909763c2a06ec6f124821c4440a86150b5502de35688a50d960bf405b8253054a0a8c14f8daf01ba21fc310935526ae016471f85af0b76026c049849706ea40e2310cd79017e199c4088bd70c4239fca518f628c4320d43108f2d01da38ca310c5d7262a1e8c3ff861b0c4217f423a8fb91d05199e333912b1bc637848078e7f1ec6081414890f322220c8ca1c8a938ae60dba333c83511ea199c10482071a8635046ca8e6f064607b40f783292872002c03186f3136215bc22e46679b0e361480890131e5a38cc05080ed041600ac05c8ffb0f060c8c3b694390cce1c2c7d748f591ea08247418e11052239e247ad0131e5a0a4480448359e1e3b0c41a8e0490ff02fc9ae805f233a4c9c71f86f500ea16bc83885030136116c217cd951fa2204454d8bd681bb35e405f80dd085e419c8348ed520d63f1425d85fd200e418c724848d0086209c04d442f8ba610ba06ec0bf01ba419c8348ed520d63f1425d85fd200e418c72480431aa5037617e80a91af222c40de887f03061eac1ac80dd102239fc0798f0a8f57015401f8d5481bb17fc0c182fd015220e445881bd06b220445eb8a931c7e15cc3db841902ce018406e851318aa1eac07990071d8521fe47a887f03fa404c146900891eb44ac146911090ff21fc14690130caa3c3a43fd0090caa3c1241ac5fd200d10be6b48f73085e19562ff85d70c364b0498a43599f620d622e9cf7303fa10be895828f1ec502de45282fd0d961ab432b80b705520ab482f842f11ea41b41af926d102a13ec289442f800a23745b682fd0cae3d9c2e98b1f20ba10bc70684350602205427d8513202a11d463788348ba700147b38d4b05fa195c1b093690b62170432a8173132a21fc14685d290ff3d9c5b6842f0ba7383421a887e885f55b439e81fd18fe31bc80840b7800a23746a582fd114a195c365905f1af210bc15580b70426085461085d3163e0a447068dc5102a13ec7c285130be61f143c884190dde05b4676c9950dd52c7e7b28ea104ca3cb22e9c36126d216c42e0865502e626547bd40b7885e0aac452905f1af202fc0028d4b05fa195c3658f6720ba0d849b485b10b8219540b9899503064a1405b822b19d902de7b381f716da0bf4356823106da1bac8b98f1100ea174c2818e7b1e1a3a0488d80b5016e2c7a73dcdf91e0e09948054e0da012444c287c2651e0910be452905f1af202fc0028d4b05fa1b2c15780fb01f2143c0c1905d1ece41b471f86f520e256747068323135e10bc6fc8b2b029a39ea706ce0d1af141c628e856b058e1c5a706c0bf2b3a37e47068f5f05224472836c1ed03de00549c9505d9ad23dcc132905ca0bf2e7c17e505da25e0a3c7b250438e8a1d84a7c5041a2be53e43a44b9f91922e7a7b3cf6720d120d68949011106a41a281dc5bb20731bac5c94fb19f6207f41018e32a02b22dc59c4a5f8ea2297a637c6650ea231ba803c5d704124e3c0174fe98a26167c7e88e3f0ae6209c19494390b163e127e8cfd1127a01c467f4fd180de33fa7dcc5130b3e2a6c71f85730652512a5ebcbd70eae2f227d9ce591d060a247084d799af21d6c3ab8c7e9f4f0a0c7244a9395263e9c5024a938eb62a4c0d589fc9f63403c73f81fb20cd3ebe39887ab202a082489649b18a3a26c27d4d1191cf6080c8314fa7835e2f223e7cfa70f9e41ac13f90ae9f4f429488a828320c13e2e34185a127421d2c2a894389f13419c7e2820720a11f3e1468287206d199e32086670f9e17748074f8589f622842894f7b842633b63758c20914b1b2489188a5054a33b2452c2fd0d92229489182a319db1b2467680049ee7404c1478f2c9ecf3b541328fc49ad33c3c1478ea080bb195c9b480a91ee6017403084f30fc2039217ec27d05f922964528f6699db40341328f08914b1b2414f91230d923dec0de8b1b201a419478488a51eae33b402a8e7d03f603cc6b448a596362e7445281fb017e39f497f945499db02a406f863502da) (ReplayFast.packedGroup 6 0x130c36d829d06da195c973926302e61c9c006801d132a220236dc0531e8a36cc5e986db01f6188497f8c128db7014c17e805d093a1bc436d8cd90e8e3a5435446db8986014c17e805d17a60d64384870d0c060ac47a28db3093a1bc44cc86530e82379c122832f0db631942f48c149bcf2f4c0c182fd0ca60d6430186a5133228440de93310d5203f400a940109ce45d42bd85672aba4a1a261c05305fa01746d9849d09862f4c14e800525ce25a47b38cd9071e05bc6f1830b1925378e8678eed04ca3faa6d9c05305fa017415a8a2d1b6537861188711264a1c5c01f856b0ade02548c094a09bb71bc45088653037a180c3198e470d4931be637944e9b670bf402e8053056e194c4cc849d0de23d14683822b045a0ad4129818318df31bc69fd5271b662a92683c2fd037a014c68382310e2e15aca93856f23e61882683c053247e18ec76c85191caa1882516c59d2aea28aea0086a88987118c2718a651a29121e532848709e901766d78db100ba0a8414d805318e235d426184590f562c44515835f2aea05bc9448a2c9457118c271809b093234fa3d5c2a1086a29b427181832ae64cd443844c380a636c402e829b05fa35d41508a6b18e206f451580a90f562c4421c835f030605bc19381dd1a0e130c39e90608f570a8421a8a6d09c6060c5328b1b0f5528ae0298db100ba0a6c6ba82a114d631c45158b111b5528ae21a8a6d09c629940f2405d9b620bf402980051ece23745cf8c7114564174146859d00ba03d470682a7086a138c6ba405d85660da402e9369015214644b094450c7608c26d8c0531b61078e0f18be49b8b27740d38a829b2b52c45804d559aaa36526d6cde70d6237a26cad1290d6244aa0f1c1e30d6a42b41408f649ad343d435a90f29aab1acc35a912e92575254495465180ea0e543c082170ca2354e307932926c607c420286fd00ca1d1c2c8864f25ed350e9db86ea970f2e1c5e04d4190fe1a82697cc711aea057421a887e9a2b51348784ba38eb22e8a328c6030d4e1a8c4ce865123fe467a588c36b0871111e2238e7c937b10d44de4a6d886a27de23186a0937b138c3504997a0ca42a4141912491fb4c94912823091c31d743ac899a8bef0554381914889c717dc27190508bef17dc0fd94e51ff517de71981f91cdd161626186b1202241a40fd8e80898741ac80981fb1d050e5689186b5224102de4de875b132d01d689286b12245014e0298075041e27da03ac053016e167417e807505520a8c83680050cae352c26a84d7038e1b242848c5106be1c42164c32310fd01d602982fd016e167416485850a1201d414f8213000a195c6a584d7038e314438841c78b3a062c470858f10ad01d605b859d2936014c17e82c90b0a143403a85090d8236bc5398d792ae6130c0e380432811071e43f815d0646071c9c3883f03da07bc9c8816d072a002c2d78e9a80eb017c03a4585a936135436586570656183c6ed829f065e07ba029c0530b0a09ac05b859d0cae012426b458580a602dc2c282a905462484ab9458580a602dc2ce949b279616142fb86c10a1a23f45368d79043e0372536c05313ef31ec05b48fd94da0eb22fbc4d3009317dc02491c5053e1e222c2c22318f5014e05b859d29361ab417e8585055a0aa415187cd000a195c0728f6709aa2c7c36086c90a12014c5158b6d17ae485c1ac8d2f08c5161605b859d0b0a142447e4585816e0bf4164859d0b0a1b0428689f7053e00147b38a2b173e35e2515d05d25964da24fbcdaf13ee29ca2c2c59d11f90b260de859d27961b2426a84d30b0a164c25686570656062c14f8635008e17a462895390c4a0fec61693e3072e0b241b749f786b2345423148fda8da135247ac4ab2639213e40a8cd2909311dc51546679cb23e9c74140dd83720372305c55713c5118e7c4866721e607e48074447a01a07ec832439f88ba116c18ec00b0b5e07c20f2cf5720c9057647a912b1ec60a4488840ff91fa27dc4e840b782ba02dc35f86c101fe0e1c1079329123e448401991231e123d8467d911681ff057405b86bf0d821ab407f81f70442087c14f8005224200cc891906521e201442e885ff0c3621245fc81e5060e0c2c61081d125dd03fe0ae80b70d7e1b04356831d04a609ac152839f0082448489190a920ca03fc472912681ff17fc32185d10e62455c42a885910da213407f86191ec211d4427439f923e4484019912321523c2488b85d508ee51540518446863b33440aec0b702ba0aa415182fd0ca6093400a93410546001417e8653049a4b9c35f8b6d055a0aa47b3831d094a0a8c00282fd266e2c7c02986bf16da2f5c97382ad05521b043568811242e0a2c706843507fe205458a8b10863b0d643338fa525d5057605b82fd0ca60574307831d073e046414f936303e20cbc99f439f8c1e194c35f86c114e61aac14f8213102a2c5218ec60f070e194c35f86c103ee21fc9b181f12b420c7400a86a9065e0e7c98e86aa82bb02dc17e86530d7e1b04356846302ba07dc14f82ab0456001499b824d16da3d9c58f8015001a2f5c2ff8053242e0a2c70688150c362c544248bf923660c1c30594df0de23502305c6ab0832182c8fa8d418f2202520aec0b708c60bf432986bf0d821ab46a08a730b421a6c34b86f11a860a94973824d12d24b2c00a800d0af64c8c922815d06dd)) (q (ReplayFast.packedGroup 6 0x36b43c0935127060054031835f0dea03dc150837b049103de07b848b092a15ec2c584d7175503de28b94210a31025602e8053091d017602e809508da025402e805301ee305404a80531b4a03de0268d551b52025204ec7cf0a31025602e804d00a60bf404e829b054e00147b380f70ca64b9c9318015001a025425286a2812b0da437986031112538c04a823081ef00146a581f705fa355403a88dd045e18ec35885191bca3c3474084b71a92027c05487a9163d027617e805d00a6078c07b84a50de21aa497382a1013a4f3c9758b84813b129497382a104a61aa4998832b0de2180c6af809d170a040624c90d0813b13d42a7846917f64344223809c81ef078c17e805d009a014c353833101a61bcc30194e308c60d641ca843506be03ec07b818329f6040c0808a3d0135078e17e805d009a078c06986a1173d078e02680751aaa0174029858514ca126407d82b30f562c4404d40d38eaa2a8a02ec04d00a6034c02e8223043e2f946b48711093a1bc438b85530ad6284c19d84890616433c35a90cc80bb034c0268053056e0ac413587eb00ba36a4069c04d00a60bf40de80d3093a16841258653090e0a74002865725ce09344b48f6702e63364393838f001a007401089951bc6122418581e31ad20db429e41e3837a014c24e824b009a08b431d8ddb1caa26bc0f14489976e5362243c2fd037a034c029849d0496194c378804d056a121c1ca8489045628b43788d3f0305122638b95270b3a378470d448785fa06f40698053093a092c32986f10b420134301822d0c66357c9d58f170b8e341c0f1424b809a3554920862b0c661c9439193aa81a7013402982b7039e034c1ac80fb0729034e02682fd00a60adc0e7849d1b5e1bc42d086031abe077c0f180d301f6139c2828183233e17a441a870d049615ec2b381530afe1d1c192836e84974b2c51541cf8eba1d645e440d380a6013417e82b7093a36bc3018d5f03be078c0e780d30c41078e6138d0481a71c243018653037a10f42f493ab1ed6034c3f894e71055073e02982b705fa013424e8daf0c06357c0ef86530de206f468a81cf0c4217a49d58ed9250a060a0efc59d28cd073e6138bc28363073c0ef405d872a03e40f1404d80a60174026820f05fa06c4153829d091212720d8c05d009a084c10b8053041e0bf4388821503ee092c14d80051a962db424381b1091304645cf41b185fa06c4a6a88dc890f195c2ce81c709aa135c62885f309121f14444860b0c2230046a441b197ae17f430d884b0f36130c6938f0d1d863bdc70286650cba06c4a3f89bf1a6a20ec17982db0e7a1b347588eed22ba3832125c05d009a084c10b8053041e0bf438881bb093a26642d086f10e2e15bc1259199090e167472385f32941121e2b7856b1832121a125c05300ba013410b82130e22127437887170ade36849208c510afe164426b8486809b0134125876b00a60174199c49d0b421bc4ad383332482183c1c3936303e2002c00b80651362060c16681288ed70a84668424b809a017402982fd091e0a84836835f08720ff412582490b72540a247c49d1b5e073e3079363039e07c2026c05d00a6013415b848f03be12940c1936315d651ec1af8405153d123e0268c7b00a6013402e82b7123e130c31085152a4e167c247835f020250e2247c8e50323064438841df8b421a0cad3892a809b017402982fd056e0134252883f292a183c0ef404d80ba014c15b8d75091e0d7c37a804d0ed621fc71f83748ed71bd49a8800b00ca018c93995730b1e16244e2404d80a6017415b848f06be35d402684c2891f4d549b1938326ba34ba026c04d10fe4d5c30888bb06eb1c5c128c56f0135013617e805305661824026818300a60adc21c9351002a4e0c3048053056e2f341fe851504a218842d891e12316123c93441cf802a0cbc354405d80ba073c1ba81cf00ba1dac236c29b0446087c2364d2794d602d4261476b80ba31ec3b547cf8b3a247ca50476b839e0174029876b0f9e3056378818328f6305421a8c6fab4e1d1a60ac7690e2215bc57dc5eb233d1f3e02e80530ed6073c4ce8183008a4e723b5cdaf00a6073c02e82b304d6247c6388a6b09861f3c31084352a4e060ca3d87110e2629942d68daa898734a43a88d2686eb0a841538cd0839f01740e783750446087c14e846c86eb017463d805317a6073c02e8f45123e188407d818309b20dd20e7c053093a1bc44cc8db100ba06e415a82b704d6088c10f81cf1c261c5c388882d0a96154c2b5856f14261d1c375876b1ade0cec2e084110d4a05b469b84879e8a549c310405d80ba130c243859d182a0a6c1508afa982b305417e4afb890e0bf402e8053145a0aca243c4c305fa0174029848705420a9c32b92e7266e129435383311aea11bc9f3860306b2340427a448789860bf402e80530ca606f4243829b06d200149739263266e12944b08021163e26746388a6b07f6031c6838b70890f130c17e805d00a6194c159825315f61294378832b26621aa42438a6d279e1d1c9758c6e890f0acc30186a51b66121c8684db38de22e16350940109c615fca184afb8566194c57d90491aea1bcc301846306b229b4a71835f25d6060c8a382510db72e1496544c385fa01740298db30986167436d829d182b4b2c97346db945a0ac2261cdb300a60bf402e8a11093a) (ReplayFast.packedGroup 6 0x1340538647038a071c0e482b5098609dc223822f045601544b68231264a23f49078679002610ba0e4c04d053a273a0e3c64701f213ac4bc86a50a2e1324301860d12da15bc11584a0838b017424a86f1009a029c0e281c709860dec117822b0e224f5413783330fd5071e323829d0cfe19ec2d78105014a153c8ac41c5892a07dc02e85a1009a029c323846f175e132c26482b50fd6094c137827706aa246426184630392175c98a87a30ffe071c35281c50a2d071e053805d092a01342378baf00f20ad426184630cee1bc434f91611e9a06440a5822b264a071a261ce731866130a237c647053a11ba24ac04d092a14c4159827700ba029c32384fd0ba6199c32e89f68ccf10d4328465d814e01343cb8603014a017413b843922c2101c4de944509264f822e9c2770cf232b490a88670136174a27ec04d092a0acc13b805d014e2ebc27e8a6d0ca31bc46dd874689fb180c3cb84fd014914c6026829b014e191c33d83210b6a4f542db827a86670ccc8324495809a029c15089ce88df19fc33d850124110eb63788bdc821304243704395875a29aa0e4d0671ec642ac1ca81c880bb01742988271009a029c4ce8647053619ea231c22f0295111e78480f31cf90d5676a8d591d42351c223405d84e20134053849508de4c6cabb846301ea017436682a106a9017602e82b104ee0d622e9c3590d4114de2b78043093511be138804d014e191c298846305421a9c351846f28ea0f72231c04d092a14c413886cd012a118c1b584988a6309c424e4495809a14dc05341c9a01e072488c445792161d444864271809a1aec05341c79642060a0bec24d001a195c0de859d038e4f84420817d18a214c45c941e58ea2266a0c8c56b0dce1c3a06ec16d1209029e6d781e501ba029c026931b04e2253c24e82a7012a188423184950ba610d48338f3d20c21acc0c84271814e013498d843f04de079406e864d037a09c4a23894f0cf60c848f88457046209ec1b5809506b24bac27d94350b3a4a92138c49d03cb013405381e504e217c4404893e83cb013405381e50cea34e20f2c04d014e1b1c98d8651055207946bc4651809a029c326826f0d021b1c06e88670ca20ab46098a728ca30134053826f0ca2434449f4651814e013498d86c701ba0d641bd8810885f167474b40dd809a1794053864d0d8a09bc33d40a7814e013468f804d014e0374367804d014e09dc32e804d014e09dc3b5879b0d9e19441b487110c424a4c333842f141603cc0af893c875b1d541d6479b809a029c36782a90d991e6631b8635012d1b3e02680a701ba1b3a3b5c04d126e029a06ec2770be2168434192410afe165461286c50d8e2c6c62b80dc8d9f013424e86c7132e35e2366c27725b91a2696e804c8cbb0a9c96e465989e61d0c23792568ca3013405382770be2346a193c9511b6906c650c875b1441029e0d8804d014e0aac153829d093a36f433f40a78362013419380a70cb20a6c3284659814e0c9c02687eb132e36f45d7465186d2490411886490cf5029e19381b1093a0a6c0028c730c4210bc05386b30d1219441d6c75914dd029e0d88327093a013414d8005075a1964310842f06d208c433d8a6b0b8a170c07992f30cce132c0c180a70311196602681b1064e4ab424e465181e6199c1179067050642aa1d6c3ad0c4331c43aa875918fd182e6be8614864f06c414f8005009a1b1c97942318bda54fa0d8c1b1064e08c415682a1000a14f41d680f925e514f65d18ba084630c9c0d8853d046116a68078f0b04ae42aa2c2d009214a095c782453d864e0134262c6c705460d56979800483630c9c0d882a1000a14f41ac81b1064e0a8400284c525e601342f283548a7b03ec97941b1898a0c9c0d8853d08c506c62628327036214f621a836b2a76126227dc03f1b6d126624c86cf0eb21d540d58a6e893336ac53541b189c61314193804d087234540d884990202015404d935910724eb2193c4fb064e0adc3f580f9132d0c9e1938daf14e50c9e02686c509f60d642318327030513ee1d687eb173a131602686c50d8e304a02ec05d0eba1d5c5ea41b18bca3db45328499098a06c21aac67f0cf6142c2dc835489871d6452c4495a0d644ac0fe90128207040c9c1437b86f639f2081c60926a201940814191852206420aec87f06460572247c60f2a06498a243c5af0b6237bc0f84483841e40b42d7935688db01a40a5446b9c7e22ec0fa444785023b721cac5a90f310dee78480ed1ec10cce7b082812151015e02b887286630104a11424b821a2a2203bc05100ed052e0a58ea101e23812118c6a10565078e37884a50542555a0e7c5f50e2106c627d851683231cf463e411983a62c942d8927481ef15fc8e440d38afe489a05bc581249d027663081dd198502560698d7480f3238405b4075839e2f4a02ecbc70eaa2f2a029c56f2af21ec4235404d80a6013402e8075042e083c10983951aaa1c4417e860f0ca60cc437881190e2e0a742b795270b3a386c62894a080eb01740268053012a0bf407b80750c1e4d8c32881f114220d7c37a800b00ca018c03c856f1132027438882a1271501e60c880790acd01d604a82fd00ba06ec02680531aaa01d46d685eb0c12226432c848326a24e0c081c063057103de02e80530665025602e8053012a06c4a6a805300ba013404a86511aaa))) (q (q (ReplayFast.packedGroup 6 0xdf62b5870e82d705ac1be446d87ce268a235c59d066e46ea231c1ab14b1114e0d68a84889f06bc4ef444996ce069c52c4447a5ce2c142b29042887f199439c442f8d360fc43a1876086fb0fb41be43f18d36181c92f43df84561c5a1eed2e720810e4625d873886f705ac3c24375983239543884355888a2b6a1a5c6f5026e0d9419d41b1998206c2061d3f72676030a199c279079d0b3e20c83a4859319843328b7085870f9463542b9868a332a13bcc9d299e2b92138cae7193e0d1c666405f9cea442c77f909d2002113c82c405d80ba017a137d1af06da482a11ec3f1047906c60d89343199908f61f78b34836323540d841e99d923ad41738ef083934cdc95e41c7943a43fa0d8c3df1699038633180e0832b114c43a415d858646720a5ce03165a395a052cdfd1c1609647004065989e2f3a02ec05d04b2095c78d405fa1723b9c1328fe480bb40bc12f8ece80b3193413784870cf50136026805d00b2017c3c0806501ea08549ab93550c26057402e805900ca03d410a80a480cb017402c81b1233a01340a5935d032a1b1c35d80650f02071c15c9241125a0a942c8869901c9071e3638a9b14e506c60ca829f000a0134363806500b24c6c97941958296019402e80590f0212740ca932926ba01d41648f8a832b052c24e86f100ba01341098231261636f4026814b00ba084c02c87810e224c5c9ea829d088e130a0a5c059009a017402f814b055a1aec36382a9054646749ae85af0b72184c34091d901ca038c09f84030721052e032805d00b21e040a5932926ba5254138414b80ba0164026821305360c843c0805f0e2208c48f885b903ea1bd43ca406580ba013413b820f25b9018e6fc80be80b30174026806300ca016410a935726aa4d44309814b02bb0adc3638e3f013614dc049414b80ca017410a8063014b4d5c308805926a24d541af846b06e902661ae809280cb013404c86c706f601740268099014a018c0a5815d11920b3c92087230d8a1ab421f81bb032a0abc0d8825304ee19bc7d9806510d217ec8034195809a3e2c36282a3279e525421a8407092e21fc4e6415d8d8e0dec0ae417d8b5e0cca0aec6c50d8e2044511815d055e09bc13b8e7d10d20824032415d8d8a0a8c002817d25fa0574836417d847a0f741af84968133029421f814b00c6017402682b7056609bc13b817d1f16490490580991a8105f6310839508da3eca052c14b00ba183c0f8801b26c60134323806303761aec05282b70d46071c473414b829610fc02e8213042e06ec0268231032a0aa40be9241248a16546118db882fb017410b8213032a0134363884f053e00140a5843f041e0dec0be864d25e505f6154806314b60a7c002804d0d8e017410982170e2208c410781bb0d020fec2ce924b0e2e24f42a5854d039207a4604834b194605f416741c9800a0134118806300ba06ec2e68e0f0da60d44a408ca2832b017410b8213102a0134118814b087e018c0dd81c9032a25b4920953b0b722a5433d851705360dec26141c982960174109820f042e07dc031804d0c4212741ca829b000a19fc1aa8869096e0dec26481c882970134323805d0d76084c03182310cf60a6c0a584c283933ecc63981c90d662122194c0591c7e15cc0f985af0f7e2e4ca7a842e858b08c41fd879084e30d7c43f8094838f0d7c1184099837618242f28d1d0c79018e0e3805d009a09c403182a50d8a1b1c04c82b99f161a0c2d092410afe164432482b9064608c46c842b9865207bc9aa81ed287216bcabc800b0ad6491c3404099838e09c403182b9054a1a24002804d0d8a01746bc8a7307ba1934243906d058a24fc32b86811c7e057400a809911ae4d5c991903a87bb16a42d58065047a095c1048f491f6622949aa83230b090cce2dc868085730ab4031c271038e01740268063057254ec15887eb04de09dc032807506660c8c10d935510d208247d94333a48210fc0dd8c3f0e0a08c4103880d10d10ae634185a10542525449581ef0afe16542d78c2480c712740318271038e017402682a1086a00141b5835f25ba4e0c8368c4318e616142d486b30e7a4a0a031c063093901960329012847b21a461f820b040e3ecc2418c7300cb3cb41448fd880c70a8413881c700ba013411883550666188404a867b187e16e411e81f11f66002c0328063040a082c0ea8d851b0e0ae480743338542001413881c700ba01340f7938326aa125c1ee887f066614f2217c0590ae651c2138c04d0d760174307804d0c8e071c05286a303e209c4224842f0a0223d2224d3630dfa5684637442f809a01741588277070e191c03a921510fd09c630786470d4602941508d530a0219fa0e4c2712239071e14e8005054e0aac02e82150426085c10781f7009a07243f581c706660d5632682310cf50cce25b8fb318e616a4359884904e2132497942719ebe0a2485341c9855601741098217009a191c30786a5038e1404255881509e9071e14e82ab0cfe01320e2c031089106561188bec822b31d468640a78a9e1584082405d84e2017424a81c5056d017602e81c5092a01d402682b104ee0d6407d8c1280bb017424a86f1038a01d403c85a1009a029c32385e50c0648543cb8941022a142c2b78277014a3d3423491612292171c39180f50fe2138c3fb8709064a131c0ca882a838b017424a86f100f2) (ReplayFast.packedGroup 6 0xf9658d86bf0a4d0c660ce801b0b86171c2e585bd0b6a0c649d583e486331b24491419d85ae040c18c84410de248c4955819d0e2e248c1b482b288830c640b685b505ae006c012859f0882170c2e3872d132a531c375818309bf10dc38842d7894a0b5a1f2c8cd0356229a18cc01b128e22340d588ae85af0f24081843d002611042e185b505ae07541f186810cf6167436384d085af0f2408185c300420b5c12683ff2ae10676012859f02da137c0ce840709d654ea16bc2a90dcd006e2da82d70206004c3c4843d1ca20dac2b980250b3e170c2e3801b0dd64ebc1f28315172a1e643fe831927590f962da85c7087a3944375836b0ae62e540b3431987c60f24396899085af0c6416b88ab11190b5e9d482d706330c6445843e38b86008412682fc87c310b402643d787ae2ccc62f83e518b10f5e1eb83e126c10f5e5ad83e316a90f561eb83d5167506360c6957c892341dc7458203227111462a48450890312042488566885f13fc21746fb855e307415846019e963d043008f70851f0a3c7df82891e490a3e14782831e4d07060e0948f236a38e2350c2031d751a2e6ab93888d071a0c74f82671e691a0e13182611d49179675e8edb040e3b8a2f1cb071c4e097450545d3890a17945c745458152195c8bd85968a7745c429d406580ca281a05bc0b724e50a8637a81370a8a245c5cd41038542040a28ac43d100e00921e6c0ef1c0d0bbe7cd85d305de0b647bc430b8de61bea151cf5b1ea20c2c7a0429b822619720d1c8bb03dd040e081829b03461f9c4f887e706be06ac54241a385460f34081829b0fce068c3414459834e24f21afc573170d0a6e15181a702060f340d1839484fb05cc1d041a38346101421c410384fa0a8c08185e30d6509f6151827d02061d0a13ec1a304fa0a8c2d185e302060d7c22c8621296632dc3aa86a1137615cc679829b0e56542a22cd3df29650d7e13e82a308b2178c0818b03139232e44e38d3506be4f7c8fa876519ee1d9c08d82bb25b21a2c353851521c909f613e810305461a8a2f1c2a30ed6040c1e685e28ed709f408181a30546258434145e38fca013213ec1a702060a8c1ca4103879a068c45985e30f2a178c1e6804d0206068c45984a504f9178e08181a3079a22cc3c287590546371213ec9e9034a06ac1d889e682070d7c4ae81a3079a4e742b982a3275e4f3c14d88090dd617242e385bb0c7a020c8b4927317621684a7a827d0466060c0878bed0d0a040c35086dd028a22cc026876b0f3e178a3b5c43907a2203441a876b167120d60ee82950f82188c2968139034e2dea406c4a50eb21cd440681dd11820ec462d480da0b60d1446348099ca2048ca44849302c5178e2f18b508fef069c5a347f3834e2cf23f0c2d12a261b5c3894315974a1c5a040c08106291f7e0fe8e308cef50a4a5f44478ae619dc3888713078f08a42d643779eb23cfc0fc8f2e86bf0f34a8341a385461a840d182a10fbe0da41b5835f079a0f1c22387e10e86101c0ce92c92a764cc499481ab14420ddc51f47e1879a2a9ca594447888e2b5a3efc3cd0fbe1f8402687590fe51f863ef836b079a01343ac83b1157d1f7e1e387df0eb21f823efc36b078e1d6456a41a385421f7c15081a28fcb125c1d88cb683471f941e6804d078e1d640d187f3876206ac51747e586d61d641508dc48fc306ac52547df86d61ec23e7d5a71555068e52581a316ad1ec695081a70f2a277a3d5c1a714611ea60d38b3e8f47069c5ac477b949e06ac56c472b83de4e0ca1c85af0de6278a295c1ef03da16ec90043c78a561cac25287a307fe4af406287e102564adc3f393df02e60da41e38341159a2c0c55a8a9903ba0fd442387e30ef62e2411982928e57129439587a385420a8c3a1c1ab072914ae1af852b0e8606940d582a113e11e6e0d58a228f2b069494f452b8e8614ac1b58acc8a571d0c25287950f364d342cd941b021e0f1c0b9927306d20d04097836b156a2a645818af715fa1bb4423851b0fbe1f9441b862308ca49ec295875515de110c57f856f0c6a30323cac7430f2a1e6e1b58a848f2b0daca0b478593be069c542476b834e28823a1c2a1094a1cac3a881a528291cae1b584a505461d646ca46e792d624c2367c2d312fd178e0d38a3e82cb090c8d48165002e178a359cae919b51a8e3418b810eaa2df234ccb470ea212945a44689894a32da341c7590ea22dfa33bd47b0662057a293c5bd0b861a8c58d44fdaa3613f4924417582ea149a33acc8f0ea23242337c9531465199ea2e895a8a63168c9ae8beb287105d609985a302ea472c0cc82d101b216ec36b85308cbb0d4c0358e1e8cab15bc40646138ad614f43df8c2c8c23141461b460f8dda0fd4667460994121dea303c751199907960f2899e888f06ac52641c9849e072499941a18342111a2fdc1fd0ca9175e3158e128a17155c28545d385da24d22d5c02b0fe5064637781908b530d9451d453d8dde3b6229bc3a917d114c62918bee82d31cac0b4450b8a96278a280c9a1196513f61b68af289eb156c59844c986be2a7a255ccf70eaa33ca231c41713450f666548596816f19d428680b6847b0f6411e43eb87d60fbc557444f889e06b4231444f889e2b9224bc7590ea233d224ad3510675121e8298fc7040a392a241c1bf037a05e44bb446fa5ce2e7a217c4ab085d)) (q (ReplayFast.packedGroup 6 0x140401c419da45e134a0bbc0130032335a03ec6f10dea104a00fc0130f3a05dca024019803206fc00881bd00460a244a6899b003e230c03e88e92ac201e40f281d902f2120c4b283b112761fe41a382bb009a0f9c4c983cf0ad6166ca5d86dd030a043c93787d10fba0c4c0ee81ab12060a7444e407d8512008c00f81a51185007e22b801f00fa008c1448573133625342e480110b6e06741b883b1009a07941e787690de2517c375879127f9067622b801f00460a244bb8cc903c9007e011807900fa008c1448573133617242db801f0852048c37587510ed2267a00fc2890046263c03e8573286e25342e2801f037616fc0df88e9033a240ca6f86370556267c412893b288a294c355868d0d0d06760978345033a49140f2419d837206ec0df86170d9218d44c38fff2182376482b81fb062211f203ec43f08ae0a24011836d120615cca1b894d0b6e079403e863506ae10f4a7a819d0bee11520cec98f11d206e400f81bb037e006449d80e903ba03347928f3b05ce3c7a03ec289004606744c581e50de215cc008898706b6263c9fe82890046266c4a685c90b6e264c37586df2ab601f21adc2890046079421f84571a6630c434d857f0e4e54ec8f28410833b008c14481e50de2168421f845706da240c2b98d33033a14741ad853f0e1210f4474845f085e10441f8445f837206ec2df801908e6069c2b3889d02aa14340e0443f88ae008c144857303ca10fc091819d8de2172400885b70dd61c3c1ab86c90d8a1afc230819d0e8910fe011828903ca1bc422b836d120615cca1b899b129a17242db812313261bac38783570c2e10fa22bc02300f110fe36f8987002216dc4c5845f08ae10fc4744457837606fc24182bb127639440ee9593132510fe03e8445034e263c89e8507113910f601182890ae617242db91d30dd61c3c37881e487c74feca3b43cba7c604e2177d57500090a263ad85c90b8a16fc2db894305121d6c0d488f285131d5c3ad82ef13020f2c1f181d905121d6c15d896e87e7080c71643e385121d6c3ab82ef12be260c15d89731a6613e2144c75b0eae271c0ec82890eb6008c03c896f03ba242ca6f81ad119d0f2e04481ad11710bbe0de81bf02f2271a144c1bf037606f481987570eba008c1778289138605e44be4289804606f40df81bb20660bbc0dc8fc1085a1d6c02681af208e1b04363904d20960a2412c8f3b000a03e41e58a4c85df1d6c11a8005035e01e415288a883b31bf40dd81bf081e04fc19f40998d8e0bf204bc2ef13c1008e00980990b9217140dc80230022007c0dd85b700320f8c4ad8433086e07644a486670eb20a6425286f1055a0aa44a58791120224cc04b81dd07ce121a1f1c013013217242e280230022007c2db8433086e07641f9843d0026171401184330022007c2db85c9086e0764156889707c646bc0d588bc87e7040c0028099086610dc21f85b70b920fcc375856b097a1c5c2678457121654ec3ac86bf120d133e2db85c907e61bac2b58099086e040c0028433087e12f438b85c5055208bc33d9489099e0d1c4658759119d133e0de81b90c8912f621b8433020600142e281bd037216dc0df86f108ae0aa433d909313460c24322443f837206ec0df81c3068a3ff444d8fc287e7026421b843f07e61106362871087e70fcc04c443f813217142db81030cf60fca21ec16f0eb225ba1f9c013037210dc0df85c5004610cc008801f0b6e17240ec8103000a06f41e490931346191418482df05b6258c1bc8fe687c7238c0d388968133040c0028099037a06fc1f1839b009a0eec1d7898087c7026408180050b9206e42db81bf086a01344bf83bb075e1bac4c092cf12c2233c0d288f281bf09747fa40998132040c2e281bd037216dc33d82fc8133256c1568103000a007c00c8893126602644a592cd07fa0ffc4a488df01be031c1f181dd055224021f1c1bd037206ec79c8f3d04aa3c9204cc103000a24cc0de81b9002206ec00c83b3046a40dc7ec82a9120207740fc81fb1292426404c8e58877f16bc9694299877e326c14c83bf193602240d48b44877f231c1f18103000a32d43448cb7191a0efca8e93af0e3e0ecc0b78b450dba312c0b587f50fde0f0c43c81930e7210fc066865b194a077c65543e3957e0f8c463895707cb0f942038cb687cb004c0b685a3229e53ec1b385530ab2159406c8cb70e9648c474991ba87c706945a2431980260da48a14299835a2afa0cec57f099d035e00981bd24cd019e23880d700cd006e00d8c9d011206a45a3402587960012010d4590009006e00982ad12b632dc9e7895d003610cc3f8401b8026040c0c682ad275e25740c192930dd6078c19082fc8027170c2e385cb0b7a16d4012801327562702009c5bd0b96171c2da85c3004a0a642de85cb0b8e16d42e193ab004a006c28a81030cfa00140098021054e09340ea890907c610dc4ac87530c8a0d4c4664025804a067400d890f16164e9c156801a804b067400d890f097a0c640ce802500361e344878b0b0a0e167c21e851507ca4ed472882ad0832259c9cd913307e623aa1f2c75111a10c660ce801b11de0ab44c4419d8036243c5858757035223da00dc3190036067427088c48633067400d81ab1116227a16bc3ff258d067608182d70b86171c0ce83190e5a0f9436482b30dce18ec930859d0a31) (q (ReplayFast.packedGroup 6 0x39e07d8291055a040c0028929099e08c4073934725e5039e1568291099e040c2e982ad0522023407d84cf0ae607dc08187110e2e452c62884e10b32039c18044e18ae608c418a44cf820624a407d8005028f01340a3826304ce3b22013c013003216442ca80f701a603e4023802701620e34a7c4291855a01042ce84bd086e0ab402082910b2203dc06984b901f625d40af8c512a010a4600981f7055a010421b84bd099e519c2b98bfd086600644ed810318f200145558621196e1a9c0e184e109aa195c25789a300ba03a414882871e4d138621b8bfd020607dc63c800501f603e40b389e50ab2157c0f69481051e0172267c5730b7212b425c84d512ea2fea25ec2ad095710dc120424b8026055c1254497a4c60bf2247c26304ce3b02242c16f1996197c661447d951e0d141a78353158d116611e947316d1115e1dd83b5179110be2f694d6880b100c6c08ddd05d2371a201c40315423672201c2db05ea37421fec5730e2905e695c863f05a605e219ac3351e060ba4775433585b60bd477a43018a3a12142f6853306023092120c3c904810c062ae8bfa8483040c1908241297e2684118867b0c9619240e3833508ae0c0219ac56b020601042cc853b196e00140f581230a7215742cf84d1296a0cd404a81c306a6360a19ac889054e145a180c1030462071c16e8321048252fc2b580410b3214ec33d864d196e001421991d30c4208d4164854307da1a8a164d08b1fae0b9c7ca4241820608c433d864b0c92071c65b80410e220a941e482410592551c41142dd892e12aa164c2a5020608c433d864b0c9201042ce81eb02fe283c2ab8712848316741788240854b15344aa4285850a428c16d9096850b0bd4174908a83470a9400282c91d820a141528005055a068c80182671ff60e041e742859ffe3ff415582ad054a03e43608f2b05ba40148208285084e1cf4634417d8b3a05f2142c2851fae0a2c1488fc3091e401216ec2a5000a0b2632281a38d8e3ffa011c43300450526940941914ed008e00981490346106c37882c9264a008caa942c9866a05240d1841b055a27a437882c90d7e4c920d1c2ad02920aa4081800511660c041fe81a305ba01341dd808887fb040c0028335009a0ebc0444335855a040c0028171075e0ecc94e8103000a0ebc1d98ac083472ef465f8a4d19ee068c0d58ad68347068c3b280890ece203a16ec2ad0ea21dea164c01300460eaa0e3c013090a19ec2e2864717d905c6219804c82930ff4a708403080a10cc0a48103000a01344f483b30f2a11645424149855a07620a3d02704c23c52070c2c9085d021e08186b68083040c0208437097a05c2020c01301c205c400c8103000a45bc9499291001a003c0438af502e2040c1e4929100824a4c07094270206001421b86b7160e097c0a4814b028e3aba0a4c149029a37ea070c3c9002605c408184cf25264a44006916f0032003c043804108fa45c4a1380051906138471384332a8e083c15383350d6e13e40708e6b01e63bca070c335038e2b4c56a8aa501c1071e15d81c715920b7405a8eb689f327444ea929913ad1386081836922dd133e0b88437020612f6aa38710890f17046a144838906121c86182eb2219121e24182f705ba43aa241cfbd1f460b7c7d6447d82e210dc65b81030866551c555871125264fea1bcc3c910310cf651381ab157505c61bc801302e2040ca13829917ea11f465b8433067a10dc00c875915561cdc56090b70e0a05346808e5e86f305c40818005284e0a6423e8689196e10cc4d187591556323c39193fb06f250ec849447d82e210cc0818cb7094a0f7219ec43702e2040c0029427086632dc32281030d120f720b8c3c902e2040c8d8833c88af14f474791ce86b715e42c48184867b509c0818005086e1914219817106b60bd4179845704860cf222bc4330206001422b91a92a264ae452493fb1556076222bcf9904ae3ae21adc43708660d6c08180050c8a1b7417b833d087f10fc7bb433d8e221d9ca1d833d24d216cc32a435b82060014219835b021e4fec555845708bf0fc47f34457a352544c95c8a4903b10d6e1ad843f04860fc221fcf8304be3a9a1adcf7704863f9a0b8d4270032040c0028171212610cc21b89a30c8a0c2416d82dd05be0d6c21f83791fc63af47f391e11fba12ec22b87db02de2dc452481a515e9115e00986b50cc21d547f085251a5510fe0819427000a0ce4766843f016a115c3ac8a4d197e1d540a08cf688af33cc0b78a4b0282125a21fccef0eb233c21f8d03104be3b421adcf771ef23dfc7c183790673500c677866119e1076635181a5296905c621b843306b610fc0819195086605c40ec835b0492399c05685b10b8233b20ecc55f0aba0ce4a138103000a25146ae417182064b9c9b4843306b64654a138005087e1d240ec82a70492399c58481710b62170437583f1132910fe08192e70da654ec654443d8b2e283c2ab85e129e90d6e219835a885f2df43318b7286b7040c002843725ce208c0c0817f06b654ec2648711172a10bc0e18095045e092426e9286885f10dc0819427000a2ac4a7c918507e325146e041d997560e540ec80ef1d910d6e08192e7086e4654a9d83970a7a1574654899486233fc481482df1ffd0a267778ef905b63b120ecc103000a509c1e48f6f1d46099435b8f328377) (ReplayFast.packedGroup 6 0xdac4ae93af101a008c2fb424f8206077e5a0875b168d07062e885ff040618720c9c0d90e6d05a60b4883a81ab1d4c41a884119410346a4684d680bb00640b693010b36061400f85530aca04fc02e80d10326287a068c3c905561b2438c405d8032004c2cd816d030a007c0cb813f0aca158c2a9879d2602014c07e82ad05564be41b786351a7a469a029c16d0f3a00642d1850d0b3a462402983670a7e034425780b1132a0e34a30405382da4624286879d055a287c155883500a61b1435d83cf049e18fc0f680d5007e017206ac0190bc20f3c127816d231220d4943867b01ea01760e08a7280a705b48c48a1f055620d415680190bc24a1c2ce850d09ee134c48e819d095a195c06a867b01ea0f3c20681df00ba1afc35580530b5e11820efc16d231220d400c85e1081a18fc1b7864508fa0d340ef8c8b04e1077e0d68349151907260e481a503522b920e4ca85035a2d9a0c9c2ad079d05e60a0810317b22b8a0a0c141150652c45808193053205e457184070fce1f6c42e83c906f2042456a82bb211e2aca0bcd4b1160205045418193083a0f3c206816d1136093c95e876b01b226943a68178832701340b5c141150652c458083a702d62bfc1d983b915aa2b8c1ff81c882d72bfc0818ae3076e0a620a0c14103522b8a0a0c89f15aa1d8c57f81030766069c4ee814102de2acc0b587f50786064c0668af9009a010412081de913f52c42528b008ec705040b783e915fe040c1d9837129622c0402686f106d210c454b82990ec64b240e182bb106a3fb20a0c1a713ba52c40a08b00913706bc4ee489786a62f1a24bc74903d5107e3b382431735001620f800484a7094c24b417d84a605f2449c25323cd071e12981c68377094c0dd454584a6151237dc2530df515061298540816f02dc002488d84a631e2081c103000911be129846e8c13094c30441c984a607221eec25307b9068612981a08233094c08c488b84a6410a43fc25326f921e6129906c90eb094c668432184a60c82439c2531a91195632a800490d3094c612486584a624fa42bc25317e5213e12989f89093094c58a484784a62c22420c25329851ade12986b69077094ca40483984a62c1241bc253125120d6129947c905f094c8df452f84a614ba280c2530a0100e61298038905b094c9ea4825936e001240cc2532a8d2036129916e9013094ca9e480784a643e2400c25329f11ff6a2f80048fe3094c9b4465784a6195a317c2530c5d1f9612992908f97094c8f847b784a646123cfc25328491e5612988008f1b4d34002478984a6356a3c2c25325cd1dee12992628ed7094c99b476584a62fd23aac25325b91d4e1299292899b094c266436184a60d823a5c25312411d2612991948dcb094c37241d184a607423a1c25322f51cf6129878884f309e4002427584ea0012135c26b000909b6136800483a7094c0e941d584a60752157c253055d0ac612982b08567094c159424984a6092214fc29f00091a061298680849b094c12646738ce6001239cc25310ad0f3e12983ce853b0a740024245848a001239bcbdb02f11cb61d7804c883f0a741b742a1826e20bc1b2841f16320a8215ac25305691c56a7a89a129391c16197849c8dd30ebc1dd8cf28dcf069c51a46bd93ae2a440378ad08d4f4bac33d4285850a3f547f382df1fad1a8e12b83348d13172438845b582065074349824c86cf00642da401380260d9a0c6c01303191a1e0098c408cff004c96c4175802605d2309c0130c25030e00980c2832b004c0ca432780260c9a162c0130589196600986588cfb004c96d4571802615c233dc0131be9199e0098bec8cc3004c615465f802630f232ac013182d191e0098b6e87f7004c1fd427b802609ea313c0130dd1188600987048bef004c3f843ab80260eaa2f2c01314191786009957e8ba7004c8ef45cd802655f22e5c01317c5172600995528b8f004c35e45c38026478a2dfc013282116f600994a48b73004c31345b580264592092c013024916660098d1c8a93004c8bf453f8026501229dc01310c9149e00993768a4b004c91f417b802605ea06ac01301a91456009924289ff004c60f44e380264642267c0130f6d0f1600983c48843004c21044b980262542180c01310590a46009916883ff004c8bb41e1802645e2073c0130b99009e1b5802680b30eec1d98ba6804f004c081805901ce048c0908019004e07848b49273055a19fc1538c7905fa399c2d885c10dd61f2c00dc01b03c71d6414c4027804e07862b98bfc804f004c07380190f6e06040bf81210246046c08182ad0082090401384af0972283c92380fb2949039e0098a9d02be01fc1568183008200648bf4059879251bc02c8103054e0ab463c80e703c60252073c10305fa0ab433f4059820600140fb82ad0522039c2b9836b059a2ff42d6815f03da078427184e103fe040c00284e304c2095418080590ffa193470082051db507fe081800501ce0dac2b98bfd02be0b340fb81ed0b5a078414884e309c20ab4267825b03fe19348f887fd07f907fe7168fbf03fe3f5a270c4e104c613fc73b81f91ca513fe10281fb20b5138627f84e103fe123c80144e189c23f3a27fce3d09c3099c26741e183c224e2267cdfd1d7607fc76040e785223e940734301840e07f4769405983ee3c2c7658eff04aa07e42f280591dad))))) (q (q (q (ReplayFast.packedGroup 6 0xa7411785171c5e13ac0158f2901da02f2060c341006a0c4202ac60300061ab41a08035112a09e47fa80b9050a190c7fc81031046100c00c877f0f06465c3b6886b1fde17a424e817f030220ac8b680e680070d0401a889504f23fd402780b9050a028c3218ff90bb2208c201805502023fdc35f866910b646f4001835106862312001c6bf0206340c30186bf04f2000c060817f08d603ac01580d310e238ba027c823096e12ec02740559ff2176441187b50f72465c3b6866910d60152080c23b047e3ca43c08fc0817309b444a4055896e013e7f7892f062100d644a82f505b6227c027803504da425a01ac341066a225413c89b502060b6c17a80551cda040435685dd006a03ec8734035814600d408180b90efe30d408e9144820303ac080411d83ee0ada080c6ad056e08bc35a889680ab03cc0518279136a081442f87a1237a226a027c341066a00d444a889f04f226d416d82f51046100c136828501461a547aa8101009e39b4102934910bd013e16d82f5009e08bc10a88970bf6413a027c05501ea00fc16d82f528664d640a8815908ea057482781f9009e280c31a889682030b6c17a801901d605fc0c080f321ce39b401f8055091a133c08e815102b22e0c87681cd02ba4d640808210839b07dc10a81cd0506413a246c2db05ea024c39f822f042a084623a8897009e413a08ec0eb0c8604cc07990e71cda056408e81f703f20574827411d807e548498c90e1096e0844246811d0cfe144a34ac279136a03bc05180350bba230c50f8695118f0d4c1a288c582f22e6c0b748c38206230c1a9834f068a27645cd8a369187028c01a85dd0d29227e16d82f506820cd413280cf21d51a8e35182f505b6374a351cd9f05be35fa19ac335113d033e4bf8279080a208c462817f0d46033c16f8d7f118616442208cf909960c42067c6a312fe09e4411840502fe06046cf875f088208c406746a392fe208c13c88c503020f3c20282f505b61a8c6e98c45212d23164bf84410481230e4bf8279080a208c0f5880908821272460cddf05d2360a45ec3cf071a07aa45dcf5b01de3bf245ccd8b1b9a0b6c6eb45438a86234a459cdcb1baa0b6c6c448b1a43e49e464248af8b4245b492048aba16e3b8425d90b4915317d418a43fd86da0ff2453c71115261c3a1facccb1a2e07741fa906e914b008c1a783531655227e75f82df1da112e625c8760913700d405c421984320b1a44bc2db05ea43a2299c017001614cc2b9812890bb15442ae82c690833e341739046907720ec1f386078c0e332a1f3c3e707ea33a241dc3db1811202e3a88b6883bf077c2d4437b80460e9c1bd47f588220f4c33a468d952a144a11ec3d708b208f41ea46758d1a19d234ad3492289066e18f86d502161a540cd47db8a96268438747c78206079a3d5c89702f11dbe17884048ed70484267955f0bc9132e2658e9885ef008c987951305e70bcc7c0902905ee3ffa179c2f31f760bd47d542f385e60bfc8834763807e4ec497c474d841229ca39bc1ff07491c6629f8bd08dfb0c8c1b7469383523542346c68d203a0bac7f6468d85fe0b9c86d46759f3e3dfc1748fb68cdf19bc8148ff105d63e02337c66f21ce0b9c7dd466f85d20bfc7d0461d83521d745e845e1a40a04e40d38b628aeb3f4c7ba82eb1f8115c670b8e2e8a7f06940bc44f7835a2a02070cc7703520382269c4d31fc2099477144d384b2097c76544b3a13a442412f8efe88db3c8479582e71e9d0f0e29f880a86e74634182433ba9820cea19ec6c51c7d0c663af85ef0d01093ea6f82ae83bf105c0edd4df0de216842b9801906e604dc1b28e3f1736093c349812503b6318a011c0230792008c138831903be327419e840d2b050cf6011831903be2e342b292232b090c6601183c92b0a09c401183c9193a04be37881a5157a1d641978cd90ec20a646238c8107a21a1434d94df025e325c5d480cd2a0a1f1c1e1876f0ae9008e19e83190046063c1a48478867b008c138833c87cb1d6464e4379886e0eaa011c37902060c6400c81a7034a0f94156802325010f96337802715821d44561437986320a641bc87590f550eae52088190e210de6013829906321d6495143198032077c18c8379055a0f921bcc3cf0632287c1388103067b078c64e431983be09c418c810307550c660ef827106320eaa096c68d02590c660ef833d00321f9c04483b90de223ec20392ab0e461c949648379063212cc0d58a31144a1d6414c86270b9611b450b44b38de200645608ab90eb20a6431385cb118211b6082880d08d90ee6337927f03561d44560433d84e23224647875905320ee4156833c877309c464486752a3a009c0ef81a7144d09c61dc875b04e112b614f836e81b7049c28e853f0cf601842b8401fa3a645542b586f10b3614740b685a300321e74009801f0a7e10342b18197079e036c25680b10b2200143a2830b237512b600c8013081a0f3c13640db8b3614742d180db27f212cc54a88ec84e3022413843b98352077a1d5c089157a0d360d6834c86cf159403e914e869b06ac5144349879e287a0c9c40d032509c60d68ac083274af43b58192849f1bf42d081370032537c2b98365075649143498b9b0f22076c0b28bfe83bf093c0ef8b470eb20a641568148849f093c00c81df168e1a643ac875105322d24011d4df279e) (ReplayFast.packedGroup 6 0xd461a88386827b04f43bd43878a8e006a1afc7a314990d4600d915d12fd0d3654383ef14e90cd6267857301010cb680d8f1304c2444a076c0ed116e27c2195d0f504be3bda188c47711b200c43bc42cba1fe44dc100907483ab34640ea428580ae024a13ec9ff034e2c3a0dfc59d037d05660ac8c9284e337946b182611b2d03260648b7701962cea0b8c5f10d0105662478f0104c2400a097c65710020b2c12440c78d062c7a00dc159018e008c00d839b025e1b6413e41498ae61efa097c02302b2031c00d839b04e2451ca16812e81d7348c0e9800f2419006e09782a9050a040c00d80eb086a05c4446814882e305c4097843502b2031c1428271003603ac0118019029216b40b9857329c654043df862d116207820b8c12f04e20aa49aa843502e2031c1428103003603ac011874f06560cb41889514865b031c01186c505f90cae0f1828504e2006c0ee87f286234bb41038fbf04b63aea0b8c02300990566011804d025e040c00d828502b20ecc3d4415980360a143fb40c7825e05641b580c7025e008c21c40c7825e040c154811903c60a14138801b0622388c3f887850f2a200420d81710e8a1a0c2b080c7019654945a14311872604bc08182a90232078c0ac80232aa249cc188824701520cac118868086570a1409781030036008c0268683018e1a62188c12f02060aa408c827110f20a1400d80eb0046219412685b10b821d3c02686eb09c21c44532814682b30564142c023025e006c0448aa701d60ee2138c12f0fce04bc1af8159803603ac0a4405980b22eb2097c01b01d60a1200dc2710656327400d8b410622008c044804d02b2560a00dc27106560c440118019193a560c0978c95034a2af40c6801b193104be138832b004601341889463025d0cae156831085af4adc3f3816d020653cc1ff82d7027a1822188ca3104e228a4011875114660c440818023144e0ecc026431182e61c9c20091e908560e849f2801d0b690c36054886485eb15bc22a42df81122d1a142c47901120d349d2401b8036008c02682ad02b32af464e81a516823354097cc890766287a00dc02704e2006c0f18023009a327401380891682146c00c872f03b605646408c97019a12a43c9812f1911078e16f8a1703c62ab4013828485bf06ac16f41e383c606b462342df83c62ab4142c089188e06a459741e3989a078c1428b2f01122ab415687d2850b069c0d28a17004e2ab2053cc310b221a6c62980a709e5056661885910d36141ca498c53014f029c0ac4195896214742b491ed0dfe1be40ca85b9110908fe39288ae8477095c69842258de6182a0edc32f03b5038602080e0833b16740ce42218b62121a10ac3db07cd06ee0dd8278842300d441b42058a0209e2033c07f00cd07e63e58278807300e413c41cd810a01fc0dfc291031105d60df86d501cd05be2df8515085204cc8a786870636060c1bf817482bb284423541598cb219f20a8c3430a6d05362f885eb0d9505062bf8b2880230034008800f08a1045e61781171c6a3a2408ec1fd1c95045e14682871c8503b607580ed2029040631c82210092127a076c8b716e9033e5288a1a818308bc07a82b6817b05bc1a381788177121c12640b9999a06a45a940a19a22044c595407ba76e532201bc551295500d6112884e80071a8c00182df006a00da02ec17f027e06641958a4503d5013e2728b4e806f0d0414280cf07e1007e654853d250d000e01b803500060d0444a84331fda3fe42648711045e4db47e080cf061a3fd43988bb506a62b3418893af0d921aca001c341104600dc01f8035112a013c07a807b000647f4094805d003e1272001c035000600dc027807b0682208c44a8403030202842b59287019e1ce484940a1806a00dc027807b01ea0d040508e69017211f411789b281730d0443740a1868202e41a8834f068629c40508a7881730d0453e834706a62d3458680a1845e2e2a03dc0f50682208c00c81590116170c03d8fed0b5239a40508423161902861a78345169901ee1a08019104605642e186e32a01013e44a8341104606040bf800308060ad42209093079e0e343db4037806a0d041888341104622540c0817f0806000c01b80351c5e02e402786c72126311440087b6809f22541a08823029a3ca419a80ed014200ac05e80cf1fea424c06089710eea1df405d84b7009e198c25d8ff302823fbc090882708ea01ea060c1f7142902f6219802729f639a40bc8759150902e6717889506823ca419a80ed01720ad421994fb1cd227bc3ac89f081730d0402ac6c90e2100de0018037015222541a088230806195c3a181ea806f0d04067909280070d0419a80351ff2225413c8ff5068202e414280031fe600dc7fb86af0bfa015446382791fea176430d884b107a1cc48ab40558bfa225413c8ff50d5e3fe405185d90682208c50f829f0e62455c42a885910da213411f832d0c323f041058e2f08ea2d2a01bc035068200dc3608310806f00d47fc80031fe6225413c8ff5068202e414285d9006e01547948311020655dc07c85a507820ada02ac1171f820e1c717820b01da01544b887750efa16aa02ac103028a0d443d5829d14ad00de01a80031fe6225413c86b51fe9000e44a827901720d0414280351fea013c00186ad01821ac47fb8055014602f47f78037180902f62f4848b233e)) (q (ReplayFast.packedGroup 6 0x6c420a854287ff048454e43f38b3617342b6887d29110cb622f832d04ae099485d40d18b3a03421f8c5711c2e39b417f8e1c87df13d40cc43e38ede008a1ecc6a3118237221c8c415036230ea1c3c59d09ad0a6600d829885c319bc1708e2111923364416838100610b861708fa105f23fc2170c2e305c23e0204ec09d11560e1c1c881dd17720aec5f390e28723316415d90e3108a43721c3cccb198a331c65d84a910861c7c40f881d0f4a0e4440b409d813a2f0a1b8c8411f95089e113882e865708140fc40318aee0cac132803084b30964755432d9dd2096478e432b9d923c5412c8ee0863b162c38a411194b606a408842fb95ba2d7a0b4c381070a0e2c0b442bf855e070c0d142bd883249e43f6424f98a2034a0eac1d50b0908de11b8e331c820b947174237846e39b417d8e62846f0b841748e84823b047411b405b80b6079c52d82bd02da28dc02d837914b20dc43fc83b10272166c261804d049e0f3c256424f8ad6147452d86f1113a130c361823f0a7a07ce3df80e680b728dc1278a43057629641d8871f0ae6296c37881f30b42130ca6f89fd068a013418e87d124de043c19589eb02660afc50c87fb02c21b840ee8da327f6159c618924100b6411a195ca5b0de2063c1f1431d8fba1fbc18e89eb07d20dea18ed1af07a231b450c424f94b2093c2618a5b077a1c9c3788a371862537c4648a1914a603944fe936303ba3cf439a8f430d723d02127c0250986093c52d41bfaa0e06fa15fc2bf003a28dc521816d14b20c740c291fd002e038c2bf92b9082630c4261431d802e2274267811f06f228a43fc8138857f455452d42bd99aa290a15cc5a10bda189c43440718b2215fc6e180d280cb01940388a6100d62bc2038c065189e01c41bc425d870e1b3c00d425b80360ed41f341fb84b640f40fd8e5c84b708240fe8e42823b047483981fb1d110476104811c847308240fe8e52846f40647e382031c6907ce0f98a5884030ed41dd82b908ad074631a881a838b0cb40e2826704c63b120e2c50f201107063a483d881734d1405c41b58ad64f8c0d9c70f1b7e1c420a5c75126cd044604189f281d700641fd8365114d00ee03b803b09a6097c1f98fbe8167166c2a040a5a4a6229a051c201041638aa03bcfcf2056080c71e403b9d963aec10180a480633f7c12f8ec880570dfc1e740098c8a12cc0158009029629a40188edb04ba3bda018c25f04ce4262004c02b01461914004803104be40d410781d30b5e467467d8f4680633b4c10781d3063a348a004c02b014600c421d85d10c8a06cc2ff80510bb600ec989830700ee3b6c12e864304fe08dc77b8ef900461b940048eea80ef00ac051820308ee01dc35a81c081471914051825f04ce426c1a890988147191477d8edb06a20974195403b8f5a1ffc3d3880508ee236433181c08057191484f8f01036a096c05190f5004629a41a8814b220a11dc015843b0baa00ec8868a410ea607dc1078fad20b6014407587a70166201408881c481d701442ff81b52626177c183823903a2430c004c2bd057e002201dc25b21ea0d4488285d500461b741f7883503a6348c7d684830b5e002c01d80eb10060c1c5fc931303e2416a1f7c47703ee083c82d85ff0c3e01de23b884b10a220143bb88d9016a01da1f3c3bb293d025e04b8f9a84ab087c12a43df845e0f7a114c229124a1c5a1dcc3b90d790f2e1e58cfd076233721e5c3b7075233aa1e0d20b15550ee64fd8bf717750e8607683b714a50de649e837913b21d6c4ef437993a60de40818407094a0f743f392c909f10de63e3837913b2272c4e889df074210cc1e489d707ba0fb411a8759216205e4360953a8743277c02683bb13a50de620e81e685af45540f342118ad60d9c06d41f38dba1b7c1e540838eae1cec52d873b072a006c04181f302060b5c02641f38e760e540f98a5f24da0e8437686350ade020c49e810300460f24154881103860d4c51188db0fc61e3c3d7888728a201a422a82110c1e55ec38e8a4c83e71cec1ca82a90e76020c0f9873b01060e54081804d00360b5e1d783bb149a0b5c3d842118ea2298a0f9c02308ea24f40818811013601c40e1835303e610dc71841f386f2040a041c73b0ae60e540b18bc10e760e5415483a106d61cec1ca81490206204410886350f22020c38886ef229607cc40691470036203c51142118e7620441d0839506d6040c1e085ad22962d2c108801b03860d141dc43c190220e541b581490ae6040ca7187130c5a203400d94f503860d146c1933907733f0c0ee8a2287431d4451f416386d615cc0918e512912452c92880430f22058a1aec3c905ad0b061608d6086a3348413a42f78b1e1634290852307420e8c20482d284c337c46b882eb1b9d0956111871683ab0ee47ed826104a905c60818cf903aa193408181710f2a0f2417b835d11261a042f6835086bb040c0ea879505ee0f2421c42f783aa040c432801d001a1e540b983c9086a060c0c486db1126166c8a3835d025105c60ea864d02e2040a0eac10303aa01041e4843705521b1436388930eaa0f0401c89a1297e192c324856b0e2e157437a81eb05ed0f060ea80410d8a137a0eac103078217c40ea82a919f10f0608184c519f10ee62c2825b04a90e6e2e2868084ab161476f82551d890e1e1c3810712fe006a1c9c3bb0f61) (q (ReplayFast.packedGroup 6 0x3642e582b681b3107c0488b9b0102008c56581b1082a29cc6bc8b91016b077460480b881630f3c5cd8573003205bc2088a1f006d02be5cd83d30822020445385570de2217404fc11d14e502461e78274811754041e38710810302041b68e29240500c62668030810300641b683350246048408d817f030215cc011809f011629a4117809107be38fc38885570aba1bc418a86dd243e48ec1188c110102165ca1e83c9071a00941c190930c8a46bc2f082db19fe02fc0318111016a082c26040818246048404f809106da08bc388923b0302006419a857307be0c541188c110b621bc404580812892144c6f986cb0082127204fc01906da0cd42b984dd0b5a1dcc5ca924b2a364c9412a82170242048c23085350b5a027c040818103ee0064011887b0dd607e43698c110b7a0104057944901562f6c288874501fa00c4a66811101e2180201bc49d002354ec009869b19b21f3c00891af0de21684555858d01b20f3c00c86270e46108499285730e1e287c07285910be617d40ed83d324960b1c2ca826d0d8202c49fd811b0242055c251811d08ee09f2008c0130f9e336406c83cf0572004450f8cd9155616442bf953b0d8251841e7829f04ea0064313872308421a5c01b924500e70b5c1b74037955615fc37886c30e463364039837508ba0e7c1b7800f05aa00da039c55319b22aac39186f10bf21c2c0398b9915d901ce011813b08fa43ec8a783d280232aac00980190c4e1c8c210953b075a17cc00886c12959004600987cf0032189c555872308420eb42f9856f0c420ae466c80d9079e287ca9d869b0de216542c6857f0b42015c10c829f0d8201cc14292eb0936003c2b1801082872aac2bf86f10c4e1b0ca9d8cd902861afc36083570bf20bf407b86a9001a11720a1c6f115561c8c2ca857f19b254ec0dc862708421b0c14f85f50e1e229c2b9818b287645cc9a0803681b3040c00c8aab0e4615fca9d864f01b214bc13d883527f5036666c8aab0026040c2c685a10afe04bca9d82b90d8200c2009c0d90026040c15c8aab0e4654ec3278143098e01020a1caab01b2004c08182b909a612ca06cc01302060ae426284df0965004e06c8cd900f2004c0a189a706f63394689839917364b242448299057646bc36f90db07d22d921ccc0d906f601e40098cd90286269c0bc84b1009905e60bc8d1319ca008c3fc94d9034a45545e843878b320eb20bbc1ab02f1004e03c80d9155616540bb80130eb618748d784e08027004c5b293010a7d004e03c91af00260e1c0bc417795561c8c4d386eb02ee0dee30e91af035a2f620bbc0d9053217d42d7953b15561c8c03c837b0b1a1bc466c85a119ca0e645b287190ae638fc992836d259205dc24443999a2646bc0bc87f922aa53621c3c1ab09850dee2f3852682ef01d415d83e92672411486b81fd1fd9036606c87ce82872aac2bf86f10d8617dc1be40d9aa7633643788aab0b1a1c8c3ac875d099203640118ce70afe193c2d093fb1c9e050c5b38d6508920a849f185732a02054c2448cbd0ace0aec1f486a509ce43520a1caab0e4654ec32786f1235e0e648aa817681b3050c1c391e119b2043c26486dd0eba1d64673807915561c8c38d953b0fd613944d386eb0a5a0efc41487ef01b211246b28b6705420fb41bd848881b346bca7d80d9089d13967288ae5034a2d9c270c013089d0e1e9fd8aaa82873364264875d0eb2339c03c82b915561c8c2c886f12a7616841c385f301ee0c0427f86eb0fd618346968539089a4b144d88cfd002604ac0a144c985722aac391953b0c9e040c264810305722aac25984df09a7134c08144df8372040c55587230b2a15fca9d864f04f620d40c544d38b2a15fc3a981868993010426284c78b22034c9fd862f0be61baa262caab0e4654ec00c80410b2215fc21b87110a4e17a426b44b787522efa15ccaab0b2a15fc15c8279031112c66728d1307620a6215cccd905722aac404804d04b62aac15c880909610ae6a9d8d25155616542c6857f00320ae426f865102e112d63388626896754ec66c878505f90ece1f38c8907663272258caab1b7633e2256c6e9053111de23b8e86892f00cc23bd13308ee44d2247c1030792125a229c6dd11f210ee0118471035210ec36f845288e311c46b2448d8b3e13a2243c023070a0f64243427f9f9a406413f8fe0890f008c1c683850cae208c20281ea88e31b7c988843a8077070c01d43c38556079a19fc2fb035206b453f40e9804609dca6781a915090006000855500c2165c05580e8832b45cc943897a824f04fc2d1801911f2049c0ca89b0840f15fc8f24011867e2c4c17882d50ace170436c84730b2e12d42848010832b166c09f87fd032a4c2423883c2814738ec10380a28633131c18c4483a2123bfc422910288f316748c4859302e6529a235c36d055d110e2968529021e110c95d4463879e09e40b685a30b3a1424a3080f70b160d9c601425f88260abc012420b9d8e097c7ee40e981d213b4489415b9c7a40ac6cb8d9903ee01dc105900302b60b1a22fc23d08c50bae175845f21d60b9c7de445f85fe0ba47d142eba0623e0c1758ff488a303cc71c443b89ee2d8a21ac1c308571a4c9c68b0c88470b1404d441d8b42168c9a584151171041e083837f27ca1d1a20dca1f03cd100e01282d10db21b5c35f87448803) (ReplayFast.packedGroup 6 0x276722815b1d7e12ec7f7408d80fe0094001802d06ca0dac8d784130ae602042d1872b002600ec381802302ae4fec3a286c1011a1d6c0d78a05144228fc0ee8370811b15cc2d18003005a1c0c099816d02ae06142bd856708ca004c1b2807f004a0dac8d7841327f630c44f68745197a4f6c13c887b23ea547c36093d7018a020439586ad0dba008c1d381e9013a0dc2009c03b005a0dac009407f810200b41b582af007702ac0018081007617d40e98024807701fc0558573003200ec3438003005a1c24381836506d60204011802502e64624980939502c21cac09a93fb011a1d8415886c105c1023643d810d189210641d2824d001a1bec91d80b0810b39141738f8f0412386203fc019005a02ac03f808502f6092c01d810d01020d949aa8155011a000c19885730d0e1c0c1b580250a921734413835b27f606142bd8567016233643b0838109e22c72058c01902f6008c20c83a501ae02c40e18a72816310646bc8063202e3f241458f30815715cc00c803b0d0e000c016870306ca0dac1e793fb28ee027e50f849c8077000c016836506d602042b9801928f6055c0b7803b082200441b5836507a610440018709010215cc02b872b013d015e6f58d8b0e9a351201dc003005a05fc00c857302de055c040947b0e120d941b5802500ae106401d8587074a21e469d8a72807700b41b58365000610640128123030205fc0ab808128f61c242b980230e5602ac62283a50da652fc01d8a72815751ec011855529ea0c7462a85f314e6070c0318d8c80af00940c0817f003215cc0b7815302ae000c040870306d61684393876100630ac43608116805b00b402b80310de24c9400c8027010200942e482b08063015c37893250032000c2f385f7005a009c2b9816f0062104202bc02d010215cc5fe805701561bd471f813726a20cea055c057004a00b41ff80190ae6000c040942302de009c011849d14e60afc058802280af00b4013849d004e0d22018c02d003215cc0b7802703be0a82016c003010215cc070802d055e00940188121030205fc08d812329ee015c2d191af23ea04cc29a8367087a104c05580c280af020401682af000603840128031024653dc0bf8181024202d452085730f7e0064011811103be105c1e9841d03de22cc144859701de29cc1bb891101561792018c081005a0abc01280b5000629040708573004610a40ef8400805b000c0408103101a02d4011802d24061b24987402d886646bc0818003010202d40b1887b0792388c4068b7901c215cc090802d00620c5411890930c8a268c94583090dce2d4a018c5e70e021b143cc94f50d16015a016c1030006058c43d83c91c4615cc2d6802d02ce4c940b887730d9200c2070c573016a491405cc0190b9102d60408013014b0acc081402d82ce157c01685ad02be00641e4859d29121daca7b84af0b79004e04082b680070204011801302064ebc1b582a52a021c442ab86ef105e02d441180a504820f240c0817f0382000a052c01900260daca8087110c5a0fec0118103010220bc05a88230dde155c15293af0149000e0018644816b004c1b595010dde2e545cd91470fd102961e4818102fe0704001875f0c89022e0ee8488806b15d401a82ff05ce413a01acf9305d23e1a009cb9b0102004c01280b5106a022c01a8227014902d60098173004a2e6c0408573016a060408d80b90712451c1c2837f195e041c37791af0e26054c0ab80e10d8a0c82070c49d0d160abc36481168173038405c8013004a02042b9802314e6070c075855d0e1e1b246c940eb8046004c0128081017229cc0e1813b01d615cc0708b93016a04840c0817327c62e6c0c5871102ae3114a1c803a8317006431686352a7207fc48d865f0cc20e04031820b204104ee07080b50302004c0b98025010215cc00c80230ab2155c2c1858d080a1c3c15786c902ae05bc08bc00101f903ae2b980e1017202d40908013004a4f8c040802314e6070c08b80eb0aae1b143ed4117972600642ae85870e1e246c31a95390c8e018c6c740eb8046004c0128081017229cc0e180e1016a06040b98b9b0ae600643af8441055e1b1435d86c702ae1cac6228d7902de03ac43384190bde33fc08b901f04fd04260418a6e81c3127405cc013004a02042b980190b960ac205ac01302e600942b98019004602e40848687231202d42e58bb101c20baa05ac57301720064009802502121a1c01188231736020453981c316462c9c1638d79016a15d2084c081055d02e6009802501020abc2b98081002600941bf8cd9235e12749f18b9b004611e453981c3017203640078085195e494c0258635112103660118a73038602fc429845d00c6405c81084270cca14ac1fa8d7881733444011889305a6003ca42885300c6405c81184270dbe02e4057cd1707ee2d9a009cb9b010215cc1e780af00260b444dd82f102121b842d985bb0b821bbc00b800f01d60364a91849d143e1e6206cc0810ae61684201856725c218f2009c091004602bc5cd80810ae6006406c85cb00261fd40118823003205bc90540d9804602440578b9b010215cc00c80d902de097c8d740d98362105433a40af81222e6c04085730046107c0578769159629cc1c880b1869e0d1405c40af81222e6c04081570162229c3788acb015d02c6058841f173602042b980192706)))) (q (q (ReplayFast.packedGroup 6 0x123c001801f100d035e01180031a22044c061cb2b0eae301a046c0190a7a15ac0f94035879200560468711006a0054057c3630001023601a8025090e02341168000806b00940018081105e1c44000836e802b0e341c5838507020064011891b006e0054046862d0c4a0a9420288230302197a00ac38119b201740128385071a246c0018019004600546bc80350ef604f432983fb01ce1c3c1be9187250e16740be867505d602fc1ed8665015d00d61c08025070a0e3448d80030e220dbc00a86570a16336402e80230186091c3268213006a15942ae88bd10e60bac05f8b8d01a719940e44035870233646bc80250cae0e14011870f06fa15342b788bd10e619d401a845b00c60c3c14690de8187000c388836f0032039c1098224802b030c2d885af0702336402e802500060e341c583850046195c6bc824d002a02a40fa80d3250e0df42ae899481a719d401a830f05160a347a940c38b6216bc58b8381006e009466c86c110921aaa046c381010b000c66c94b90939015e00181b2808b1274022829f03690116012856b0006127428e8d79008a104c41d805d053e09d4539802d06de015c0ee8be080bb30243034045893a0644012859b0ad6000c28e83170dea29cc28f871700ae0b1c0228325027e08f408e8a1f10ed015e53980250b3615ac001849d0b464c1420b8deb1b16015c0fe887d1b4e287c9cb40458ad61bd438b859b0322127418b851f14e609e400c8d79004a000c28e85671402021402286cb143e09b443b8c2f00ba01dc14784f5091a0394103853901a602fc04682831fba12ec75e408d9d7612ec7e4408582da3a3c20b8c2880bb07ec6bc802305060a1c046811d082e0c6c02e80850a72034c05f80c30472082425d8e4c818741e425d9082811b37fc1048ed680bb04fc0b683ee808b18341e24007893a0f3c00380450dea1c3c011862d0c6a550c18d805d0af6162c046845b00c60982046c6c928c101768e5813f02da066437a85a3027e159c38786350c5a011400c800300c24f5c478845b143e09d433f809b0095001e1e7813f229e0c6c37a870f000e1274023c2790302011437a870f0006008c31a805d0a46162c094804709ae018c6e78d8d05d237c202ec003008a45cc37a870f0c6a04fc08786170b46159c47884650ffa344405f8e5b19fd011637a870f027e168c00c851d135a23e404689b100ba181423f83cf024e11cc00a8210800f011400340b58f2a0752059c75d07c902c61dd83b51a2502ae31b83150bea3082050c2af1032087c454808081170f4491083d28103088c650403b88660ac4012803b00261c440018433004601f4389856f013a02049c182d108fa228c03a808b0fd5020601d8711086601f4389856f013a0e5c0098b95000602048b9943b092902762d985bb0c7900ee219800306de000419286f5000612742d091550c3a023401d87590391023628e856b036a2f7c4d64031800600c41b74081804619bc18d82f280ff127401b840f0006016e0e487590e3100ee0bc8d0c80630f3c000c02507920ac40018001002600941e4863f065e008c21a802507920abc0d1802d914a29ca000c02d004600941e48003055e18fc21581c303920d040b9832f0dea00041c683810cae00c448e833f0cca36646cb901b03d6265421380a11f0500c6119802507920abc0b98023074e196c36286c710ca0c341348015001a03f43dd93230faa1c3c36e837304e500061e4832f1af200b40118025000618fc21581c300621b1435d86c7007600046bd8d9b050e0a0c6c586fd1aed00ee001856b0e1610ec81440018dea1f6c32d8023004a070c1a083c9055e18fc0b983a70e1e0b1c36e81bb2312167408783050fae1ebc3de8269000201a407a820d051e0a0479b400181fa30bc143811d07060c94000403187920cbc6bc802d0046009400182af0c7e10ac0e181c902e61bd400c803b0e62199419f91890b3a51a448e850d01ee26a4196868b18a2011c2c587090e1614ec3658481006100ee7f18d991b2e00ec38686bf058e40bc1418fce8077365c6cc8003085600ec38582c71f9e01dc14080f51e6900ee001837d087640c2016c3c90006009431f81c9065e247c41a8a410166206453486cd01a2114c58b88a1067e1994031913e80270eac13a4003802600b4ab4813706ca38fc37a8003010215cc00c82cd07e63944249804302ca502419d402d80060204009951306fe336401283c9055e544c1e48025243e003ca11813106fe49e436a810b00320494a5f918901b21272009c00300260204520401380fe0094009803b005a0d941b58411002204440d781a702962da2009c01300fe09e401d8003005a1c24381836506d60d0436e80810ae6006401185a302661cac01289ed235e47d40b68413018a02340b0810f0242046c0c0867f015647840588a8b0e8211946298513013a016c0d78ce119c612fc4218cde80b7016c3ad8a4c813b043c01180b5013a016c09c875b02a228fa04ec023035e027415d8cc7198a502c221409d821e008c1d38303013a1f645e48bc5106248aa05ac023074e1e2c05a929a8163478408783410dba008c1d387450d824f74160878b253602c405ac2bb147206bc66140b1948e06bc66f40ab830205b48fa807f004a04cc2d1801304f200ec001802d0e060dac2b98463063a31442b380d309e9) (ReplayFast.packedGroup 6 0x40c15b8001001e00bc02a80190d1101560818023093a29cc04380030e220154061863500d6013e04d94cc805f003c0008103003200bc31986370c5600941f1849d0602199c02f815d009d017e000829d0006040c70a404f805e0004117863702060a74261800f093a1da40119527299a03cc493402f801e1c4200bc0a3002d00b67fe905303fa43f200bce3b002e2dac7184017841222b2007c0010206000c0278a1f053e019400791e1002e07443c8863509f61bc4022401780ca003c8f08001009e0a7c50f800304f2040c00c809b002e17249228019009e000408182790006287c14f8065001e478404d80170b922054008873b004a090c0bf8181021e1ab436e80150046152c2a9856b0a6608fc0169193082211f40ca84db0d360c9c02f85cf005e01c473b8e711c0638c40738e5680e3008c1dc8a5d019e0544025c75b176900bea178c2f0bfa1904347886310c230d44269197107a18640e5804b005e22b2025ce711c061114225402d83e24d0406c40178186021c05f802d14e601ac73b8e710976380a007c065009e000414f8a1f004a000c08180230096544c8d486f5002e003c3c8809323ba4edc03880c3010e29cc14d8d1080e30004001810305ad012e000829f143e1ab40128003020600640388791013602342e482d70002000c04d80710e2e15ac1ba804b011a004413c8103002a008c208847d01d20b24447807d012a03fc5ce87df090501f68e58023003219fc289930e80e3000408180230dea1bc403e805d1af208542a14065809e000403293d700e103a60f7936301b316bc6c8408d8002040c01180c3010e00b4539806b0cba38c41738e6080e30004038804e80cb0194038c1030006106a032c17f04f21674a4d8a1f004a000c0818019006a0d9c94381950aa6174c38b86c90339013e00082790206006424e8065030205fc027831d00e20adc45a808d0c42093a046c15d248100d60128279020614e452a803480e3060418e817f0206127437885a104f201c4a33924102ba2f6c1df860d06161bac2a989b0809f00941218103006e1274001827923c23c64027829d011a48a402d408d80ea1fac0118411091211f43ce81dd03da3b4c82a84bb20b5013e0c0849d0de200dc001801909860b5c0f38489056e22d402792410cce164431085e70d861dcc28c881509e60652027c17f03021684001801900461d041e2843d250e45cc277804f238619ec01f88bb054603c48ed40658002040c24e86f1004a000c00a801927f6490403282b705ae079c45a951327ae474c43d86a52612023433d917d0aa61c5c1ef863b1caa012a04ac01500460b242368281111d02360118979261d01960008103093a4fec92087eb006e00940018023053a01d402d840f2a26122423e936303ba223a000c08d079e019400a80230c8a00040018095015a33541e180bd81d21d6405e40ad8046030c1a3805c812b01940468003079e005432280010e0a0c5c1e185531acd00060018023000211f2046c4330022019421980ad0792023400a8023012a1f9c8d7864515520d141a98acf07d62b12056c015134502561e4808d0866019404a82ad00060054011932b13d21ec40e180ad127a03647ed82350ea22ada06cc1a7069902b601181c3002a0d4c7eb82350f35025600a8023012a000ca5a83530c89023621982a900060a9c0088498810706aca5a406580ca0364041849d0462071a041c3cf00ca0aac36286c70d761104041808d0a9a157438b408d810e000c06181730032008c0dd8205015a184c1628cff00da5334590930e810f296c3ad8108810717b46c8406580ca0ac403286bb01062024920408380ca008c53982bf000600b2032c433097a021c36286c702e2006425a866d0ce2008c1e4808d03863b2403280190006108a032c0230386005400c84510106288c00182c506f2293c0328353046a395a046c003011a0c542a9914f2655039e25d823a81c3000402b40db8032009441684b90d8e05cc1e48015297e15ac1fd811f0a7202349f08b97015e036c90f82ce81b30aa412040ad840a17b4056832a81a700640f394330d4d02ee00181e6815b0234a6b408789560aba02bc00306dd00e6001825100ad00d600c8210803f18b438494d718350056136801f002a0f245f84015803e0e7432683cf071a00542f68039134207e42ce86c50d8e05a432b88650a9a15742ad84d1001a000c38b80af06de08ac6698c51239e118200fc01f006a021c69087530fca17d400680ba810f195c043801f071a0e2c1c08aab000602b44ca887b06c20934943801f071a195c1c5899500060e041c280231af2035c0698fb5261a3c8c057828b06de084c7c840d39af20e341c0838501b235ac0b4859d017e53ec06940d98046070c1328a731d663a74756828b05b63aa41098eae815b000c00f838107160e3432b8087155602b443d824d250e035c6a68d7304ca35b2056caab0b46000c0118dc1093a03640568d9881b3000c2d18579239e14e40e4842709ae199417d40ad83860f0c53940878792007e0118749079e10dc219808701c2007c7118249100203642d885c1015a039c154884719da251445c40e7886e01042ce8c1109aa283c0738c510309039e2d8844d09160c52070c3cf08660f7200fc01f01b3388c12485c1003a299a00fc437010e0f8c011882307b2)) (q (ReplayFast.packedGroup 6 0x405b40d98002500206bc00104a5034e000814681a300040c640bd800215f205dc00103a902be0008b6c815b000496540a3800225fa050c0011049027e0008546812f000404b409580025102049c0011a95024600092f2811b0004348408780020782042c00122210206000906080ff000417e407d800242f2039c001031101c60008e7880db00041d1406b800210e2034c01b196d016602c810300820eec3ac829880b301640348ad7004e0d7c000805900d22b5c64781030fce26148fa8133197e20e40358bbd26ba07741a2836b2a2901ae034805915ae05b444182a905b901a602c806900d60b7c000872d020501ae081806d158101a60008059020601a4013872d158101a60d3800100e2040a02cc1a500020514081806b00b201cc68c873d1a4617ac1b486b708720aa4203806880e7040c5a38b5900db0ebc0204059800201ac081806d00b21cb45a34059800201ac0d5806d0cd60004081805900e31cb451840598fce040c3ce82ad054e07b402083af095a321c0f180590eca08d40ee903f034232da036c103191e2d643f38cbf007606ac526879d18ba0ab41538339177a07b40e181dd1f9d01ae000817100d619ac5ac406b800205c4081872d000219ac5a34069800252d441b87110ea6178a032c00114f61e240e2405f85b20bb406f8fd480b700049394057800206fa02ac2030621014e39186f6809b00040c181890af6067a023c0012aa1011642b826a80830004026403b800219aa01cc6bb0e8900d6000946280630eec1da845719fa070c812901f1c710076000804d07c200aa006c031093a00dc03c80010de21684158888b0ef6004c32b846f0e82194c006801d132a0e3c48d852507fa2202018c00105fa0204158402fa9062d72015c3bb1ac90096000827104c6099c6a740238002061a00ac36b08d5004e2c0858f02e604ba005c00b0e21003e00083e08017002c00086c9028d002e316863703a500260008d18800f00040c14003994e06941aa93108003000c21b800104ea20641a880130e220aa43a9804104820342001c001000e000c004849d055600c4009400981220002001c00104ea0f3c197800f19aa002c0018008801f000410f80568013000413a8819039e001c00082751032005401181d3055602f4004400b800e000413a85f10eaa0aac0e34007800209d4003800300a9001e0008275055e087c10782b506a229a4003879f0d8e04040018081276e10bc04380a1018633fc06b919300da02b470f4007800209d41578081002a000413a8819055e087c004820f06a21d4c2fa85d70442000c9db8175015a464c0504001800210dc003800f093a287c01883ce800f000421b800f004a127435680870006030c003800b00020d0401183a7053e015c539806b03ce550c8e986fd063634441f881130dba1c249748dfb1c3217ec7124025879e003c24e8173004a00ac000801500320abc11682130d7602ec8a785530ac61594607831f0c2a041439b40258006079c0078007002a474c012402b80560004157800f06c603740038015239e009606b802480570004157802b001e0d8c06e80070046127436384190b4646240dd866e804b10fc017826504b1001e02d800f0006127401280010076001c13c83cf015e0002012c0070cb6043c00780010b4605fc0c080250862000c01a84090706127402b8637008e165c01c85530ad615bc6888cff008a0cdc0298194808b129c8f580be80730004218840900ae003c24e8637008e0e0c01c8044808f155c3ed40458002015c007849d0c6e000c06185a304f2002c00c83190d8e0aac24f83ef010e33fc2b3806d0de61c0c37789ad0c8e018c7464039800210c42048057001e127431b800301860e0c2d18279001615642b18197181e0c640dd84a10556132c67f808700da3a441e68f68806b000401284310666001a012c001086e001c13c83cf229e154c2b28007000204142d1817f030215643af954304f2003c00a8085093a1a04607819b074a1ca406d40078006000421b800f093a00540038039000210dc007802503ce117c018c2ab01c100960008437001e014c01840078072000421b8181001e009424e8a1f053e526c02b81e7027e06542b58035000d00e60008437001e00e424e8a1f03ce000421b8039001e127414f8057004a550c18d80450e121c340234045800210dc01c800f093a0a7c02b9543064604fc50f8087018629cc035800b008a065417a800f000210dc05f800b2b3a018c7048e3703fa393201cc001086e003c01c849c806300c40614039800210dc00780c3079e02bc02b82ab006306ac043400b8072000438486dd045600c4000822b086e000c034800f0682008c02280c3093a34446588a1f022620cc975809b0ee2053c0f380d3025605b400580430332302c0714031800210dc01840398072016e21b80008073016c0078003000208ac04d80390c6a127202dc00f013e0004115803080ab079c66a83ce801f000400884310006003c02a829f143e01ca02ac00f000200442188003079e02bc66a803b8786015a007c001001e00442188809056a490400183cf0326016a017cf9704ae3ada007c001002210c4001800f00fe0dba007c29d000200442188003098605dc3ac844e80030004081800f005e01540018b95143e00dc01d80f922fa016a02ac02f0002) (q (ReplayFast.packedGroup 6 0x9401394bf2852224c50f4027800e048c0908019088e009443d857317fa0a44039857f099e015c03f80270e0200d43c88002804f002c03f8023004e00dc122883f07a6104401682cb069e121201bc00b01c2080402040278016287c9228026806b002c43d80190bce1bac04e8a1f0b92009e0748e22804b028c4dc91468047002c0258bb2801b15cc0b740098b6e0e6a002c05100a9000e00580030082009c1da800507cd000e005849d00060024920859500b50026005800900061d643ae800d00762d9a006c00900060bbc005875d0eb2063c24e80370e82069c26180690016000c2ce849d00f215cc06e804d017a16f2004c00b0012003c689400980161d6c020800305de12c2002c0350007003c005806700da3594005800900820ecc013806d19ce019c24e80030de200dc207848904ee1fac15d800d000a0c2c3f08dc7117e542c227829d00e90016005800509390036005802700da0024673849d006e103c24482bb00ce09dc03580031762490439182d1000a430c35890c48013002c0368067093a00dc2068d648007002c01b849d1e3200342068009004e15ac2b78573008210b46b284710006025439a913d0cee44ea006c00b004e15ac2b785730aa6010425b84b10eb200944d340098016009c2b785730aa60104a938511001212dc2588759281a3592004c00b093a15bc28886f10ec21a74011800b093a15bc28886f10ec21a7ca93808f012600240068711053a18f2004c00b2a4e12742b785110de21d8434f808f012605cc34e856b0ae601e438394d7010e025c022829d00121f9204bc00b004e12743788761013e025c94380d70539024e0058027093a1bc43b08037081a0cbc2b7857301261c1c2fa809f003a0a7204fc00b093a1bc43b0832f00ea4d8c07d8016812716cc388863315f6028c8a3809e811f002c24e832f0ae60dbc385800d0539008e005849d0cf217b40118230810715fc2ca807280cf01ac3ac800b00ce12742b986f101062d9c8fa8133009a059c06093248107002c01b818f08920a8420840678016019c261849d006e10349b3806d8eb201aa033c00b093a1bc43b0832f0e4e15cc5d88f1900f201040238173197a009c0338769264a0ffc5fe88b110f6179c5c791a309c601b43528611048a22641dd80e118ee2634176902080d7002c24e86f100d6020c0478bdb077e011c37580672a01023e00580410962002c24e8037081a1c62041c00b00821274378808280d7002c24e86f1008201ac041c761096101ae005849d006e1d04035800b09620102035c00b006e103438c800b24820cbc01b840d16ca069c26180410ae62ec4035802701620a72035c00b0ae61a7c0208d130e6a1bc49b18c6520fe14140338bfa80d3002c6b2400580d2002c01b804100d606940d5842d0986020c3ac8b67081a103c1d980048107002c041406b82d61d640058bd915c901a6005849d00cf002c1b2848906da01d402687eb03ba1bc43b08685004600dc39380270dba0f441a081732602269c02c806700da284c217807e80cf002c1b2848906da01d43f581dd006e0f44119829480b301043e087c30c461e3c18982e30a590136005836d06ca008c385803700f210440b782b68047002c02c8041006e10b4011863b009a019c1b7840b0eb212c2033c00b009a0164011863b008210b40348036809b002c02c870d004618ec03c8387009a002c1b2803700f210440b783c0809b002c02c870d004618ec03c86310c52199c37885a102e6016c5d8800d0042013426c84691abe01fa011c00b008210b4035808f06ca122401380590046339c15d800b06da02741b282d100ea1224386803700f21fac208821b03ba05bc01d8519208d008e005805900d60db40118041085a1bc401b80790e4e33543b0821b084a11243cb8afb0d4a019c006802100fe0914267408f8016009c1b6836500b2010401b87590e660eec258817305de4c0410d8c65012a045483d406b80160104216803700d6020e38c840d096101ae02c822d0016010421680370eb201a66b2840f06dd016600580270de21c3c2b9837d181e0eb4020842d134e01642588759004b2b946b2811302da009202cc00b004e335419781e7003a0012013c00b01660a62012c00b008210b425889a700b602cc78c83cb0eb2119c2278d65281a3422005c059094a01641ae800b004a009c0ec4025855a002e005804100b2040c1b584a506ba0e4c03440238b6254d2005c00b00b200d40b8400b8016040c0478657037a01ac02082a900b2129406a896102e6167404980250046135c2a288730f6e031c1238729010609ec8b08c50811f035403f408381920e52035c00b0552016425280d502060e5403588890c761c4448a808280d71464069400b814a016406a8103001601ac0b882310cda1b1400c801b07f64c9438b856b29ae025c943824d015901ae081800b01aa006c076814900d6023c45880e100820bb416c8ebf04ce3fd202fc64500be0102076c041003601644b083930205032607687510191002e38886c50015035608180d5000d02b606d80ac800300040a140998002026205ac001016903de000887481e7000412e40f180020d62077c001046d03ae00082f681d3000415e40e780023e92063c001018d038e00081c481c300040ac40df80021f3206ec0010399036e0008140816f) (ReplayFast.packedGroup 6 0x1740018001001e00840018007002218d42b780470082006c002859f0a0611544428009001606ac01c84fd001a0ca448f834503ba3f2c82b82f902ae3e32004c0430ade1bd43e28e3f0e1e00f414240058042000c00380110c6a014c002800b1c7e0052002c005008a004c00480388027001c008801327d500160108017035600e402381a7000a168c18380cb0006006c00380110ade004c0208133235e13f429883d10056003401d834503ba0064254801d005e1cd43998059052608cc075801f108611942b3865521121c0c82d401f904212fc3c782e30625007601487c90259005e001801b000e004402083bb003a13f401b4015835600e2003c0030002005400b800502da01042168013000600840d5803913da47d40448045018a007c924800d00de001c090811b0cfe014c47f805b0031007e8d7802b23ea15cc0058003003e492c928836d0da20cd48a380ab297e0a7c054805e803f1b748d783d123ea031402281330042168c23a8047001a01bc0ee834500b20a4c11980eb003e1c0c8a585a70b59007e022857308ea1ecc2b3805708ca0064024847b0f0e27d200ac017000a168c00186f5027e00cc00a8021035600e42b98b9b1c7e492c00f4017834e008400ac0010005001661c80048027012c3ab875b138d00260d58020800b014401240018012287c1558001000a00b401180650d761b1436380b5029a0052002ca1f0556004c00280f700fd00160098a1f00020024155801b0232010400780470776009401783f901c6005c1c780051c7e0d2c10e82cc8027002450f82ab0d8a1b1c01392fd10ca193400986810bde006c020806110ce08c407380308027167400991f6804f0aac36680010012009c00b833d00c1009e50f80410002002400d83b50776009c012802f07f202ea00ac74b10fe125c00a402380aa013c0264009943e0aac00388350012008c06f859b000e287c155807f037a1fc41b085150c7e170443d803501e50026003803b143e0aac00487550a2a00fa011c0630f3a0aac8be813f03da15948fa8083000e287c03386c90ec61b043a2883500460032033d1f523fa001c0b68b370119018e36380fd0d8e1b1415580f501be1e7401d800722fa47d42cd92f90aa6158c0db403f8d8e287c03180f523fa05b4003803f0119018e07e931b0121018650f8005003500262db85c50012287c33c405585860f5402640218042015402ec001000500863ad8020806705b42cd807280430424030837900ba28fc01993ef077a04cc5268063146200841a182bb00fa1d9c3f4406380c60184073837880c701841bc8033000215cc9f7826f006614d49f74061835a00ca02ed15527de00ca010c02107520edc526400b80160172018c00b006101560058a5a80a7002c68540518016202a027c00b08b1013600583d68097002c0f240498016018a023c00b1af101160058d108073002c061403780160aba01ac00b06dd00ce0058a58805f002c68b402d8016105a015c00b0825009e0058c66804b002c5b3401780161062009c05b0b1234840098016804702bc078802304c608e2011c0f1015e01dc13386a11bf90086a2d8a30803b002c2274019801602fa00bc0990121005624f80118016000c0008cfe801b002c539400580160072000c00b000a0cbc000825b00810006005800500021bc400c85c90e2e0d9450f82d6800b000437880190b921c3c00b80050046011c43d8a1f0082008400d8011001a04cc8fa8cd52a3e0054920857f1516479406c8061099d005635d807e801b002c00784490742039420887350e4e1d8401c86c11edd001600580410032000400b80210de2172438b836d06821c3c36e801b002a0ed41d983bb08ae0034068800518ce1d846848d0f16ce022c0ee8685019a016414b40238016000437880190b921c5c00b836d0e1e0124a3d85f504d608a49db807b29ae26ac2dd805302e6021a010c00b0de230c4053869b0b1a1c9ca9d84112aba12348fa40178016000437880190b921c5c00d836f053e0aac005844f07760102000c00f0ade15cc2b586f100023354393876118621a1400b800b03ce02dc01082fb021e008c012800b15be1c845704025801606945b0881316c5008e005802e802f002c0008cd50ae6006c01580408003002c00083b30081000650f80010032171c2b785730a9e008c360829f2a76490404d87230142005c3464023801600642e385730de20a7c16b88a6802f002c2b9856b00361c2c37594c90b5e0a7c020919d002e113c1d88bb88003000433980230e161c1c35d8d908047006400086730c4e287c01240018016287c00d801900460004012c00b0ade15cc378801b0032172414f8711114e033c04d831b006603ba011c00b0ade15cc385829f019e013a002c005001b006400640058016001464081a9167900160038121028a008c0128157004e20d40eb891f238e50fca1185af0b66451c0f780050f1a09ac06d400580160f4c2088491000a0b94038808104060212002ce6521a6435c777904521b212ec0024027804e000c00580b900b9009e013800b114e1bc402e4027800e00940ab857300461c2493c8027005a002c3fd805c805b002c07893c500ee1cd40018ccb076a287a013c0070246009438194bf0da6000c005803900b900962b980070032048c5fe8057088e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35080 : (runProg 6 (evenMask 217) (s35080,get4 s35080 0) p35080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h48 h64 h70 h78 h87 h88 h90 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u46 := (R u64 (R u48 (R u16 Z2451 16) 48) 64)
  have u44 := (R u64 (R u48 (R u16 Z2454 16) 48) 64)
  have u40 := (R u64 (R u48 (R u16 Z2455 16) 48) 64)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,Z7448,(R u1 Z3 1)⟩,⟨Z998,Z4793,Z998,Z998⟩,⟨Z1602,Z5444,Z1602,Z1602⟩,⟨(R u49 Z2588 49),(R Z6718 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z175,Z3878,(R Z7554 u40 40),Z175⟩,⟨Z1160,Z4931,Z1160,Z1160⟩,⟨Z1867,(R Z5588 u90 90),Z1867,Z1867⟩,⟨(R Z2785 u126 126),Z6852,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4262 u90 90),Z7746,(R u1 Z414 1)⟩,⟨Z1328,Z5053,Z1328,Z1328⟩,⟨Z2079,Z5762,Z2079,Z2079⟩,⟨(R u124 Z3080 124),(R Z6997 u70 70),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4546 u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1494,(R Z5312 u126 126),Z1494,Z1494⟩,⟨(R u109 Z2317 109),Z6310,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3378,(R Z7196 u40 40),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3683,Z7470,(R u65 Z30 65)⟩,⟨(R u88 Z1027 88),(R (R Z4824 u87 87) u126 126),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u64 Z1629 64),Z5469,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2653 u60 60),Z6755,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4024,Z7594,(R u1 Z195 1)⟩,⟨(R u88 Z1241 88),Z4954,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1887,(R Z5624 u90 90),Z1887,Z1887⟩,⟨Z2834,(R Z6892 u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u78 Z496 78),Z4338,(R Z7782 u40 40),(R u78 Z496 78)⟩,⟨Z1390,Z5212,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5824,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u45 Z3121 45),Z7043,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z776,Z4588,Z776,Z776⟩,⟨Z1516,(R Z5336 u87 87),Z1516,Z1516⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6350,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3495,(R Z7242 u40 40),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,Z7512,(R u65 Z64 65)⟩,⟨Z1067,Z4848,Z1067,Z1067⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5505,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2682 49),Z6791,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z272 u14 14),Z4080,(R Z7691 u40 40),(R Z272 u14 14)⟩,⟨Z1275,(R (R Z4989 u90 90) u126 126),Z1275,Z1275⟩,⟨(R (R Z1969 u40 40) u46 46),Z5662,(R (R Z1969 u40 40) u46 46),(R (R Z1969 u40 40) u46 46)⟩,⟨(R u88 Z2876 88),(R Z6936 u70 70),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4408 u87 87),(R Z7837 u40 40),(R u107 Z558 107)⟩,⟨Z1413,(R Z5237 u90 90),Z1413,Z1413⟩,⟨Z2206,Z5994,Z2206,Z2206⟩,⟨Z3252,(R Z7089 u40 40),Z3252,Z3252⟩⟩,⟨⟨Z883,(R Z4716 u126 126),Z883,Z883⟩,⟨(R Z1543 u14 14),Z5373,(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u113 Z2515 113),Z6436,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3538,Z7400,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,Z7531,(R u65 Z127 65)⟩,⟨Z1112,Z4875,Z1112,Z1112⟩,⟨Z1781,(R Z5543 u87 87),Z1781,Z1781⟩,⟨Z2749,Z6829,Z2749,Z2749⟩⟩,⟨⟨Z348,(R Z4204 u90 90),Z7716,Z348⟩,⟨Z1312,Z5015,Z1312,Z1312⟩,⟨(R (R Z2020 u40 40) u47 47),Z5710,(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨(R Z2968 u60 60),(R (R Z6965 u40 40) u70 70),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4468 u90 90),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1447,Z5270,Z1447,Z1447⟩,⟨(R u107 Z2238 107),(R (R Z6078 u40 40) u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3319,(R Z7139 u40 40),Z3319,Z3319⟩⟩,⟨⟨Z958,Z4750,Z958,Z958⟩,⟨Z1580,(R Z5422 u87 87),Z1580,Z1580⟩,⟨(R u49 Z2531 49),Z6582,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3575,Z7418,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,Z7453,(R u1 Z18 1)⟩,⟨Z1005,Z4801,Z1005,Z1005⟩,⟨Z1610,Z5448,Z1610,Z1610⟩,⟨(R u113 Z2605 113),(R Z6726 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z182,Z3884,Z7562,Z182⟩,⟨Z1164,Z4937,Z1164,Z1164⟩,⟨Z1874,(R Z5598 u90 90),Z1874,Z1874⟩,⟨Z2796,Z6858,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z446 65),Z4300,Z7759,(R u65 Z446 65)⟩,⟨Z1361,(R Z5195 u90 90),Z1361,Z1361⟩,⟨Z2087,(R Z5772 u126 126),Z2087,Z2087⟩,⟨(R u124 Z3093 124),(R (R Z7003 u40 40) u70 70),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4556,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1499,Z5316,Z1499,Z1499⟩,⟨(R u109 Z2321 109),Z6318,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3413,Z7205,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3707,(R Z7477 u40 40),Z35⟩,⟨Z1031,(R Z4828 u90 90),Z1031,Z1031⟩,⟨(R u16 Z1637 16),Z5477,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u124 Z2662 124),Z6762,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4042 u126 126),(R Z7599 u40 40),(R u65 Z232 65)⟩,⟨(R u88 Z1245 88),(R Z4964 u126 126),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u45 Z1892 45),(R Z5631 u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2838 u87 87),(R Z6903 u70 70),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z509 u90 90),Z4356,Z7787,(R Z509 u90 90)⟩,⟨Z1395,Z5218,Z1395,Z1395⟩,⟨(R (R Z2176 u44 44) u46 46),Z5834,(R (R Z2176 u44 44) u46 46),(R (R Z2176 u44 44) u46 46)⟩,⟨(R u109 Z3150 109),Z7071,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),Z4628,(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1520,(R Z5342 u90 90),Z1520,Z1520⟩,⟨(R u49 Z2495 49),(R Z6378 u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3501,Z7249,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,Z7517,(R u65 Z71 65)⟩,⟨(R Z1089 u87 87),Z4853,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1755,(R (R Z5513 u87 87) u90 90),Z1755,Z1755⟩,⟨(R u113 Z2712 113),Z6797,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z309,Z4096,Z7697,Z309⟩,⟨Z1293,Z4994,Z1293,Z1293⟩,⟨Z1981,Z5668,Z1981,Z1981⟩,⟨(R u88 Z2885 88),(R (R Z6940 u40 40) u70 70),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4422 u90 90),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1418,(R Z5246 u90 90),Z1418,Z1418⟩,⟨(R (R (R u43 Z2225 43) u44 44) u47 47),(R Z6008 u40 40),(R (R (R u43 Z2225 43) u44 44) u47 47),(R (R (R u43 Z2225 43) u44 44) u47 47)⟩,⟨(R Z3261 u128 128),Z7098,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z906,(R Z4732 u126 126),Z906,Z906⟩,⟨(R u78 Z1548 78),(R Z5380 u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u113 Z2519 113),Z6496,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3543,Z7404,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,Z3842,Z7535,Z141⟩,⟨(R Z1117 u24 24),Z4893,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u107 Z1815 107),(R Z5550 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2757,Z6834,Z2757,Z2757⟩⟩,⟨⟨(R Z352 u87 87),Z4214,Z7725,(R Z352 u87 87)⟩,⟨Z1316,Z5021,Z1316,Z1316⟩,⟨Z2029,Z5716,Z2029,Z2029⟩,⟨(R u124 Z2986 124),(R Z6969 u70 70),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4488,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u124 Z1457 124),Z5276,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2270 107),(R Z6148 u40 40),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3325,(R Z7152 u40 40),Z3325,Z3325⟩⟩,⟨⟨Z971,Z4773,Z971,Z971⟩,⟨Z1584,(R (R Z5429 u87 87) u126 126),Z1584,Z1584⟩,⟨(R u113 Z2551 113),Z6592,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3582,Z7434,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,Z7457,(R u65 Z22 65)⟩,⟨Z1018,Z4809,Z1018,Z1018⟩,⟨(R Z1619 u87 87),Z5454,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2616 113),Z6739,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z187,(R Z3996 u87 87),(R Z7582 u40 40),Z187⟩,⟨Z1168,Z4941,Z1168,Z1168⟩,⟨Z1878,(R Z5607 u90 90),Z1878,Z1878⟩,⟨Z2809,(R Z6869 u40 40),Z2809,Z2809⟩⟩,⟨⟨Z469,(R Z4314 u87 87),Z7771,Z469⟩,⟨Z1375,Z5201,Z1375,Z1375⟩,⟨(R Z2096 u112 112),Z5778,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7007 u70 70),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u16 Z732 16),Z4564,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1504,Z5323,Z1504,Z1504⟩,⟨(R u109 Z2325 109),(R Z6326 u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3439,Z7211,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,Z7484,(R u1 Z39 1)⟩,⟨Z1039,(R (R Z4836 u90 90) u126 126),Z1039,Z1039⟩,⟨Z1652,Z5482,Z1652,Z1652⟩,⟨(R u124 Z2668 124),Z6783,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z244 u70 70),Z4060,(R Z7606 u40 40),(R Z244 u70 70)⟩,⟨(R u88 (R Z1249 u87 87) 88),(R Z4970 u87 87),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u109 Z1930 109),(R (R Z5641 u90 90) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u64 Z2842 64),(R Z6908 u70 70),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4368,Z7792,(R u107 Z542 107)⟩,⟨Z1401,(R Z5223 u87 87),Z1401,Z1401⟩,⟨Z2196,(R Z5858 u126 126),Z2196,Z2196⟩,⟨(R u64 Z3169 64),Z7075,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4648,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1526,Z5352,Z1526,Z1526⟩,⟨(R u113 Z2507 113),Z6410,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3517,(R Z7259 u40 40),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,Z7522,(R u1 Z91 1)⟩,⟨(R Z1094 u87 87),Z4859,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1770,(R Z5521 u87 87),Z1770,Z1770⟩,⟨(R u113 Z2719 113),Z6801,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z328,(R Z4116 u126 126),Z7703,Z328⟩,⟨(R Z1302 u90 90),Z5003,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z1991 u70 70),Z5681,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2921 113),(R Z6944 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z593,(R Z4440 u90 90),Z593,Z593⟩,⟨Z1425,(R Z5256 u126 126),Z1425,Z1425⟩,⟨(R u107 Z2229 107),(R Z6044 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 (R u48 Z3267 48) 64),(R Z7122 u40 40),(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4737 u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1572,Z5393,Z1572,Z1572⟩,⟨(R u49 Z2523 49),Z6526,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3563,Z7408,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z161,Z3854,(R Z7540 u40 40),Z161⟩,⟨Z1128,Z4921,Z1128,Z1128⟩,⟨(R u107 Z1828 107),(R Z5568 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2772,Z6841,Z2772,Z2772⟩⟩,⟨⟨(R u16 Z358 16),Z4240,(R Z7735 u40 40),(R u16 Z358 16)⟩,⟨Z1320,Z5028,Z1320,Z1320⟩,⟨Z2041,(R Z5730 u126 126),Z2041,Z2041⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z6986 u40 40) u70 70),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4508 u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1466,Z5288,Z1466,Z1466⟩,⟨(R u107 Z2277 107),Z6206,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3339,(R Z7160 u40 40),Z3339,Z3339⟩⟩,⟨⟨(R Z985 u87 87),(R Z4782 u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1588,(R Z5433 u90 90),Z1588,Z1588⟩,⟨(R u113 Z2555 113),Z6646,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3591,(R Z7438 u40 40),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,Z7463,(R u65 Z26 65)⟩,⟨Z1023,(R Z4816 u87 87),Z1023,Z1023⟩,⟨(R Z1623 u87 87),Z5464,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R Z2649 u60 60),Z6750,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z191,Z4004,Z7588,Z191⟩,⟨Z1174,(R Z4950 u126 126),Z1174,Z1174⟩,⟨Z1882,(R Z5611 u90 90),Z1882,Z1882⟩,⟨Z2819,Z6874,Z2819,Z2819⟩⟩,⟨⟨(R Z484 u14 14),Z4326,Z7777,(R Z484 u14 14)⟩,⟨Z1385,(R Z5208 u87 87),Z1385,Z1385⟩,⟨(R Z2101 u112 112),Z5792,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7027 u70 70),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4576,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1510,(R Z5328 u87 87),Z1510,Z1510⟩,⟨(R u109 Z2360 109),Z6336,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3488,Z7225,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,Z7493,(R u1 Z43 1)⟩,⟨Z1046,Z4841,Z1046,Z1046⟩,⟨(R (R Z1674 u80 80) u128 128),(R Z5492 u126 126),(R (R Z1674 u80 80) u128 128),(R (R Z1674 u80 80) u128 128)⟩,⟨Z2673,(R Z6787 u40 40),Z2673,Z2673⟩⟩,⟨⟨(R Z268 u14 14),(R Z4070 u90 90),Z7627,(R Z268 u14 14)⟩,⟨(R u88 Z1253 88),(R Z4979 u90 90),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z1949,(R (R Z5652 u90 90) u126 126),Z1949,Z1949⟩,⟨Z2869,(R Z6915 u70 70),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z551 107),(R Z4380 u87 87),Z7810,(R u107 Z551 107)⟩,⟨Z1409,(R (R Z5233 u87 87) u126 126),Z1409,Z1409⟩,⟨Z2201,Z5970,Z2201,Z2201⟩,⟨(R Z3183 u46 46),Z7082,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4678,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1534,Z5363,Z1534,Z1534⟩,⟨(R u113 Z2511 113),(R Z6426 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3525,(R Z7279 u40 40),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,Z7526,(R u65 Z117 65)⟩,⟨Z1102,(R Z4866 u126 126),Z1102,Z1102⟩,⟨Z1775,(R Z5532 u87 87),Z1775,Z1775⟩,⟨Z2731,Z6809,Z2731,Z2731⟩⟩,⟨⟨Z335,Z4194,Z7708,Z335⟩,⟨Z1308,Z5011,Z1308,Z1308⟩,⟨(R Z1995 u70 70),Z5704,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2937 113),(R Z6960 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z606,(R Z4456 u90 90),Z606,Z606⟩,⟨(R Z1437 u60 60),(R Z5266 u126 126),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u107 Z2234 107),(R Z6066 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 (R u48 Z3278 48) 64),Z7129,(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩,⟨⟨(R Z934 u90 90),Z4741,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1576,(R (R Z5418 u87 87) u90 90),Z1576,Z1576⟩,⟨(R u49 Z2527 49),(R Z6545 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3569,Z7414,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z165,Z3873,Z7547,Z165⟩,⟨(R u88 Z1136 88),Z4925,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R Z1858 u40 40) u44 44),(R Z5576 u87 87),(R (R Z1858 u40 40) u44 44),(R (R Z1858 u40 40) u44 44)⟩,⟨(R Z2781 u126 126),Z6848,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u88 Z389 88),Z4254,Z7739,(R u88 Z389 88)⟩,⟨Z1324,Z5038,Z1324,Z1324⟩,⟨Z2047,Z5753,Z2047,Z2047⟩,⟨(R u107 Z3041 107),(R Z6993 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z660 109),Z4516,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1477,Z5299,Z1477,Z1477⟩,⟨(R u109 Z2313 109),Z6298,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3359,Z7191,Z3359,Z3359⟩⟩,⟨⟨Z991,(R Z4786 u90 90),Z991,Z991⟩,⟨Z1592,(R Z5437 u90 90),Z1592,Z1592⟩,⟨Z2574,(R Z6664 u40 40),Z2574,Z2574⟩,⟨Z3601,Z7442,Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,Z7449,(R u1 Z4 1)⟩,⟨Z999,Z4795,Z999,Z999⟩,⟨Z1604,Z5445,Z1604,Z1604⟩,⟨(R u113 Z2602 113),(R Z6721 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z176,Z3879,Z7557,Z176⟩,⟨Z1161,Z4933,Z1161,Z1161⟩,⟨Z1869,(R Z5590 u90 90),Z1869,Z1869⟩,⟨(R Z2786 u126 126),Z6853,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4274,Z7749,(R u65 Z434 65)⟩,⟨Z1330,(R Z5056 u126 126),Z1330,Z1330⟩,⟨Z2081,Z5764,Z2081,Z2081⟩,⟨(R u124 Z3082 124),(R Z6999 u70 70),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4550,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1496,(R Z5313 u87 87),Z1496,Z1496⟩,⟨(R u109 Z2318 109),Z6312,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3380,Z7198,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,Z7472,(R u65 Z31 65)⟩,⟨(R u88 Z1028 88),(R Z4825 u87 87),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u16 Z1631 16),(R Z5471 u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2654 u60 60),(R Z6758 u40 40),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z4026,Z7595,(R u1 Z200 1)⟩,⟨(R u88 Z1242 88),Z4955,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1888,(R Z5626 u90 90),Z1888,Z1888⟩,⟨(R Z2835 u87 87),(R (R Z6895 u40 40) u70 70),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u78 Z498 78),Z4340,(R Z7783 u40 40),(R u78 Z498 78)⟩,⟨Z1391,Z5213,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5826 u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3143 109),Z7049,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z782 16),Z4590,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1517,(R (R Z5338 u87 87) u126 126),Z1517,Z1517⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6358,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3496,Z7244,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,Z7513,(R u65 Z65 65)⟩,⟨Z1068,Z4849,Z1068,Z1068⟩,⟨Z1731,(R Z5508 u126 126),Z1731,Z1731⟩,⟨(R u49 Z2688 49),Z6793,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z273 u14 14),Z4082,Z7693,(R Z273 u14 14)⟩,⟨Z1276,(R Z4990 u90 90),Z1276,Z1276⟩,⟨Z1970,Z5664,Z1970,Z1970⟩,⟨Z2878,(R Z6937 u70 70),Z2878,Z2878⟩⟩,⟨⟨Z559,(R (R Z4414 u87 87) u126 126),(R Z7838 u40 40),Z559⟩,⟨Z1414,(R Z5240 u90 90),Z1414,Z1414⟩,⟨(R u43 Z2222 43),Z5996,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3255,Z7091,Z3255,Z3255⟩⟩,⟨⟨Z894,Z4718,Z894,Z894⟩,⟨(R Z1544 u14 14),Z5374,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u113 Z2516 113),Z6438,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3539,Z7401,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,Z7532,(R u65 Z128 65)⟩,⟨Z1113,(R Z4887 u126 126),Z1113,Z1113⟩,⟨Z1782,(R Z5544 u87 87),Z1782,Z1782⟩,⟨Z2750,Z6830,Z2750,Z2750⟩⟩,⟨⟨(R Z349 u87 87),Z4206,(R Z7719 u40 40),(R Z349 u87 87)⟩,⟨Z1313,Z5017,Z1313,Z1313⟩,⟨(R (R Z2021 u40 40) u47 47),Z5711,(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨(R Z2970 u60 60),(R Z6966 u70 70),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4470,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u124 Z1448 124),Z5271,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2239 107),(R Z6086 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3320,Z7140,Z3320,Z3320⟩⟩,⟨⟨Z959,Z4768,Z959,Z959⟩,⟨Z1581,(R Z5423 u87 87),Z1581,Z1581⟩,⟨(R u49 Z2532 49),Z6584,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3577,Z7419,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,Z7454,(R u65 Z19 65)⟩,⟨Z1009,Z4802,Z1009,Z1009⟩,⟨Z1611,Z5450,Z1611,Z1611⟩,⟨(R u113 Z2612 113),(R Z6727 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z184,Z3976,Z7578,Z184⟩,⟨Z1165,(R Z4938 u87 87),Z1165,Z1165⟩,⟨Z1875,(R Z5600 u90 90),Z1875,Z1875⟩,⟨Z2797,Z6861,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z449 65),(R Z4306 u126 126),Z7760,(R u65 Z449 65)⟩,⟨Z1362,Z5197,Z1362,Z1362⟩,⟨Z2088,Z5773,Z2088,Z2088⟩,⟨(R u124 Z3094 124),(R Z7004 u70 70),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4558,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1500,Z5317,Z1500,Z1500⟩,⟨(R u109 Z2322 109),Z6320,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3417,Z7206,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,Z7479,(R u1 Z36 1)⟩,⟨(R u88 Z1032 88),(R Z4831 u90 90),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u64 Z1638 64),(R Z5479 u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u124 Z2663 124),Z6779,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4044 u126 126),Z7600,(R u65 Z233 65)⟩,⟨(R u88 Z1246 88),Z4965,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u109 Z1918 109),(R Z5634 u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2839 u87 87),(R Z6904 u70 70),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z512,(R Z4362 u126 126),Z7788,Z512⟩,⟨Z1397,(R Z5220 u126 126),Z1397,Z1397⟩,⟨(R (R Z2177 u44 44) u46 46),(R Z5837 u126 126),(R (R Z2177 u44 44) u46 46),(R (R Z2177 u44 44) u46 46)⟩,⟨(R u109 Z3151 109),Z7072,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),Z4634,(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1521,(R Z5348 u90 90),Z1521,Z1521⟩,⟨(R u49 Z2496 49),(R Z6380 u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3505,(R Z7251 u40 40),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3794,Z7518,(R Z87 u70 70)⟩,⟨(R Z1090 u87 87),Z4855,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1756,(R (R Z5517 u87 87) u90 90),Z1756,Z1756⟩,⟨(R u113 Z2713 113),Z6798,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z310,Z4106,(R Z7699 u40 40),Z310⟩,⟨Z1296,Z4998,Z1296,Z1296⟩,⟨Z1983,(R Z5670 u126 126),Z1983,Z1983⟩,⟨(R Z2887 u128 128),(R Z6941 u70 70),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z579,(R Z4426 u90 90),Z579,Z579⟩,⟨Z1419,Z5247,Z1419,Z1419⟩,⟨(R u107 Z2226 107),Z6012,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3262 u128 128),(R Z7101 u40 40),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z907,Z4734,Z907,Z907⟩,⟨(R u78 Z1553 78),Z5381,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2520 113),Z6502,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3553,(R Z7405 u40 40),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z158,Z3843,Z7536,Z158⟩,⟨(R u88 Z1122 88),(R Z4899 u126 126),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u107 Z1818 107),(R Z5560 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2759,Z6835,Z2759,Z2759⟩⟩,⟨⟨Z353,Z4216,Z7728,Z353⟩,⟨Z1317,Z5023,Z1317,Z1317⟩,⟨Z2032,(R Z5723 u126 126),Z2032,Z2032⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z6982 u70 70),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4498,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u124 Z1458 124),Z5277,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6174,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3326,Z7155,Z3326,Z3326⟩⟩,⟨⟨Z982,Z4774,Z982,Z982⟩,⟨Z1585,(R Z5430 u87 87),Z1585,Z1585⟩,⟨(R u113 Z2552 113),Z6612,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3585,Z7435,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,Z7458,(R u65 Z23 65)⟩,⟨(R u88 Z1020 88),(R Z4811 u126 126),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1620 u87 87),Z5460,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2617 113),(R Z6742 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z188,(R Z3998 u90 90),Z7584,Z188⟩,⟨(R Z1169 u24 24),Z4942,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1879,(R Z5608 u90 90),Z1879,Z1879⟩,⟨Z2815,(R Z6870 u40 40),Z2815,Z2815⟩⟩,⟨⟨Z475,(R Z4316 u87 87),Z7772,Z475⟩,⟨Z1381,Z5204,Z1381,Z1381⟩,⟨(R Z2097 u112 112),(R Z5784 u126 126),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7012 u70 70),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z750 u47 47),Z4566,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1506,(R Z5325 u126 126),Z1506,Z1506⟩,⟨(R u109 Z2326 109),(R Z6328 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,Z7213,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,Z7490,(R u1 Z40 1)⟩,⟨Z1042,(R Z4837 u90 90),Z1042,Z1042⟩,⟨(R u88 Z1653 88),Z5484,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u124 Z2669 124),Z6784,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z251,Z4062,Z7608,Z251⟩,⟨(R u88 (R Z1250 u87 87) 88),(R Z4975 u87 87),(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨(R u109 Z1931 109),(R Z5642 u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u64 Z2845 64),(R Z6909 u70 70),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4370 u87 87) u90 90),(R Z7797 u40 40),(R u107 Z545 107)⟩,⟨Z1403,(R Z5224 u87 87),Z1403,Z1403⟩,⟨Z2197,(R Z5862 u126 126),Z2197,Z2197⟩,⟨(R u64 Z3171 64),(R Z7076 u40 40),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4652,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1528,Z5353,Z1528,Z1528⟩,⟨(R u113 Z2508 113),Z6414,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3519,Z7263,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,Z7523,(R u1 Z100 1)⟩,⟨Z1095,Z4861,Z1095,Z1095⟩,⟨Z1771,(R Z5522 u87 87),Z1771,Z1771⟩,⟨(R u113 Z2720 113),Z6802,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z330,Z4118,Z7705,Z330⟩,⟨(R Z1304 u90 90),Z5004,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z1992 u70 70),Z5683,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2924 113),(R Z6949 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z594,(R Z4442 u90 90),Z594,Z594⟩,⟨Z1427,Z5257,Z1427,Z1427⟩,⟨(R u107 Z2230 107),(R Z6046 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3268 64),Z7125,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4738 u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1573,(R Z5413 u126 126),Z1573,Z1573⟩,⟨(R u49 Z2524 49),Z6528,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3564,Z7409,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z162,Z3861,Z7541,Z162⟩,⟨Z1130,Z4922,Z1130,Z1130⟩,⟨Z1833,(R (R Z5570 u87 87) u126 126),Z1833,Z1833⟩,⟨Z2773,(R Z6842 u40 40),Z2773,Z2773⟩⟩,⟨⟨(R u16 Z364 16),(R Z4246 u126 126),Z7736,(R u16 Z364 16)⟩,⟨Z1321,Z5030,Z1321,Z1321⟩,⟨Z2043,(R Z5748 u126 126),Z2043,Z2043⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z6988 u70 70),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4510,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1467,(R Z5290 u126 126),Z1467,Z1467⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6220,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3351,Z7164,Z3351,Z3351⟩⟩,⟨⟨Z986,Z4783,Z986,Z986⟩,⟨Z1589,(R Z5434 u90 90),Z1589,Z1589⟩,⟨(R u113 Z2556 113),(R Z6654 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3593,Z7439,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,Z7464,(R u65 Z27 65)⟩,⟨Z1024,(R Z4817 u87 87),Z1024,Z1024⟩,⟨(R Z1624 u87 87),Z5465,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R Z2650 u60 60),Z6751,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z192,Z4008,Z7590,Z192⟩,⟨(R u88 Z1238 88),Z4951,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1884,(R Z5613 u90 90),Z1884,Z1884⟩,⟨Z2821,Z6875,Z2821,Z2821⟩⟩,⟨⟨(R u78 Z486 78),Z4330,Z7778,(R u78 Z486 78)⟩,⟨Z1387,(R Z5209 u90 90),Z1387,Z1387⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5794 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3105,(R Z7031 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R Z773 u80 80),(R Z4582 u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1513,(R Z5329 u87 87),Z1513,Z1513⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6340,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3489,Z7238,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,Z7494,(R u1 Z44 1)⟩,⟨Z1063,Z4843,Z1063,Z1063⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5495,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u124 Z2674 124),Z6788,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4072 u90 90),Z7628,(R Z269 u14 14)⟩,⟨Z1255,(R Z4980 u90 90),Z1255,Z1255⟩,⟨Z1962,Z5653,Z1962,Z1962⟩,⟨(R u88 Z2870 88),(R Z6932 u70 70),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4382 u87 87),(R Z7819 u40 40),(R u107 Z554 107)⟩,⟨Z1410,(R Z5234 u87 87),Z1410,Z1410⟩,⟨Z2202,Z5972,Z2202,Z2202⟩,⟨Z3211,Z7084,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4680,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1537,Z5364,Z1537,Z1537⟩,⟨(R u113 Z2512 113),(R Z6428 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3530,(R Z7281 u40 40),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,Z7527,(R u65 Z118 65)⟩,⟨Z1103,Z4867,Z1103,Z1103⟩,⟨Z1778,(R Z5538 u87 87),Z1778,Z1778⟩,⟨Z2734,(R Z6812 u40 40),Z2734,Z2734⟩⟩,⟨⟨Z341,Z4196,Z7710,Z341⟩,⟨Z1309,Z5012,Z1309,Z1309⟩,⟨Z1996,(R Z5707 u126 126),Z1996,Z1996⟩,⟨Z2942,(R Z6961 u70 70),Z2942,Z2942⟩⟩,⟨⟨Z607,(R (R Z4462 u90 90) u126 126),Z607,Z607⟩,⟨(R Z1439 u60 60),Z5267,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2235 107),(R Z6068 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 (R u48 Z3280 48) 64),(R Z7131 u40 40),(R u64 (R u48 Z3280 48) 64),(R u64 (R u48 Z3280 48) 64)⟩⟩,⟨⟨Z936,Z4745,Z936,Z936⟩,⟨Z1577,(R Z5419 u87 87),Z1577,Z1577⟩,⟨(R u49 Z2528 49),(R Z6546 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3570,Z7415,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z166,Z3874,Z7550,Z166⟩,⟨Z1139,Z4926,Z1139,Z1139⟩,⟨(R (R Z1859 u40 40) u44 44),(R (R Z5582 u87 87) u126 126),(R (R Z1859 u40 40) u44 44),(R (R Z1859 u40 40) u44 44)⟩,⟨(R Z2782 u126 126),Z6849,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u88 Z398 88),Z4256,(R Z7742 u40 40),(R u88 Z398 88)⟩,⟨Z1325,Z5043,Z1325,Z1325⟩,⟨Z2048,Z5757,Z2048,Z2048⟩,⟨(R u107 Z3042 107),(R Z6994 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z663 109),Z4528,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1489,(R Z5301 u126 126),Z1489,Z1489⟩,⟨(R u109 Z2314 109),Z6300,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3372,Z7192,Z3372,Z3372⟩⟩,⟨⟨Z992,Z4788,Z992,Z992⟩,⟨Z1593,(R Z5439 u90 90),Z1593,Z1593⟩,⟨Z2575,(R Z6714 u70 70),Z2575,Z2575⟩,⟨Z3602,Z7444,Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,Z7450,(R u1 Z8 1)⟩,⟨Z1003,(R Z4797 u126 126),Z1003,Z1003⟩,⟨Z1605,Z5446,Z1605,Z1605⟩,⟨(R u113 Z2603 113),(R Z6722 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z178,Z3881,Z7558,Z178⟩,⟨Z1162,(R Z4935 u126 126),Z1162,Z1162⟩,⟨Z1870,(R Z5594 u90 90),Z1870,Z1870⟩,⟨Z2787,Z6854,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z437 65),Z4288,Z7750,(R u65 Z437 65)⟩,⟨Z1333,Z5193,Z1333,Z1333⟩,⟨Z2082,(R Z5766 u126 126),Z2082,Z2082⟩,⟨(R u124 Z3087 124),(R Z7001 u70 70),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4552,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1497,(R Z5314 u90 90),Z1497,Z1497⟩,⟨(R u109 Z2319 109),Z6314,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,Z7200,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,(R Z7474 u40 40),(R u65 Z32 65)⟩,⟨Z1029,(R Z4826 u90 90),Z1029,Z1029⟩,⟨(R u64 Z1632 64),Z5472,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u124 Z2659 124),Z6759,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u1 Z206 1),Z4028,Z7597,(R u1 Z206 1)⟩,⟨(R u88 Z1243 88),Z4956,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1889,(R Z5628 u90 90),Z1889,Z1889⟩,⟨(R Z2836 u87 87),(R Z6897 u70 70),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z500,Z4344,(R Z7784 u40 40),Z500⟩,⟨Z1392,Z5214,Z1392,Z1392⟩,⟨Z2155,Z5827,Z2155,Z2155⟩,⟨(R u109 Z3145 109),Z7068,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z4606,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1518,(R Z5339 u87 87),Z1518,Z1518⟩,⟨(R u49 Z2490 49),Z6366,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3498,Z7246,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,Z7514,(R u65 Z69 65)⟩,⟨Z1076,Z4850,Z1076,Z1076⟩,⟨Z1742,(R (R Z5509 u87 87) u90 90),Z1742,Z1742⟩,⟨(R u49 Z2694 49),Z6795,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z300,Z4084,Z7694,Z300⟩,⟨Z1278,Z4991,Z1278,Z1278⟩,⟨Z1972,Z5665,Z1972,Z1972⟩,⟨(R u88 Z2879 88),(R Z6938 u70 70),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z565,(R (R Z4416 u87 87) u126 126),Z565,Z565⟩,⟨Z1415,(R Z5243 u90 90),Z1415,Z1415⟩,⟨(R u43 Z2223 43),Z6000,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3258 u128 128),Z7092,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z904,Z4720,Z904,Z904⟩,⟨(R Z1545 u14 14),Z5376,(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u113 Z2517 113),Z6442,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3540,Z7402,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R Z7533 u40 40),(R u65 Z130 65)⟩,⟨Z1114,Z4890,Z1114,Z1114⟩,⟨Z1784,(R Z5547 u87 87),Z1784,Z1784⟩,⟨Z2754,Z6831,Z2754,Z2754⟩⟩,⟨⟨(R Z350 u87 87),Z4208,(R Z7720 u40 40),(R Z350 u87 87)⟩,⟨Z1314,(R Z5019 u126 126),Z1314,Z1314⟩,⟨Z2025,Z5713,Z2025,Z2025⟩,⟨(R Z2972 u60 60),(R Z6967 u70 70),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z615,Z4474,Z615,Z615⟩,⟨(R u124 Z1449 124),Z5273,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2240 107),(R Z6088 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3322,Z7141,Z3322,Z3322⟩⟩,⟨⟨Z960,Z4769,Z960,Z960⟩,⟨Z1582,(R Z5425 u87 87),Z1582,Z1582⟩,⟨(R u113 Z2549 113),Z6586,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3578,Z7420,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7455 u40 40),(R u65 Z20 65)⟩,⟨(R Z1010 u24 24),Z4803,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1614,(R Z5452 u126 126),Z1614,Z1614⟩,⟨(R u113 Z2613 113),Z6734,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z185,Z3984,Z7579,Z185⟩,⟨Z1166,(R Z4939 u90 90),Z1166,Z1166⟩,⟨Z1876,(R Z5604 u90 90),Z1876,Z1876⟩,⟨Z2807,(R Z6863 u40 40),Z2807,Z2807⟩⟩,⟨⟨Z455,Z4310,Z7764,Z455⟩,⟨Z1365,Z5198,Z1365,Z1365⟩,⟨Z2091,Z5775,Z2091,Z2091⟩,⟨(R u124 Z3098 124),(R Z7005 u70 70),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4560,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1501,Z5319,Z1501,Z1501⟩,⟨(R u109 Z2323 109),Z6322,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3418,(R Z7209 u40 40),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,Z7480,(R u1 Z37 1)⟩,⟨(R u88 Z1033 88),(R Z4832 u90 90),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u64 (R u16 Z1641 16) 64),Z5480,(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨(R u124 Z2665 124),Z6780,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z237 65),Z4048,Z7601,(R u65 Z237 65)⟩,⟨(R u88 Z1247 88),(R (R Z4966 u87 87) u90 90),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u109 Z1924 109),(R (R Z5636 u90 90) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2840,(R Z6906 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u43 Z522 43),(R Z4364 u126 126),Z7789,(R u43 Z522 43)⟩,⟨Z1398,Z5221,Z1398,Z1398⟩,⟨(R (R Z2178 u44 44) u46 46),(R Z5848 u126 126),(R (R Z2178 u44 44) u46 46),(R (R Z2178 u44 44) u46 46)⟩,⟨(R Z3153 u126 126),Z7073,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),Z4636,(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1523,(R (R Z5350 u90 90) u126 126),Z1523,Z1523⟩,⟨(R u49 Z2505 49),Z6384,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3506,Z7253,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3795,Z7519,Z88⟩,⟨(R Z1091 u87 87),(R Z4857 u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1768,(R (R (R Z5519 u87 87) u90 90) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2714 113),Z6799,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z320,Z4108,Z7700,Z320⟩,⟨Z1299,(R Z5000 u126 126),Z1299,Z1299⟩,⟨Z1986,Z5671,Z1986,Z1986⟩,⟨Z2893,(R Z6942 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z582 16),(R Z4430 u90 90),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1421,Z5248,Z1421,Z1421⟩,⟨(R u107 Z2227 107),(R Z6036 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3263,Z7104,Z3263,Z3263⟩⟩,⟨⟨Z908,Z4735,Z908,Z908⟩,⟨(R u78 Z1559 78),Z5384,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2521 113),Z6504,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3555,Z7406,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z159,Z3845,Z7537,Z159⟩,⟨(R u88 Z1123 88),Z4900,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u107 Z1819 107),(R Z5562 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2763,Z6837,Z2763,Z2763⟩⟩,⟨⟨Z354,Z4224,Z7730,Z354⟩,⟨Z1318,Z5025,Z1318,Z1318⟩,⟨Z2035,Z5726,Z2035,Z2035⟩,⟨(R u43 Z3018 43),(R Z6983 u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4500,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u124 Z1459 124),Z5281,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2272 107),Z6176,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3328,(R Z7158 u40 40),Z3328,Z3328⟩⟩,⟨⟨(R Z983 u87 87),Z4778,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1586,(R Z5431 u90 90),Z1586,Z1586⟩,⟨(R u113 Z2553 113),Z6616,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3586,Z7436,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,Z7459,(R u65 Z24 65)⟩,⟨(R u88 Z1021 88),Z4812,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1621,(R Z5462 u126 126),Z1621,Z1621⟩,⟨Z2626,Z6745,Z2626,Z2626⟩⟩,⟨⟨Z189,(R Z4000 u90 90),Z7585,Z189⟩,⟨(R Z1170 u24 24),Z4946,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1880,(R Z5609 u90 90),Z1880,Z1880⟩,⟨Z2816,(R Z6871 u40 40),Z2816,Z2816⟩⟩,⟨⟨(R Z480 u14 14),(R Z4318 u90 90),Z7773,(R Z480 u14 14)⟩,⟨Z1382,(R Z5206 u126 126),Z1382,Z1382⟩,⟨(R Z2099 u112 112),Z5785,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u124 Z3102 124),(R (R Z7023 u40 40) u70 70),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z764,Z4568,Z764,Z764⟩,⟨Z1507,Z5326,Z1507,Z1507⟩,⟨(R u109 Z2327 109),Z6332,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3464,Z7217,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3721,Z7491,(R u1 Z41 1)⟩,⟨Z1044,Z4838,Z1044,Z1044⟩,⟨(R u88 Z1656 88),Z5487,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u124 Z2671 124),Z6785,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z263,Z4064,(R Z7612 u40 40),Z263⟩,⟨(R u88 (R Z1251 u87 87) 88),(R (R Z4977 u87 87) u126 126),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z1939,(R (R Z5648 u90 90) u126 126),Z1939,Z1939⟩,⟨(R u64 Z2851 64),(R (R Z6911 u40 40) u70 70),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4372 u87 87) u90 90),(R Z7803 u40 40),(R u107 Z547 107)⟩,⟨Z1407,(R Z5225 u87 87),Z1407,Z1407⟩,⟨Z2198,(R Z5871 u126 126),Z2198,Z2198⟩,⟨(R u64 Z3173 64),Z7078,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4668 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1530,(R Z5361 u126 126),Z1530,Z1530⟩,⟨(R u113 Z2509 113),Z6418,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3521,Z7268,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,Z7524,(R u65 Z115 65)⟩,⟨Z1100,Z4862,Z1100,Z1100⟩,⟨Z1772,(R (R Z5530 u87 87) u126 126),Z1772,Z1772⟩,⟨(R u113 Z2725 113),Z6803,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z331,Z4120,(R Z7706 u40 40),Z331⟩,⟨(R Z1305 u90 90),Z5008,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z1993 u70 70),Z5694,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2928 113),(R Z6950 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z599,(R Z4444 u90 90),Z599,Z599⟩,⟨Z1434,Z5258,Z1434,Z1434⟩,⟨(R u107 Z2232 107),(R Z6050 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 (R u48 Z3272 48) 64),Z7126,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩,⟨⟨Z932,Z4739,Z932,Z932⟩,⟨Z1574,Z5414,Z1574,Z1574⟩,⟨(R u49 Z2525 49),Z6538,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3566,Z7412,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z163,Z3866,Z7542,Z163⟩,⟨(R u88 Z1132 88),(R Z4923 u87 87),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1837,(R Z5571 u87 87),Z1837,Z1837⟩,⟨Z2776,Z6843,Z2776,Z2776⟩⟩,⟨⟨(R u88 Z385 88),(R Z4248 u126 126),Z7737,(R u88 Z385 88)⟩,⟨Z1322,Z5032,Z1322,Z1322⟩,⟨Z2044,Z5749,Z2044,Z2044⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6990 u70 70),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u109 Z657 109),Z4512,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1468,(R Z5296 u126 126),Z1468,Z1468⟩,⟨(R u45 Z2310 45),Z6294,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3352,Z7188,Z3352,Z3352⟩⟩,⟨⟨(R Z988 u87 87),Z4784,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1590,(R Z5435 u90 90),Z1590,Z1590⟩,⟨(R u113 Z2557 113),(R Z6658 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3595,Z7440,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,Z7466,(R u65 Z28 65)⟩,⟨Z1025,(R Z4820 u87 87),Z1025,Z1025⟩,⟨Z1625,Z5466,Z1625,Z1625⟩,⟨Z2651,Z6753,Z2651,Z2651⟩⟩,⟨⟨Z193,Z4010,Z7592,Z193⟩,⟨(R u88 Z1239 88),(R Z4952 u87 87),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1885,(R (R Z5615 u90 90) u126 126),Z1885,Z1885⟩,⟨Z2827,(R Z6884 u70 70),Z2827,Z2827⟩⟩,⟨⟨Z489,Z4332,Z7779,Z489⟩,⟨Z1388,Z5210,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5816 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 Z3108 45),(R Z7032 u70 70),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4584 u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1514,(R Z5330 u87 87),Z1514,Z1514⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6342,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3491,Z7239,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z7496,(R u1 Z45 1)⟩,⟨Z1064,Z4845,Z1064,Z1064⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5497 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2677,Z6789,Z2677,Z2677⟩⟩,⟨⟨Z270,Z4074,Z7688,Z270⟩,⟨Z1257,(R Z4981 u90 90),Z1257,Z1257⟩,⟨(R (R Z1964 u40 40) u46 46),Z5659,(R (R Z1964 u40 40) u46 46),(R (R Z1964 u40 40) u46 46)⟩,⟨Z2872,(R Z6933 u70 70),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z556 107),(R Z4384 u87 87),(R Z7821 u40 40),(R u107 Z556 107)⟩,⟨Z1411,(R Z5235 u90 90),Z1411,Z1411⟩,⟨Z2203,Z5976,Z2203,Z2203⟩,⟨(R u64 Z3220 64),Z7086,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4714 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1540 u14 14),(R Z5371 u126 126),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u113 Z2513 113),Z6430,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,Z7288,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3817,Z7528,(R u65 Z125 65)⟩,⟨Z1104,Z4870,Z1104,Z1104⟩,⟨Z1779,(R (R Z5540 u87 87) u126 126),Z1779,Z1779⟩,⟨Z2744,Z6813,Z2744,Z2744⟩⟩,⟨⟨Z344,(R Z4200 u87 87),(R Z7712 u40 40),Z344⟩,⟨Z1310,Z5013,Z1310,Z1310⟩,⟨(R (R Z2017 u40 40) u47 47),Z5708,(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨Z2946,(R Z6962 u70 70),Z2946,Z2946⟩⟩,⟨⟨Z611,(R (R Z4464 u90 90) u126 126),Z611,Z611⟩,⟨Z1445,Z5268,Z1445,Z1445⟩,⟨(R u107 Z2236 107),(R Z6070 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 (R u48 Z3284 48) 64),Z7134,(R u64 (R u48 Z3284 48) 64),(R u64 (R u48 Z3284 48) 64)⟩⟩,⟨⟨Z941,Z4747,Z941,Z941⟩,⟨Z1578,(R Z5420 u87 87),Z1578,Z1578⟩,⟨(R u49 Z2529 49),Z6562,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3572,Z7416,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z167,Z3875,(R Z7552 u40 40),Z167⟩,⟨(R Z1146 u70 70),Z4927,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R (R Z1862 u40 40) u44 44),(R Z5583 u87 87),(R (R Z1862 u40 40) u44 44),(R (R Z1862 u40 40) u44 44)⟩,⟨Z2783,(R Z6850 u40 40),Z2783,Z2783⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4258 u87 87),Z7743,(R (R Z401 u70 70) u80 80)⟩,⟨Z1326,(R Z5045 u126 126),Z1326,Z1326⟩,⟨Z2076,(R Z5759 u126 126),Z2076,Z2076⟩,⟨(R u107 Z3044 107),(R (R Z6995 u40 40) u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z664 109),Z4538,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1490,(R Z5308 u126 126),Z1490,Z1490⟩,⟨(R u109 Z2315 109),Z6306,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3373,Z7193,Z3373,Z3373⟩⟩,⟨⟨Z993,Z4789,Z993,Z993⟩,⟨Z1599,(R (R Z5441 u90 90) u126 126),Z1599,Z1599⟩,⟨(R u49 Z2576 49),(R Z6716 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3606,Z7445,Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,Z7451,(R u1 Z9 1)⟩,⟨Z1004,Z4798,Z1004,Z1004⟩,⟨Z1608,Z5447,Z1608,Z1608⟩,⟨(R u113 Z2604 113),(R (R Z6725 u40 40) u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z181,Z3883,Z7561,Z181⟩,⟨Z1163,Z4936,Z1163,Z1163⟩,⟨Z1873,(R (R Z5596 u90 90) u126 126),Z1873,Z1873⟩,⟨Z2795,(R Z6857 u40 40),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z440 65),Z4298,(R Z7757 u40 40),(R u65 Z440 65)⟩,⟨Z1360,(R Z5194 u87 87),Z1360,Z1360⟩,⟨Z2085,Z5767,Z2085,Z2085⟩,⟨(R u124 Z3092 124),(R Z7002 u70 70),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4554,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1498,Z5315,Z1498,Z1498⟩,⟨(R u109 Z2320 109),Z6316,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3412,Z7204,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,(R Z7475 u40 40),(R u65 Z34 65)⟩,⟨Z1030,(R Z4827 u90 90),Z1030,Z1030⟩,⟨(R u64 (R u16 Z1635 16) 64),Z5473,(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,⟨Z2660,Z6760,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z231 65),Z4036,Z7598,(R u65 Z231 65)⟩,⟨(R u88 Z1244 88),Z4962,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1890,(R (R Z5630 u90 90) u126 126),Z1890,Z1890⟩,⟨(R Z2837 u87 87),(R Z6902 u70 70),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u78 Z503 78),Z4354,(R Z7785 u40 40),(R u78 Z503 78)⟩,⟨Z1394,Z5216,Z1394,Z1394⟩,⟨Z2175,(R Z5833 u126 126),Z2175,Z2175⟩,⟨(R u109 Z3147 109),Z7069,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),Z4626,(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1519,(R Z5341 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2492 49),Z6372,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3500,Z7248,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R Z7516 u40 40),(R u65 Z70 65)⟩,⟨Z1088,Z4851,Z1088,Z1088⟩,⟨Z1754,(R (R Z5511 u87 87) u90 90),Z1754,Z1754⟩,⟨(R u113 Z2708 113),Z6796,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z308,Z4088,Z7695,Z308⟩,⟨Z1292,Z4992,Z1292,Z1292⟩,⟨Z1975,Z5666,Z1975,Z1975⟩,⟨(R u88 Z2882 88),(R Z6939 u70 70),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4420 u87 87),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1416,(R (R Z5245 u90 90) u126 126),Z1416,Z1416⟩,⟨(R u43 Z2224 43),(R Z6006 u40 40),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3260 u128 128),Z7097,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z905,(R Z4730 u126 126),Z905,Z905⟩,⟨Z1547,Z5378,Z1547,Z1547⟩,⟨(R u113 Z2518 113),Z6494,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3542,Z7403,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,Z3830,Z7534,Z139⟩,⟨Z1115,(R Z4892 u126 126),Z1115,Z1115⟩,⟨(R u43 Z1789 43),(R (R Z5549 u87 87) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2756,(R Z6833 u40 40),Z2756,Z2756⟩⟩,⟨⟨(R Z351 u87 87),Z4212,(R Z7721 u40 40),(R Z351 u87 87)⟩,⟨Z1315,Z5020,Z1315,Z1315⟩,⟨Z2028,(R Z5715 u126 126),Z2028,Z2028⟩,⟨(R u124 Z2975 124),(R Z6968 u70 70),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4476,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1456,(R Z5275 u126 126),Z1456,Z1456⟩,⟨(R u107 Z2241 107),Z6118,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3324,Z7142,Z3324,Z3324⟩⟩,⟨⟨Z962,(R Z4771 u90 90),Z962,Z962⟩,⟨Z1583,(R Z5427 u87 87),Z1583,Z1583⟩,⟨(R u113 Z2550 113),Z6588,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3581,Z7421,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3652,Z7456,(R u65 Z21 65)⟩,⟨(R u88 Z1016 88),Z4807,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1617,Z5453,Z1617,Z1617⟩,⟨(R u113 Z2614 113),Z6735,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z186,Z3992,Z7580,Z186⟩,⟨Z1167,Z4940,Z1167,Z1167⟩,⟨Z1877,(R (R Z5606 u90 90) u126 126),Z1877,Z1877⟩,⟨Z2808,Z6864,Z2808,Z2808⟩⟩,⟨⟨Z459,Z4312,Z7769,Z459⟩,⟨Z1371,Z5199,Z1371,Z1371⟩,⟨Z2094,(R Z5777 u126 126),Z2094,Z2094⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7006 u70 70),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z724,Z4562,Z724,Z724⟩,⟨Z1503,Z5321,Z1503,Z1503⟩,⟨(R u109 Z2324 109),Z6324,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3433,Z7210,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,Z7483,(R u1 Z38 1)⟩,⟨(R u88 Z1034 88),(R Z4834 u90 90),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u64 (R u16 Z1644 16) 64),Z5481,(R u64 (R u16 Z1644 16) 64),(R u64 (R u16 Z1644 16) 64)⟩,⟨Z2666,Z6782,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z239 65),Z4056,Z7602,(R u65 Z239 65)⟩,⟨(R u88 (R Z1248 u87 87) 88),(R Z4967 u87 87),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨(R u109 Z1925 109),(R Z5637 u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2841,(R Z6907 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u43 Z531 43),Z4366,Z7791,(R u43 Z531 43)⟩,⟨Z1400,(R (R Z5222 u87 87) u90 90),Z1400,Z1400⟩,⟨Z2195,(R Z5852 u126 126),Z2195,Z2195⟩,⟨(R u64 Z3162 64),Z7074,(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R Z4644 u126 126),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨Z1524,(R Z5351 u90 90),Z1524,Z1524⟩,⟨(R u113 Z2506 113),Z6406,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3512,Z7255,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3797,Z7520,(R u1 Z89 1)⟩,⟨Z1093,Z4858,Z1093,Z1093⟩,⟨Z1769,(R (R Z5520 u87 87) u90 90),Z1769,Z1769⟩,⟨(R u113 Z2718 113),(R Z6800 u40 40),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z326,(R Z4114 u126 126),Z7701,Z326⟩,⟨(R Z1301 u90 90),Z5001,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1990,Z5676,Z1990,Z1990⟩,⟨(R u49 Z2902 49),(R Z6943 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4432 u90 90),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1424,Z5254,Z1424,Z1424⟩,⟨(R u107 Z2228 107),(R Z6042 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3266 64),Z7118,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z922,Z4736,Z922,Z922⟩,⟨(R (R Z1567 u90 90) u126 126),Z5389,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨Z2522,Z6506,Z2522,Z2522⟩,⟨Z3557,Z7407,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z160,Z3847,Z7539,Z160⟩,⟨(R u88 Z1125 88),(R Z4903 u126 126),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u107 Z1827 107),(R Z5565 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2764,Z6839,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z355 16),Z4228,Z7734,(R u16 Z355 16)⟩,⟨Z1319,(R Z5027 u126 126),Z1319,Z1319⟩,⟨Z2038,Z5728,Z2038,Z2038⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z6984 u70 70),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4506 u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1460 u90 90),Z5286,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6182,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3337,(R Z7159 u40 40),Z3337,Z3337⟩⟩,⟨⟨(R Z984 u87 87),Z4780,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1587,(R Z5432 u90 90),Z1587,Z1587⟩,⟨(R u113 Z2554 113),(R Z6630 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3589,Z7437,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,Z7461,(R u65 Z25 65)⟩,⟨(R u88 Z1022 88),(R (R Z4813 u87 87) u90 90),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1622 u87 87),Z5463,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨Z2628,Z6749,Z2628,Z2628⟩⟩,⟨⟨Z190,Z4002,Z7586,Z190⟩,⟨(R Z1173 u24 24),Z4948,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1881,(R Z5610 u90 90),Z1881,Z1881⟩,⟨Z2818,(R Z6872 u40 40),Z2818,Z2818⟩⟩,⟨⟨Z483,Z4322,(R Z7776 u40 40),Z483⟩,⟨Z1383,Z5207,Z1383,Z1383⟩,⟨(R Z2100 u112 112),(R Z5788 u126 126),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7025 u40 40) u70 70),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z767,Z4574,Z767,Z767⟩,⟨Z1509,(R (R Z5327 u87 87) u90 90),Z1509,Z1509⟩,⟨(R u109 Z2328 109),Z6334,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3465,Z7223,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,Z7492,(R u1 Z42 1)⟩,⟨Z1045,Z4839,Z1045,Z1045⟩,⟨(R u88 Z1662 88),Z5490,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u124 Z2672 124),Z6786,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z266,(R Z4068 u87 87),(R Z7619 u40 40),Z266⟩,⟨(R u88 (R Z1252 u87 87) 88),(R Z4978 u87 87),(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨Z1943,(R Z5649 u90 90),Z1943,Z1943⟩,⟨Z2867,(R Z6913 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z548 107),(R Z4378 u87 87),Z7808,(R u107 Z548 107)⟩,⟨Z1408,(R Z5231 u87 87),Z1408,Z1408⟩,⟨Z2199,(R Z5954 u70 70),Z2199,Z2199⟩,⟨Z3176,Z7079,Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4672,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1532,Z5362,Z1532,Z1532⟩,⟨(R u113 Z2510 113),Z6422,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3524,Z7270,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R Z7525 u40 40),(R u65 Z116 65)⟩,⟨Z1101,Z4864,Z1101,Z1101⟩,⟨Z1774,(R Z5531 u87 87),Z1774,Z1774⟩,⟨(R u113 Z2726 113),Z6808,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z333,Z4192,Z7707,Z333⟩,⟨Z1306,(R Z5010 u126 126),Z1306,Z1306⟩,⟨(R Z1994 u70 70),(R Z5703 u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2934 113),(R Z6954 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z605,(R Z4454 u90 90),Z605,Z605⟩,⟨(R Z1435 u60 60),Z5264,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u107 Z2233 107),(R Z6052 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 (R u48 Z3274 48) 64),Z7128,(R u64 (R u48 Z3274 48) 64),(R u64 (R u48 Z3274 48) 64)⟩⟩,⟨⟨(R Z933 u90 90),Z4740,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1575,(R Z5417 u126 126),Z1575,Z1575⟩,⟨(R u49 Z2526 49),Z6540,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3568,Z7413,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z164,Z3868,Z7544,Z164⟩,⟨(R u88 Z1134 88),(R Z4924 u90 90),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1853,(R (R Z5575 u87 87) u126 126),Z1853,Z1853⟩,⟨Z2779,Z6844,Z2779,Z2779⟩⟩,⟨⟨Z386,Z4252,Z7738,Z386⟩,⟨Z1323,(R Z5034 u126 126),Z1323,Z1323⟩,⟨Z2046,(R Z5752 u126 126),Z2046,Z2046⟩,⟨(R u107 Z3037 107),(R Z6992 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4514,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1471,Z5297,Z1471,Z1471⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),Z6296,(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3357,Z7189,Z3357,Z3357⟩⟩,⟨⟨Z989,(R Z4785 u87 87),Z989,Z989⟩,⟨Z1591,(R Z5436 u90 90),Z1591,Z1591⟩,⟨(R u113 Z2558 113),(R Z6662 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3598,Z7441,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,(R Z7468 u40 40),(R u65 Z29 65)⟩,⟨(R u88 Z1026 88),(R Z4822 u87 87),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1626,Z5467,Z1626,Z1626⟩,⟨(R Z2652 u60 60),Z6754,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z194,Z4012,Z7593,Z194⟩,⟨(R u88 Z1240 88),(R Z4953 u90 90),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1886,(R Z5616 u90 90),Z1886,Z1886⟩,⟨Z2830,(R Z6886 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z492 78),Z4337,Z7780,(R u78 Z492 78)⟩,⟨Z1389,Z5211,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5822,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u45 Z3115 45),Z7039,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z775 u80 80),Z4586,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1515,(R Z5331 u87 87),Z1515,Z1515⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6344,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3493,Z7240,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7497,(R u65 Z63 65)⟩,⟨Z1065,(R Z4847 u126 126),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5504 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2681,Z6790,Z2681,Z2681⟩⟩,⟨⟨(R Z271 u14 14),Z4076,Z7689,(R Z271 u14 14)⟩,⟨Z1258,(R Z4987 u90 90),Z1258,Z1258⟩,⟨(R (R Z1967 u40 40) u46 46),(R Z5661 u126 126),(R (R Z1967 u40 40) u46 46),(R (R Z1967 u40 40) u46 46)⟩,⟨(R u88 Z2873 88),(R Z6935 u70 70),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4392 u87 87),Z7828,(R u107 Z557 107)⟩,⟨Z1412,(R Z5236 u90 90),Z1412,Z1412⟩,⟨Z2204,Z5978,Z2204,Z2204⟩,⟨(R Z3237 u47 47),Z7087,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4715 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1541,Z5372,Z1541,Z1541⟩,⟨(R u113 Z2514 113),Z6434,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3536,Z7398,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3818,Z7529,(R u65 Z126 65)⟩,⟨Z1105,(R Z4874 u126 126),Z1105,Z1105⟩,⟨Z1780,(R Z5541 u87 87),Z1780,Z1780⟩,⟨Z2748,Z6814,Z2748,Z2748⟩⟩,⟨⟨(R Z347 u87 87),(R Z4202 u90 90),Z7715,(R Z347 u87 87)⟩,⟨Z1311,Z5014,Z1311,Z1311⟩,⟨(R (R Z2018 u40 40) u47 47),Z5709,(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨Z2965,(R Z6963 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R Z612 u80 80),(R Z4466 u90 90),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1446 124),Z5269,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2237 107),(R Z6072 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3318,Z7138,Z3318,Z3318⟩⟩,⟨⟨Z957,(R Z4749 u126 126),Z957,Z957⟩,⟨Z1579,(R Z5421 u87 87),Z1579,Z1579⟩,⟨(R u49 Z2530 49),Z6564,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3574,(R Z7417 u40 40),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z172,Z3876,(R Z7553 u40 40),Z172⟩,⟨Z1159,Z4929,Z1159,Z1159⟩,⟨Z1866,(R (R Z5586 u87 87) u126 126),Z1866,Z1866⟩,⟨(R Z2784 u126 126),Z6851,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z406,(R Z4260 u87 87),Z7744,Z406⟩,⟨Z1327,(R Z5052 u126 126),Z1327,Z1327⟩,⟨Z2078,Z5760,Z2078,Z2078⟩,⟨(R u107 Z3045 107),(R Z6996 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z703 78),Z4540,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1493,Z5309,Z1493,Z1493⟩,⟨(R u109 Z2316 109),Z6308,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3375,Z7194,Z3375,Z3375⟩⟩,⟨⟨Z997,Z4790,Z997,Z997⟩,⟨Z1601,(R Z5442 u90 90),Z1601,Z1601⟩,⟨(R u49 Z2579 49),(R Z6717 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3613,(R Z7447 u40 40),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35080 ok35080)
