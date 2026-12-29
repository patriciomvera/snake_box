import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s27953 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 64872127) (lf 8175717235849264) (lf 3589)) (node (lf 5263726380768838660) (lf 14176638508056) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 48589976) (lf 28364526604) (lf 48589976) (lf 48589976)) (node (lf 108183) (lf 8175437794537486) (lf 108183) (lf 108183))) (node (node (lf 10464723799172) (lf 207143) (lf 8600954971672636) (lf 10464723799172)) (node (lf 6051088909) (lf 32532520) (lf 6051088909) (lf 6051088909)) (node (lf 50165407) (lf 7328125834763272) (lf 50165407) (lf 50165407)) (node (lf 124651) (lf 15964972306468) (lf 124651) (lf 124651))) (node (node (lf 23798817417) (lf 199017) (lf 23798817417) (lf 23798817417)) (node (lf 23533014671) (lf 14179597589550) (lf 23533014671) (lf 23533014671)) (node (lf 31329718981) (lf 8317823746088968) (lf 31329718981) (lf 31329718981)) (node (lf 62248619) (lf 7330053738222628) (lf 62248619) (lf 62248619))) (node (node (lf 24872563337) (lf 7189451003418640) (lf 24872563337) (lf 24872563337)) (node (lf 7126927893) (lf 26875039808) (lf 7126927893) (lf 7126927893)) (node (lf 15187877453) (lf 12668020744204) (lf 15187877453) (lf 15187877453)) (node (lf 32409246385) (lf 7331290957248550) (lf 32409246385) (lf 32409246385)))) (node (node (node (lf 99979) (lf 197891) (lf 6627330242932786) (lf 99979)) (node (lf 12530342511750) (lf 12528167971870) (lf 12530342511750) (lf 12530342511750)) (node (lf 33738290867) (lf 14523743364132) (lf 33738290867) (lf 33738290867)) (node (lf 56988313) (lf 13078214245396) (lf 56988313) (lf 56988313))) (node (node (lf 10346570253) (lf 219447) (lf 10346570253) (lf 10346570253)) (node (lf 25413638827) (lf 26875039784) (lf 25413638827) (lf 25413638827)) (node (lf 11263474171670576) (lf 15964429144072) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 62247653) (lf 15965777612842) (lf 62247653) (lf 62247653))) (node (node (lf 47001235) (lf 202101) (lf 47001235) (lf 47001235)) (node (lf 6589012497) (lf 28476211252) (lf 6589012497) (lf 6589012497)) (node (lf 61710027) (lf 12664262633484) (lf 61710027) (lf 61710027)) (node (lf 32408718029) (lf 6627328363884580) (lf 32408718029) (lf 32408718029))) (node (node (lf 41760395) (lf 7191375148781584) (lf 41760395) (lf 41760395)) (node (lf 8470687271) (lf 32555072) (lf 8470687271) (lf 8470687271)) (node (lf 6056785156821258256) (lf 16242520911884) (lf 6056785156821258256) (lf 6056785156821258256)) (node (lf 30729779) (lf 6486041923969066) (lf 30729779) (lf 30729779)))) (node (node (node (lf 43330181) (lf 203023) (lf 7331293373167672) (lf 43330181)) (node (lf 6587435529) (lf 13765134290974) (lf 6587435529) (lf 6587435529)) (node (lf 8740173357) (lf 16246161070122) (lf 8740173357) (lf 8740173357)) (node (lf 104091) (lf 8315214016566292) (lf 104091) (lf 104091))) (node (node (lf 23526186635) (lf 202053) (lf 23526186635) (lf 23526186635)) (node (lf 6589011495) (lf 11980306930732) (lf 6589011495) (lf 6589011495)) (node (lf 28642216581) (lf 8174200038640648) (lf 28642216581) (lf 28642216581)) (node (lf 29150759) (lf 16241729263666) (lf 29150759) (lf 29150759))) (node (node (lf 55913093) (lf 25007290426) (lf 55913093) (lf 55913093)) (node (lf 32392961681) (lf 32567348) (lf 32392961681) (lf 32392961681)) (node (lf 31863445189) (lf 31985818636) (lf 31863445189) (lf 31863445189)) (node (lf 12885122300288046) (lf 8599302482993188) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 10069194215795726) (lf 16512031178768) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25683644055) (lf 14183624121420) (lf 25683644055) (lf 25683644055)) (node (lf 43603) (lf 5850795318192142) (lf 43603) (lf 43603)) (node (lf 64349396) (lf 6697972791801898) (lf 64349396) (lf 64349396)))) (node (node (node (lf 52252295) (lf 220441) (lf 8390123078604856) (lf 52252295)) (node (lf 5372024291182003210) (lf 23099103272) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8740697655) (lf 21510494216) (lf 8740697655) (lf 8740697655)) (node (lf 12391577405141072) (lf 8597651068055572) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 10876100109) (lf 214359) (lf 10876100109) (lf 10876100109)) (node (lf 8468057615) (lf 14042147088430) (lf 8468057615) (lf 8468057615)) (node (lf 102985) (lf 6627324605788168) (lf 102985) (lf 102985)) (node (lf 6489413298764681256) (lf 14319999819844) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 6414433838244998) (lf 10464712994832) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25146779283) (lf 24460193846) (lf 25146779283) (lf 25146779283)) (node (lf 6020685853485732878) (lf 12666678561804) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 15195757105) (lf 7330466323521574) (lf 15195757105) (lf 15195757105))) (node (node (lf 42286737) (lf 13764315342872) (lf 42286737) (lf 42286737)) (node (lf 16255315497) (lf 28485664852) (lf 16255315497) (lf 16255315497)) (node (lf 32939281045) (lf 6626088460504078) (lf 32939281045) (lf 32939281045)) (node (lf 16271069753) (lf 6486180168229936) (lf 16271069753) (lf 16271069753))))) (node (node (node (node (lf 4650039322884967428) (lf 64609470) (lf 8316592164207664) (lf 4650039322884967428)) (node (lf 30646815394) (lf 20433649688) (lf 30646815394) (lf 30646815394)) (node (lf 95803) (lf 32804497420) (lf 95803) (lf 95803)) (node (lf 16934037458070) (lf 8175712672446478) (lf 16934037458070) (lf 16934037458070))) (node (node (lf 13764334260870) (lf 203051) (lf 8601230923323460) (lf 13764334260870)) (node (lf 14641550861) (lf 24460160040) (lf 14641550861) (lf 14641550861)) (node (lf 50159263) (lf 6273006981097480) (lf 50159263) (lf 50159263)) (node (lf 8530729332999330) (lf 11704633152550) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 12116140825736) (lf 209257) (lf 12116140825736) (lf 12116140825736)) (node (lf 32123999887) (lf 23385391150) (lf 32123999887) (lf 32123999887)) (node (lf 31329718921) (lf 8600947992350728) (lf 31329718921) (lf 31329718921)) (node (lf 65918635) (lf 6486041118662692) (lf 65918635) (lf 65918635))) (node (node (lf 6484940155332744) (lf 14038120556560) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 8202250773) (lf 27405621312) (lf 8202250773) (lf 8202250773)) (node (lf 15192072783) (lf 15966568210444) (lf 15192072783) (lf 15192072783)) (node (lf 32408720081) (lf 8597928361883686) (lf 32408720081) (lf 32408720081)))) (node (node (node (lf 3412485) (lf 206083) (lf 8597655094587442) (lf 3412485)) (node (lf 8104935922943110) (lf 12803061609502) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 25684694683) (lf 16383598451748) (lf 25684694683) (lf 25684694683)) (node (lf 48667) (lf 6274108103346196) (lf 48667) (lf 48667))) (node (node (lf 9434640309819914) (lf 219451) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 31859235499) (lf 27412961320) (lf 31859235499) (lf 31859235499)) (node (lf 102083) (lf 6203737748031496) (lf 102083) (lf 102083)) (node (lf 64346853) (lf 12255731147824) (lf 64346853) (lf 64346853))) (node (node (lf 7120103955) (lf 215971) (lf 7120103955) (lf 7120103955)) (node (lf 8737020457) (lf 14045636759604) (lf 8737020457) (lf 8737020457)) (node (lf 105037) (lf 22053668876) (lf 105037) (lf 105037)) (node (lf 16524545476812) (lf 8316178236731428) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 49627803) (lf 8458012553416720) (lf 49627803) (lf 49627803)) (node (lf 25684176563) (lf 7262026287585352) (lf 25684176563) (lf 25684176563)) (node (lf 32401366729) (lf 13494268229644) (lf 32401366729) (lf 32401366729)) (node (lf 64874163) (lf 8174891796815914) (lf 64874163) (lf 64874163)))) (node (node (node (lf 69127) (lf 215313) (lf 8597930777802808) (lf 69127)) (node (lf 14103628297) (lf 14040012199966) (lf 14103628297) (lf 14103628297)) (node (lf 16793237037) (lf 16795918460976) (lf 16793237037) (lf 16793237037)) (node (lf 25475669) (lf 8597101312237588) (lf 25475669) (lf 25475669))) (node (node (lf 23529857679) (lf 213321) (lf 23529857679) (lf 23529857679)) (node (lf 8468586023) (lf 23116933164) (lf 8468586023) (lf 8468586023)) (node (lf 8036082504795268) (lf 6626362533106696) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61197991) (lf 13493755480120) (lf 61197991) (lf 61197991))) (node (node (lf 6565383) (lf 42790976) (lf 6565383) (lf 6565383)) (node (lf 16516476655760) (lf 24459116598) (lf 16516476655760) (lf 16516476655760)) (node (lf 8318658068976836) (lf 12116652214284) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 32409243343) (lf 6204154091426854) (lf 32409243343) (lf 32409243343))) (node (node (lf 5155429569463331854) (lf 16512034332688) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8668024526163094) (lf 16520084242508) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 108227) (lf 12116139991054) (lf 108227) (lf 108227)) (node (lf 126583) (lf 8316453919946794) (lf 126583) (lf 126583)))) (node (node (node (lf 9808650761) (lf 217375) (lf 8175856285416508) (lf 9808650761)) (node (lf 25144678027) (lf 23367539752) (lf 25144678027) (lf 25144678027)) (node (lf 8740695583) (lf 12662652016648) (lf 8740695583) (lf 8740695583)) (node (lf 51747) (lf 8598475701782548) (lf 51747) (lf 51747))) (node (node (lf 6581131785) (lf 218459) (lf 6581131785) (lf 6581131785)) (node (lf 5444222897855679502) (lf 12530331184174) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 14112033289) (lf 8597649457442824) (lf 14112033289) (lf 14112033289)) (node (lf 32273452260) (lf 16795511613520) (lf 32273452260) (lf 32273452260))) (node (node (lf 9857679021583368) (lf 7047751441333264) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 12806297306258) (lf 24995987514) (lf 12806297306258) (lf 12806297306258)) (node (lf 28105870991) (lf 16789862894604) (lf 28105870991) (lf 28105870991)) (node (lf 29679185) (lf 6486178826052646) (lf 29679185) (lf 29679185))) (node (node (lf 20003) (lf 12527377345560) (lf 20003) (lf 20003)) (node (lf 16257413685) (lf 32244818016) (lf 16257413685) (lf 16257413685)) (node (lf 8600133718083732) (lf 8174475721856014) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 128755) (lf 8386136275182640) (lf 128755) (lf 128755))))) (node (node (node (node (lf 83589) (lf 32830017) (lf 8598479459878960) (lf 83589)) (node (lf 85543) (lf 6556271619103774) (lf 85543) (lf 85543)) (node (lf 8471209515) (lf 14522665423892) (lf 8471209515) (lf 8471209515)) (node (lf 23374361) (lf 8598062579612686) (lf 23374361) (lf 23374361))) (node (node (lf 11278859) (lf 198961) (lf 11278859) (lf 11278859)) (node (lf 8200149517) (lf 25198632) (lf 8200149517) (lf 8200149517)) (node (lf 17071677) (lf 8595175556261896) (lf 17071677) (lf 17071677)) (node (lf 27576901) (lf 13491339560998) (lf 27576901) (lf 27576901))) (node (node (lf 14317315498632) (lf 209261) (lf 14317315498632) (lf 14317315498632)) (node (lf 32128196239) (lf 23386452014) (lf 32128196239) (lf 32128196239)) (node (lf 8177644761352328) (lf 12663457324044) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 15195216429) (lf 8315628480913444) (lf 15195216429) (lf 15195216429))) (node (node (lf 7612490269928584) (lf 13763241607184) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 15718443541) (lf 16520352668736) (lf 15718443541) (lf 15718443541)) (node (lf 10891858449) (lf 15966836646924) (lf 10891858449) (lf 10891858449)) (node (lf 16593399697616) (lf 8598478117701670) (lf 16593399697616) (lf 16593399697616)))) (node (node (node (lf 9705989) (lf 222127) (lf 7331842323679282) (lf 9705989)) (node (lf 14103629349) (lf 14589757521950) (lf 14103629349) (lf 14103629349)) (node (lf 6697975103968410) (lf 14523476500522) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 113363) (lf 6907426805663764) (lf 113363) (lf 113363))) (node (node (lf 6312697355) (lf 197951) (lf 6312697355) (lf 6312697355)) (node (lf 31859235493) (lf 31506472) (lf 31859235493) (lf 31859235493)) (node (lf 5840188786643076100) (lf 7329637663262728) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64342693) (lf 13492681738288) (lf 64342693) (lf 64342693))) (node (node (lf 9714463336047620) (lf 212349) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 8737018385) (lf 27411912756) (lf 8737018385) (lf 8737018385)) (node (lf 14651005509) (lf 23932724236) (lf 14651005509) (lf 14651005509)) (node (lf 16317982808236) (lf 6909078220601380) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 58030753) (lf 14038125811728) (lf 58030753) (lf 58030753)) (node (lf 25684176551) (lf 14045649344584) (lf 25684176551) (lf 25684176551)) (node (lf 28105347729) (lf 16380497262604) (lf 28105347729) (lf 28105347729)) (node (lf 16808995413) (lf 8175029235770410) (lf 16808995413) (lf 16808995413)))) (node (node (node (lf 37556871) (lf 210195) (lf 8317005554812984) (lf 37556871)) (node (lf 14107824649) (lf 14589760677918) (lf 14107824649) (lf 14107824649)) (node (lf 16793233965) (lf 16246163167282) (lf 16793233965) (lf 16793233965)) (node (lf 32815701) (lf 7330601346556948) (lf 32815701) (lf 32815701))) (node (node (lf 6132957785691270) (lf 215375) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 14914708015) (lf 23116939308) (lf 14914708015) (lf 14914708015)) (node (lf 20746823) (lf 6626774849970184) (lf 20746823) (lf 20746823)) (node (lf 8671741968485542) (lf 16792290388024) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 41759383) (lf 42791008) (lf 41759383) (lf 41759383)) (node (lf 7933291059) (lf 14043232376886) (lf 7933291059) (lf 7933291059)) (node (lf 16247378252996) (lf 13491046991884) (lf 16247378252996) (lf 16247378252996)) (node (lf 62772911) (lf 7330054006658086) (lf 62772911) (lf 62772911))) (node (node (lf 25677346447) (lf 20414746648) (lf 25677346447) (lf 25677346447)) (node (lf 8739122741) (lf 27412983884) (lf 8739122741) (lf 8739122741)) (node (lf 15725791765) (lf 14315163262990) (lf 15725791765) (lf 15725791765)) (node (lf 126707) (lf 8176266186360874) (lf 126707) (lf 126707)))) (node (node (node (lf 4758337233296296964) (lf 199973) (lf 8176268602279996) (lf 4758337233296296964)) (node (lf 8245948021818506) (lf 23385365544) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8471207455) (lf 16236078438408) (lf 8471207455) (lf 8471207455)) (node (lf 6381115388755739682) (lf 11704364717092) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 9575653213215756) (lf 213345) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 32124526251) (lf 14179586572334) (lf 32124526251) (lf 32124526251)) (node (lf 28104298181) (lf 8175711867140104) (lf 28104298181) (lf 28104298181)) (node (lf 32273451208) (lf 6626091413294116) (lf 32273451208) (lf 32273451208))) (node (node (lf 24872563351) (lf 10877036149776) (lf 24872563351) (lf 24872563351)) (node (lf 8527424342803602) (lf 14593525065786) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 16383207118022) (lf 12942094390284) (lf 16383207118022) (lf 16383207118022)) (node (lf 15195230801) (lf 6627328632320038) (lf 15195230801) (lf 15195230801))) (node (node (lf 85667) (lf 14039194304536) (lf 85667) (lf 85667)) (node (lf 8739115545) (lf 14521856968712) (lf 8739115545) (lf 8739115545)) (node (lf 36375) (lf 7330463102296078) (lf 36375) (lf 36375)) (node (lf 65918651) (lf 6908804953305136) (lf 65918651) (lf 65918651))))) (node (node (node (node (lf 83591) (lf 31777377) (lf 8389847126954032) (lf 83591)) (node (lf 5299825134215644166) (lf 14589757515806) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25685227179) (lf 28368257080) (lf 25685227179) (lf 25685227179)) (node (lf 23368217) (lf 12116141563924) (lf 23368217) (lf 23368217))) (node (node (lf 53288587) (lf 202035) (lf 53288587) (lf 53288587)) (node (lf 14645746213) (lf 14045636759592) (lf 14645746213) (lf 14645746213)) (node (lf 8740172337) (lf 12253577372680) (lf 8740172337) (lf 8740172337)) (node (lf 28625445) (lf 12254925841450) (lf 28625445) (lf 28625445))) (node (node (lf 13380115) (lf 205711) (lf 13380115) (lf 13380115)) (node (lf 8386960790473870) (lf 24459111476) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 20748875) (lf 11289867855884) (lf 20748875) (lf 20748875)) (node (lf 6561611424266754092) (lf 6697284791723044) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 79507) (lf 19352551440) (lf 79507) (lf 79507)) (node (lf 15717386773) (lf 28485658688) (lf 15717386773) (lf 15717386773)) (node (lf 15192072777) (lf 12943973445644) (lf 15192072777) (lf 15192072777)) (node (lf 16593398636720) (lf 8389845784776742) (lf 16593398636720) (lf 16593398636720)))) (node (node (node (lf 18106885) (lf 198925) (lf 8389847395389490) (lf 18106885)) (node (lf 7661178377) (lf 21238939678) (lf 7661178377) (lf 7661178377)) (node (lf 8809037429298330) (lf 14525355555882) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 108235) (lf 6626089265810452) (lf 108235) (lf 108235))) (node (node (lf 10615529999) (lf 219457) (lf 10615529999) (lf 10615529999)) (node (lf 16243075668650) (lf 32567336) (lf 16243075668650) (lf 16243075668650)) (node (lf 30789702341) (lf 6274243931687944) (lf 30789702341) (lf 30789702341)) (node (lf 29151847) (lf 12668316446770) (lf 29151847) (lf 29151847))) (node (node (lf 55913107) (lf 14041901471788) (lf 55913107) (lf 55913107)) (node (lf 5480322201191733264) (lf 28486707252) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 14649952781) (lf 26348652556) (lf 14649952781) (lf 14649952781)) (node (lf 12885191691914286) (lf 8386821859342372) (lf 12885191691914286) (lf 12885191691914286))) (node (node (lf 29577265306) (lf 14175572106256) (lf 29577265306) (lf 29577265306)) (node (lf 33200369319) (lf 26876100680) (lf 33200369319) (lf 33200369319)) (node (lf 16520780028048) (lf 16248963387404) (lf 16520780028048) (lf 16520780028048)) (node (lf 6705727163172169780) (lf 6908804147998762) (lf 6705727163172169780) (lf 6705727163172169780)))) (node (node (node (lf 39657095) (lf 206101) (lf 8599305167347768) (lf 39657095)) (node (lf 5370334616419582986) (lf 21237907486) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 11126791401138220) (lf 16795923703876) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 113357) (lf 6697694961102868) (lf 113357) (lf 113357))) (node (node (lf 7259959083209862) (lf 211285) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 14910510631) (lf 8458291189422124) (lf 14910510631) (lf 14910510631)) (node (lf 52792967) (lf 6626912288924680) (lf 52792967) (lf 52792967)) (node (lf 6489413298765219880) (lf 16243071440956) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 48049811) (lf 42793080) (lf 48049811) (lf 48049811)) (node (lf 5514450355327091730) (lf 14592988194870) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 14919441991) (lf 16789594458124) (lf 14919441991) (lf 14919441991)) (node (lf 123505) (lf 6274935152992294) (lf 123505) (lf 123505))) (node (node (lf 13078217176206) (lf 20432572440) (lf 13078217176206) (lf 13078217176206)) (node (lf 8739122729) (lf 27681407054) (lf 8739122729) (lf 8739122729)) (node (lf 32940337861) (lf 6625951021549582) (lf 32940337861) (lf 32940337861)) (node (lf 64868023) (lf 8389846321647658) (lf 64868023) (lf 64868023)))) (node (node (node (lf 27015844487) (lf 208165) (lf 8388199470112828) (lf 27015844487)) (node (lf 8200149547) (lf 27400366120) (lf 8200149547) (lf 8200149547)) (node (lf 11192967450090526) (lf 5850382196022280) (lf 11192967450090526) (lf 11192967450090526)) (node (lf 120551) (lf 12941315307556) (lf 120551) (lf 120551))) (node (node (lf 28089589385) (lf 220075) (lf 28089589385) (lf 28089589385)) (node (lf 25682075279) (lf 23386423342) (lf 25682075279) (lf 25682075279)) (node (lf 31325523593) (lf 7331424369671176) (lf 31325523593) (lf 31325523593)) (node (lf 29152811) (lf 6204153822991396) (lf 29152811) (lf 29152811))) (node (node (lf 29167530645) (lf 14175560028176) (lf 29167530645) (lf 29167530645)) (node (lf 15718443571) (lf 14045636759616) (lf 15718443571) (lf 15718443571)) (node (lf 16383071587470) (lf 15965762901004) (lf 16383071587470) (lf 16383071587470)) (node (lf 29676081) (lf 8316178505166886) (lf 29676081) (lf 29676081))) (node (node (lf 7125357093) (lf 20433633304) (lf 7125357093) (lf 7125357093)) (node (lf 5622748059043647512) (lf 14311929716744) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 126681) (lf 8386131711779854) (lf 126681) (lf 126681)) (node (lf 16807942717) (lf 8386548592046128) (lf 16807942717) (lf 16807942717)))))) (node (node (node (node (node (lf 5637) (lf 65662190) (lf 8316454725253168) (lf 5637)) (node (lf 5263726381305709572) (lf 14588955371544) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 48589976) (lf 28366102540) (lf 48589976) (lf 48589976)) (node (lf 126663) (lf 8316175283941390) (lf 126663) (lf 126663))) (node (node (lf 7047339141565572) (lf 208167) (lf 8390123615475772) (lf 7047339141565572)) (node (lf 14641550885) (lf 24444431400) (lf 14641550885) (lf 14641550885)) (node (lf 25683648159) (lf 8172550771186696) (lf 25683648159) (lf 25683648159)) (node (lf 120515) (lf 16239850215460) (lf 120515) (lf 120515))) (node (node (lf 28093784713) (lf 201065) (lf 28093784713) (lf 28093784713)) (node (lf 32123999911) (lf 14179598638126) (lf 32123999911) (lf 32123999911)) (node (lf 29178038921) (lf 8388192490790920) (lf 29178038921) (lf 29178038921)) (node (lf 65920747) (lf 8315216164049956) (lf 65920747) (lf 65920747))) (node (node (lf 29167530633) (lf 11976533105680) (lf 29167530633) (lf 29167530633)) (node (lf 15717393957) (lf 26876088384) (lf 15717393957) (lf 15717393957)) (node (lf 10892384785) (lf 12942899699724) (lf 10892384785) (lf 10892384785)) (node (lf 32409244369) (lf 8175715893671974) (lf 32409244369) (lf 32409244369)))) (node (node (node (lf 99987) (lf 199555) (lf 6697698987634738) (lf 99987)) (node (lf 15829952974498) (lf 12528176360478) (lf 15829952974498) (lf 15829952974498)) (node (lf 25416259227) (lf 14524548673572) (lf 25416259227) (lf 25416259227)) (node (lf 29180924056) (lf 16789066016788) (lf 29180924056) (lf 29180924056))) (node (node (lf 9432437527680004) (lf 201017) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 31856089771) (lf 14595931543592) (lf 31856089771) (lf 31856089771)) (node (lf 35395) (lf 16789062871048) (lf 35395) (lf 35395)) (node (lf 64344805) (lf 16240655521834) (lf 64344805) (lf 64344805))) (node (node (lf 47003283) (lf 205173) (lf 47003283) (lf 47003283)) (node (lf 8737021481) (lf 25198644) (lf 8737021481) (lf 8737021481)) (node (lf 54367883) (lf 13488899500044) (lf 54367883) (lf 54367883)) (node (lf 32408717997) (lf 6697697108586532) (lf 32408717997) (lf 32408717997))) (node (node (lf 49102491) (lf 7261743893483536) (lf 49102491) (lf 49102491)) (node (lf 8470160935) (lf 32243769408) (lf 8470160935) (lf 8470160935)) (node (lf 28105874121) (lf 16379960389644) (lf 28105874121) (lf 28105874121)) (node (lf 64875251) (lf 6626779413372970) (lf 64875251) (lf 64875251)))) (node (node (node (lf 51718789) (lf 206095) (lf 8175718309591096) (lf 51718789)) (node (lf 14105727525) (lf 14040004859934) (lf 14105727525) (lf 14105727525)) (node (lf 16794286651) (lf 16383600024618) (lf 16794286651) (lf 16794286651)) (node (lf 128667) (lf 6274932737073172) (lf 128667) (lf 128667))) (node (node (lf 21378702983) (lf 206149) (lf 21378702983) (lf 21378702983)) (node (lf 8468586027) (lf 12530044397612) (lf 8468586027) (lf 8468586027)) (node (lf 30789700229) (lf 8596412506852360) (lf 30789700229) (lf 30789700229)) (node (lf 62771943) (lf 16791485081650) (lf 62771943) (lf 62771943))) (node (node (lf 14588969297028) (lf 27669332003) (lf 14588969297028) (lf 14588969297028)) (node (lf 32392960657) (lf 12806267106358) (lf 32392960657) (lf 32392960657)) (node (lf 29717011141) (lf 32791128076) (lf 29717011141) (lf 29717011141)) (node (lf 63299307) (lf 8319476771639332) (lf 63299307) (lf 63299307))) (node (node (lf 10069198377858070) (lf 19358859280) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 6697699689188502) (lf 14595934693452) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 58963) (lf 6484114020509710) (lf 58963) (lf 58963)) (node (lf 32946899156) (lf 6909079025907754) (lf 32946899156) (lf 32946899156)))) (node (node (node (lf 70153) (lf 210207) (lf 8601229312710712) (lf 70153)) (node (lf 25144679083) (lf 23102249000) (lf 25144679083) (lf 25144679083)) (node (lf 8740697647) (lf 11425696716808) (lf 8740697647) (lf 8740697647)) (node (lf 52837) (lf 8175713477752852) (lf 52837) (lf 52837))) (node (node (lf 6581132809) (lf 217431) (lf 6581132809) (lf 6581132809)) (node (lf 14914706983) (lf 23386417198) (lf 14914706983) (lf 14914706983)) (node (lf 10890808841) (lf 7331012052807688) (lf 10890808841) (lf 10890808841)) (node (lf 32407670473) (lf 16244145182788) (lf 32407670473) (lf 32407670473))) (node (node (lf 78361) (lf 8454714018508816) (lf 78361) (lf 78361)) (node (lf 32664022707) (lf 14043757707322) (lf 32664022707) (lf 32664022707)) (node (lf 6020685853485730830) (lf 12941557517324) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 29679209) (lf 8174891259944998) (lf 29679209) (lf 29679209))) (node (node (lf 42283665) (lf 20432578584) (lf 42283665) (lf 42283665)) (node (lf 16255315481) (lf 28486713428) (lf 16255315481) (lf 16255315481)) (node (lf 8600134121530564) (lf 8596413312158734) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 31773241) (lf 6626917657633840) (lf 31773241) (lf 31773241))))) (node (node (node (node (lf 69253) (lf 33619041470) (lf 8598067143015472) (lf 69253)) (node (lf 15691169481860) (lf 20433661976) (lf 15691169481860) (lf 15691169481860)) (node (lf 8471737907) (lf 14522663851022) (lf 8471737907) (lf 8471737907)) (node (lf 25473621) (lf 8316450161850382) (lf 25473621) (lf 25473621))) (node (node (lf 13764334260868) (lf 207147) (lf 8600957656027216) (lf 13764334260868)) (node (lf 8200149541) (lf 26862452776) (lf 8200149541) (lf 8200149541)) (node (lf 13150432353438) (lf 6484113215203336) (lf 13150432353438) (lf 13150432353438)) (node (lf 117349) (lf 12666705834022) (lf 117349) (lf 117349))) (node (node (lf 14315164081288) (lf 199021) (lf 14315164081288) (lf 14315164081288)) (node (lf 25681546895) (lf 23386439726) (lf 25681546895) (lf 25681546895)) (node (lf 8177645701663940) (lf 21512068108) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61707947) (lf 6626778608066596) (lf 61707947) (lf 61707947))) (node (node (lf 7610840062175368) (lf 16512031156240) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 15719494197) (lf 27411912768) (lf 15719494197) (lf 15719494197)) (node (lf 13040393745) (lf 16241447165964) (lf 13040393745) (lf 13040393745)) (node (lf 32408720049) (lf 8316590822030374) (lf 32408720049) (lf 32408720049)))) (node (node (node (lf 9703941) (lf 207763) (lf 8175717504284722) (lf 9703941)) (node (lf 6587436581) (lf 13765120655390) (lf 6587436581) (lf 6587436581)) (node (lf 33738815147) (lf 16795915315236) (lf 33738815147) (lf 33738815147)) (node (lf 42523) (lf 6485214337452052) (lf 42523) (lf 42523))) (node (node (lf 9434640309031940) (lf 220475) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 25413638821) (lf 27674057768) (lf 25413638821) (lf 25413638821)) (node (lf 104131) (lf 6274106492733448) (lf 104131) (lf 104131)) (node (lf 62245573) (lf 12668048011312) (lf 62245573) (lf 62245573))) (node (node (lf 11415071251) (lf 199555) (lf 11415071251) (lf 11415071251)) (node (lf 6588486161) (lf 14595394670644) (lf 6588486161) (lf 6588486161)) (node (lf 14649955909) (lf 22322105356) (lf 14649955909) (lf 14649955909)) (node (lf 16524545476780) (lf 8386546981433380) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 49624725) (lf 13763254194192) (lf 49624725) (lf 49624725)) (node (lf 24878343847) (lf 7473132521691208) (lf 24878343847) (lf 24878343847)) (node (lf 28105872017) (lf 14318905096204) (lf 28105872017) (lf 28105872017)) (node (lf 65922739) (lf 8315629286219818) (lf 65922739) (lf 65922739)))) (node (node (node (lf 3936775) (lf 216337) (lf 7331430812122168) (lf 3936775)) (node (lf 7663276553) (lf 14177443814430) (lf 7663276553) (lf 7663276553)) (node (lf 8740170285) (lf 14524552343602) (lf 8740170285) (lf 8740170285)) (node (lf 25475661) (lf 6486176410133524) (lf 25475661) (lf 25475661))) (node (node (lf 27824824975) (lf 214345) (lf 27824824975) (lf 27824824975)) (node (lf 6589009423) (lf 23117981740) (lf 6589009423) (lf 6589009423)) (node (lf 8036632260609156) (lf 7330049980126216) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62770855) (lf 14318389207096) (lf 62770855) (lf 62770855))) (node (node (lf 14430743) (lf 51179584) (lf 14430743) (lf 14430743)) (node (lf 32258743440) (lf 24460165174) (lf 32258743440) (lf 32258743440)) (node (lf 15146256012484) (lf 12254091692044) (lf 15146256012484) (lf 15146256012484)) (node (lf 63299279) (lf 6274522836128806) (lf 63299279) (lf 63299279))) (node (node (lf 21650814607) (lf 19359920144) (lf 21650814607) (lf 21650814607)) (node (lf 8668436978551958) (lf 27411923020) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 124627) (lf 12253578945550) (lf 124627) (lf 124627)) (node (lf 31780467) (lf 8386822664648746) (lf 31780467) (lf 31780467)))) (node (node (node (lf 9808654857) (lf 218399) (lf 8316593774820412) (lf 9808654857)) (node (lf 6556273527833738) (lf 23370685480) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 8740691487) (lf 12937530972168) (lf 8740691487) (lf 8740691487)) (node (lf 54887) (lf 8599300335509524) (lf 54887) (lf 54887))) (node (node (lf 10876099081) (lf 221531) (lf 10876099081) (lf 10876099081)) (node (lf 23802500775) (lf 12805193364526) (lf 23802500775) (lf 23802500775)) (node (lf 14114132489) (lf 6697968228399112) (lf 14114132489) (lf 14114132489)) (node (lf 16524007557320) (lf 16799269709932) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 21649239701) (lf 7188488930737168) (lf 21649239701) (lf 21649239701)) (node (lf 16655125669538) (lf 24997036090) (lf 16655125669538) (lf 16655125669538)) (node (lf 32132931215) (lf 12117457523724) (lf 32132931215) (lf 32132931215)) (node (lf 29679153) (lf 6626916315456550) (lf 29679153) (lf 29679153))) (node (node (lf 22051) (lf 12527378394136) (lf 22051) (lf 22051)) (node (lf 7664325145) (lf 32567392) (lf 7664325145) (lf 7664325145)) (node (lf 45639) (lf 6274931931766798) (lf 45639) (lf 45639)) (node (lf 128747) (lf 8597242509288496) (lf 128747) (lf 128747))))) (node (node (node (node (lf 99973) (lf 32825953) (lf 8177091625394224) (lf 99973)) (node (lf 7394316839) (lf 11978412153886) (lf 7394316839) (lf 7394316839)) (node (lf 5660817894048293914) (lf 14526155098132) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 25473609) (lf 8601361114520590) (lf 25473609) (lf 25473609))) (node (node (lf 11279883) (lf 201009) (lf 11279883) (lf 11279883)) (node (lf 14645748269) (lf 32241647656) (lf 14645748269) (lf 14645748269)) (node (lf 8740696625) (lf 11291504691208) (lf 8740696625) (lf 8740696625)) (node (lf 27576869) (lf 15965240741926) (lf 27576869) (lf 27576869))) (node (node (lf 75283) (lf 197999) (lf 75283) (lf 75283)) (node (lf 8386960926004390) (lf 24444431412) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 8177645701663880) (lf 12938336279564) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 6561611630829422636) (lf 8597103459721252) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 7612490269927560) (lf 14038120562704) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 8201194005) (lf 27680349248) (lf 8201194005) (lf 8201194005)) (node (lf 15192072781) (lf 16241715602444) (lf 15192072781) (lf 15192072781)) (node (lf 16593399697584) (lf 8177090283216934) (lf 16593399697584) (lf 16593399697584)))) (node (node (node (lf 18094597) (lf 198921) (lf 8176267260102706) (lf 18094597)) (node (lf 7663276583) (lf 21231599646) (lf 7663276583) (lf 7663276583)) (node (lf 8809175004832938) (lf 14523744937002) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 113355) (lf 7329639273875476) (lf 113355) (lf 113355))) (node (node (lf 6312697351) (lf 209815) (lf 6312697351) (lf 6312697351)) (node (lf 12942929384612) (lf 32555048) (lf 12942929384612) (lf 12942929384612)) (node (lf 5840189336398889988) (lf 8174062599686152) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 60132005) (lf 15966582919216) (lf 60132005) (lf 60132005))) (node (node (lf 9716666117399556) (lf 213919) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 5478632320136138768) (lf 27412961332) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 10891856397) (lf 24738033676) (lf 10891856397) (lf 10891856397)) (node (lf 16524543891628) (lf 7331290688813092) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 58030741) (lf 8458287431325712) (lf 58030741) (lf 58030741)) (node (lf 25684176535) (lf 14183080959048) (lf 25684176535) (lf 25684176535)) (node (lf 32401365649) (lf 16243326221324) (lf 32401365649) (lf 32401365649)) (node (lf 16808995381) (lf 8315766725174314) (lf 16808995381) (lf 16808995381)))) (node (node (node (lf 39654023) (lf 198933) (lf 8598480533620792) (lf 39654023)) (node (lf 87595) (lf 14589766969374) (lf 87595) (lf 87595)) (node (lf 11122667829094444) (lf 16795918985266) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 32815693) (lf 8315763772384276) (lf 32815693) (lf 32815693))) (node (node (lf 7259957204161670) (lf 216399) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 14911036943) (lf 23117987884) (lf 14911036943) (lf 14911036943)) (node (lf 5876288089845695494) (lf 7330462296989704) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 119401) (lf 13081975487548) (lf 119401) (lf 119401))) (node (node (lf 40185479) (lf 51179616) (lf 40185479) (lf 40185479)) (node (lf 7395894803) (lf 14043233425462) (lf 7395894803) (lf 7395894803)) (node (lf 16247379040964) (lf 14315683858444) (lf 16247379040964) (lf 16247379040964)) (node (lf 62770863) (lf 8174478943081510) (lf 62770863) (lf 62770863))) (node (node (lf 25677344399) (lf 12527360036888) (lf 25677344399) (lf 25677344399)) (node (lf 7664855593) (lf 14596203128910) (lf 7664855593) (lf 7664855593)) (node (lf 6128983214411523140) (lf 15964430716942) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64874167) (lf 8317003675764778) (lf 64874167) (lf 64874167)))) (node (node (node (lf 4758337233298133510) (lf 202021) (lf 8317006091683900) (lf 4758337233298133510)) (node (lf 8245948290253962) (lf 23386414120) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 8470158879) (lf 5217063493704712) (lf 8470158879) (lf 8470158879)) (node (lf 118501) (lf 12116681580580) (lf 118501) (lf 118501))) (node (node (lf 9575653213215752) (lf 215393) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 25682075303) (lf 23379083310) (lf 25682075303) (lf 25682075303)) (node (lf 31325523653) (lf 8316449356544008) (lf 31325523653) (lf 31325523653)) (node (lf 120427) (lf 7329778860313636) (lf 120427) (lf 120427))) (node (node (lf 24870465161) (lf 10877037198352) (lf 24870465161) (lf 24870465161)) (node (lf 8202250803) (lf 24996003898) (lf 8202250803) (lf 8202250803)) (node (lf 14321487285390) (lf 13079533868044) (lf 14321487285390) (lf 14321487285390)) (node (lf 15195230769) (lf 6697697377021990) (lf 15195230769) (lf 15195230769))) (node (node (lf 87715) (lf 14176633782296) (lf 87715) (lf 87715)) (node (lf 16257413673) (lf 14522662278152) (lf 16257413673) (lf 16257413673)) (node (lf 6165082517612825622) (lf 8597100506931214) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 32828013) (lf 7331017421516848) (lf 32828013) (lf 32828013))))) (node (node (node (node (lf 99975) (lf 31777345) (lf 8600953361059888) (lf 99975)) (node (lf 5299825683971458054) (lf 21237884958) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 33738816187) (lf 14522132745252) (lf 33738816187) (lf 33738816187)) (node (lf 31765017) (lf 12253580518420) (lf 31765017) (lf 31765017))) (node (node (lf 44906123) (lf 220469) (lf 44906123) (lf 44906123)) (node (lf 14641547789) (lf 14183076237352) (lf 14641547789) (lf 14641547789)) (node (lf 17070649) (lf 12665894236168) (lf 17070649) (lf 17070649)) (node (lf 30722629) (lf 12667242704938) (lf 30722629) (lf 30722629))) (node (node (lf 4938833749578622995) (lf 207215) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 90673) (lf 24460160052) (lf 90673) (lf 90673)) (node (lf 54368971) (lf 11702186289164) (lf 54368971) (lf 54368971)) (node (lf 6561611630827837484) (lf 7330603494040612) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 79499) (lf 16512031162384) (lf 79499) (lf 79499)) (node (lf 5552520258781464596) (lf 28486707264) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 13040390673) (lf 13081412923404) (lf 13040390673) (lf 13040390673)) (node (lf 16593130201264) (lf 8600952018882598) (lf 16593130201264) (lf 16593130201264)))) (node (node (node (lf 39129733) (lf 203021) (lf 8600953629495346) (lf 39129733)) (node (lf 14107824679) (lf 13765126950942) (lf 14107824679) (lf 14107824679)) (node (lf 8809174868251802) (lf 14526160865322) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 128723) (lf 8174201649253396) (lf 128723) (lf 128723))) (node (node (lf 10615537167) (lf 222127) (lf 10615537167) (lf 10615537167)) (node (lf 16243074880676) (lf 11980288056364) (lf 16243074880676) (lf 16243074880676)) (node (lf 30791799493) (lf 6485350165793800) (lf 30791799493) (lf 30791799493)) (node (lf 31248999) (lf 12943194355762) (lf 31248999) (lf 31248999))) (node (node (lf 40184453) (lf 14044991363118) (lf 40184453) (lf 40184453)) (node (lf 5480322201191206928) (lf 31506484) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 5984586550283113540) (lf 27959271436) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 6597218146260130862) (lf 8597928093448228) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 29577262228) (lf 14587881629712) (lf 29577262228) (lf 29577262228)) (node (lf 25683650215) (lf 26876112968) (lf 25683650215) (lf 25683650215)) (node (lf 16520780026000) (lf 16798721298444) (lf 16520780026000) (lf 16520780026000)) (node (lf 6705727369733253172) (lf 8175441552633898) (lf 6705727369733253172) (lf 6705727369733253172)))) (node (node (node (lf 43851399) (lf 211225) (lf 8319479455993912) (lf 43851399)) (node (lf 5372024291182269986) (lf 21238956062) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 49641133) (lf 16798746208360) (lf 49641133) (lf 49641133)) (node (lf 49759) (lf 6908801195208724) (lf 49759) (lf 49759))) (node (node (lf 74257) (lf 212309) (lf 74257) (lf 74257)) (node (lf 8468059663) (lf 23116955692) (lf 8468059663) (lf 8468059663)) (node (lf 60661447) (lf 7330599735944200) (lf 60661447) (lf 60661447)) (node (lf 6489131342348980264) (lf 16380510395452) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 41758343) (lf 51181688) (lf 41758343) (lf 41758343)) (node (lf 5516420955310679586) (lf 14592989243446) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 14919441935) (lf 11704602217484) (lf 14919441935) (lf 14919441935)) (node (lf 15195757161) (lf 6486041387098150) (lf 15195757161) (lf 15195757161))) (node (node (lf 13078217174158) (lf 11977615236120) (lf 13078217174158) (lf 13078217174158)) (node (lf 8739122713) (lf 16520354783310) (lf 8739122713) (lf 8739122713)) (node (lf 29181184661) (lf 8174063404992526) (lf 29181184661) (lf 29181184661)) (node (lf 31780469) (lf 8600952555753514) (lf 31780469) (lf 31780469)))) (node (node (node (lf 27017941639) (lf 197927) (lf 8599305704218684) (lf 27017941639)) (node (lf 6588487181) (lf 28476205096) (lf 6588487181) (lf 6588487181)) (node (lf 25684700831) (lf 6202225919532040) (lf 25684700831) (lf 25684700831)) (node (lf 124647) (lf 13078754262052) (lf 124647) (lf 124647))) (node (node (lf 23798817423) (lf 221537) (lf 23798817423) (lf 23798817423)) (node (lf 32128197295) (lf 13767280726062) (lf 32128197295) (lf 32128197295)) (node (lf 29180138181) (lf 7331836686534664) (lf 29180138181) (lf 29180138181)) (node (lf 62773995) (lf 6274522567693348) (lf 62773995) (lf 62773995))) (node (node (lf 24870464137) (lf 14587878461456) (lf 24870464137) (lf 24870464137)) (node (lf 8201201189) (lf 14183076237376) (lf 8201201189) (lf 8201201189)) (node (lf 107089) (lf 16240641856524) (lf 107089) (lf 107089)) (node (lf 15194169905) (lf 8597653483974694) (lf 15194169905) (lf 15194169905))) (node (node (lf 5262036981152760836) (lf 7472851201331224) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 5624718865319612440) (lf 15971274248200) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 111255) (lf 6627325411094542) (lf 111255) (lf 111255)) (node (lf 6849877879488034876) (lf 8597654826151984) (lf 6849877879488034876) (lf 6849877879488034876)))))) (node (node (node (node (node (lf 5639) (lf 65662142) (lf 8386823469955120) (lf 5639)) (node (lf 30781295237) (lf 14588961663000) (lf 30781295237) (lf 30781295237)) (node (lf 48589976) (lf 28366627852) (lf 48589976) (lf 48589976)) (node (lf 102039) (lf 8597650262749198) (lf 102039) (lf 102039))) (node (node (lf 13763258682500) (lf 197931) (lf 8599306777960516) (lf 13763258682500)) (node (lf 8199099917) (lf 24452820008) (lf 8199099917) (lf 8199099917)) (node (lf 50163375) (lf 5780425768183816) (lf 50163375) (lf 50163375)) (node (lf 120483) (lf 16377289169956) (lf 120483) (lf 120483))) (node (node (lf 28097979017) (lf 202089) (lf 28097979017) (lf 28097979017)) (node (lf 25681548943) (lf 14591914453038) (lf 25681548943) (lf 25681548943)) (node (lf 31325522569) (lf 8599298724896776) (lf 31325522569) (lf 31325522569)) (node (lf 62772939) (lf 8596691142857764) (lf 62772939) (lf 62772939))) (node (node (lf 29173826201) (lf 11976548834320) (lf 29173826201) (lf 29173826201)) (node (lf 15717393941) (lf 14183613110336) (lf 15717393941) (lf 15717393941)) (node (lf 13040393801) (lf 13492657610764) (lf 13040393801) (lf 13040393801)) (node (lf 32409244337) (lf 8316453383075878) (lf 32409244337) (lf 32409244337)))) (node (node (node (lf 6836920372497540) (lf 201607) (lf 8175442626375730) (lf 6836920372497540)) (node (lf 15828877395078) (lf 12528183700510) (lf 15828877395078) (lf 15828877395078)) (node (lf 33738290859) (lf 14525085546532) (lf 33738290859) (lf 33738290859)) (node (lf 47691) (lf 5992633124538388) (lf 47691) (lf 47691))) (node (node (lf 9434636550935556) (lf 210235) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 25412589221) (lf 27405621288) (lf 25412589221) (lf 25412589221)) (node (lf 36419) (lf 5851894024521736) (lf 36419) (lf 36419)) (node (lf 61196997) (lf 16378094476330) (lf 61196997) (lf 61196997))) (node (node (lf 7400970914441363) (lf 207221) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 6589010449) (lf 31490100) (lf 6589010449) (lf 6589010449)) (node (lf 61707915) (lf 16237689055244) (lf 61707915) (lf 61707915)) (node (lf 32408705709) (lf 7331015810904100) (lf 32408705709) (lf 32408705709))) (node (node (lf 49100435) (lf 7472850127589392) (lf 49100435) (lf 49100435)) (node (lf 5588619561984091158) (lf 32244817984) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 32401366733) (lf 16792278822924) (lf 32401366733) (lf 32401366733)) (node (lf 65923827) (lf 6908254392180778) (lf 65923827) (lf 65923827)))) (node (node (node (lf 51726981) (lf 208143) (lf 8316455798995000) (lf 51726981)) (node (lf 7661177353) (lf 8458289310373918) (lf 7661177353) (lf 7661177353)) (node (lf 8202775085) (lf 16795916888106) (lf 8202775085) (lf 8202775085)) (node (lf 17209452237978) (lf 6486038971179028) (lf 17209452237978) (lf 17209452237978))) (node (node (lf 23526186631) (lf 209221) (lf 23526186631) (lf 23526186631)) (node (lf 6589011471) (lf 23102253100) (lf 6589011471) (lf 6589011471)) (node (lf 8036632798268098) (lf 6204150064894984) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64869095) (lf 12943999662136) (lf 64869095) (lf 64869095))) (node (node (lf 77335) (lf 42778688) (lf 77335) (lf 77335)) (node (lf 23802239120) (lf 14043220836406) (lf 23802239120) (lf 23802239120)) (node (lf 31864494789) (lf 11429454825484) (lf 31864494789) (lf 31864494789)) (node (lf 32409245391) (lf 8600951750447140) (lf 32409245391) (lf 32409245391))) (node (node (lf 10069198377858062) (lf 19359907856) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8668436978558118) (lf 14595940984908) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 42515) (lf 8595176361568270) (lf 42515) (lf 42515)) (node (lf 32946899156) (lf 7331291494119466) (lf 32946899156) (lf 32946899156)))) (node (node (node (lf 5509489161) (lf 213279) (lf 8601366751665208) (lf 5509489161)) (node (lf 25144153739) (lf 23110637608) (lf 25144153739) (lf 25144153739)) (node (lf 8740697631) (lf 11700575672328) (lf 8740697631) (lf 8740697631)) (node (lf 54885) (lf 8597925945964564) (lf 54885) (lf 54885))) (node (node (lf 10876100105) (lf 210267) (lf 10876100105) (lf 10876100105)) (node (lf 14910508559) (lf 6556823522405422) (lf 14910508559) (lf 14910508559)) (node (lf 14114132549) (lf 8175436989231112) (lf 14114132549) (lf 14114132549)) (node (lf 32407669449) (lf 16793901000772) (lf 32407669449) (lf 32407669449))) (node (node (lf 7656974857) (lf 10464720334864) (lf 7656974857) (lf 7656974857)) (node (lf 32662972051) (lf 14181197185082) (lf 32662972051) (lf 32662972051)) (node (lf 6020685853350202382) (lf 15965226028044) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 15195755089) (lf 8315628749348902) (lf 15195755089) (lf 15195755089))) (node (node (lf 21650550928) (lf 12527362665496) (lf 21650550928) (lf 21650550928)) (node (lf 8739121705) (lf 28486725716) (lf 8739121705) (lf 8739121705)) (node (lf 7755433910044820) (lf 6485625849009166) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 128635) (lf 8175030041076784) (lf 128635) (lf 128635))))) (node (node (node (node (lf 71301) (lf 32830065) (lf 8176266991667248) (lf 71301)) (node (lf 30644978820) (lf 11978407432222) (lf 30644978820) (lf 30644978820)) (node (lf 8471737899) (lf 14525079779342) (lf 8471737899) (lf 8471737899)) (node (lf 23374409) (lf 8386818906552334) (lf 23374409) (lf 23374409))) (node (node (lf 71179) (lf 208171) (lf 8601369972890704) (lf 71179)) (node (lf 6588484109) (lf 27400372264) (lf 6588484109) (lf 6588484109)) (node (lf 8740698681) (lf 6624850704607240) (lf 8740698681) (lf 8740698681)) (node (lf 28627557) (lf 12941583743014) (lf 28627557) (lf 28627557))) (node (node (lf 14317311564936) (lf 203117) (lf 14317311564936) (lf 14317311564936)) (node (lf 32128196263) (lf 16516059815982) (lf 32128196263) (lf 32128196263)) (node (lf 7614145052117128) (lf 12113699413004) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 8812479994762410) (lf 7330466055086116) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 7612490269928596) (lf 19358836752) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 7664323093) (lf 27412961344) (lf 7664323093) (lf 7664323093)) (node (lf 15187877393) (lf 16791205077004) (lf 15187877393) (lf 15187877393)) (node (lf 32408707761) (lf 8598065800838182) (lf 32408707761) (lf 32408707761)))) (node (node (node (lf 18092549) (lf 208131) (lf 8597929972496434) (lf 18092549)) (node (lf 7661178405) (lf 14039999610910) (lf 7661178405) (lf 7661178405)) (node (lf 25145726619) (lf 14522670142502) (lf 25145726619) (lf 25145726619)) (node (lf 38427) (lf 6625951826855956) (lf 38427) (lf 38427))) (node (node (lf 9434640309819908) (lf 198973) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 31856089765) (lf 28485658664) (lf 31856089765) (lf 31856089765)) (node (lf 100933) (lf 6485212726839304) (lf 100933) (lf 100933)) (node (lf 62245541) (lf 12942925920304) (lf 62245541) (lf 62245541))) (node (node (lf 7120103941) (lf 201607) (lf 7120103941) (lf 7120103941)) (node (lf 8737020433) (lf 26876088372) (lf 8737020433) (lf 8737020433)) (node (lf 10354461197) (lf 22858978316) (lf 10354461197) (lf 10354461197)) (node (lf 8460567284127916) (lf 8597653215539236) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 49627797) (lf 13763255242768) (lf 49627797) (lf 49627797)) (node (lf 24878343831) (lf 14045642004552) (lf 24878343831) (lf 24878343831)) (node (lf 32401366673) (lf 15968178829324) (lf 32401366673) (lf 32401366673)) (node (lf 8813030826419378) (lf 8597104265027626) (lf 8813030826419378) (lf 8813030826419378)))) (node (node (node (lf 10228231) (lf 218385) (lf 8598068216757304) (lf 10228231)) (node (lf 14107828777) (lf 8458426749328414) (lf 14107828777) (lf 14107828777)) (node (lf 16794286645) (lf 14526162962482) (lf 16794286645) (lf 16794286645)) (node (lf 32817757) (lf 6626913899537428) (lf 32817757) (lf 32817757))) (node (node (lf 27829019279) (lf 211277) (lf 27829019279) (lf 27829019279)) (node (lf 14911036967) (lf 14041878659116) (lf 14911036967) (lf 14911036967)) (node (lf 8036632797480068) (lf 8315212405953544) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64868007) (lf 15967656661048) (lf 64868007) (lf 64868007))) (node (node (lf 14433815) (lf 42793024) (lf 14433815) (lf 14433815)) (node (lf 32258742416) (lf 13768348176438) (lf 32258742416) (lf 32258742416)) (node (lf 16245767640260) (lf 12666410125324) (lf 16245767640260) (lf 16245767640260)) (node (lf 63299247) (lf 6485629070234662) (lf 63299247) (lf 63299247))) (node (node (lf 25677872791) (lf 10878103600152) (lf 25677872791) (lf 25677872791)) (node (lf 8668436843023510) (lf 27412971596) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 108179) (lf 12665895809038) (lf 108179) (lf 108179)) (node (lf 31780407) (lf 8175853869497386) (lf 31780407) (lf 31780407)))) (node (node (node (lf 4757210232804084740) (lf 220447) (lf 8386962519522364) (lf 4757210232804084740)) (node (lf 8245948290520738) (lf 14042147085352) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 8471211567) (lf 14311925749768) (lf 8471211567) (lf 8471211567)) (node (lf 58983) (lf 8601224480872468) (lf 58983) (lf 58983))) (node (node (lf 10884489741) (lf 207763) (lf 10884489741) (lf 10884489741)) (node (lf 25682075307) (lf 13767268139054) (lf 25682075307) (lf 25682075307)) (node (lf 5912387943877872708) (lf 6909074462504968) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 31333140680) (lf 6203878945082404) (lf 31333140680) (lf 31333140680))) (node (node (lf 24870465173) (lf 10877029858320) (lf 24870465173) (lf 24870465173)) (node (lf 16654588003474) (lf 14043769247802) (lf 16654588003474) (lf 16654588003474)) (node (lf 27836386959) (lf 12254897001484) (lf 27836386959) (lf 27836386959)) (node (lf 15195742769) (lf 8175028698899494) (lf 15195742769) (lf 15195742769))) (node (node (lf 26147) (lf 12802248963096) (lf 26147) (lf 26147)) (node (lf 16255314473) (lf 32244822128) (lf 16255314473) (lf 16255314473)) (node (lf 61017) (lf 6486038165872654) (lf 61017) (lf 61017)) (node (lf 128699) (lf 6627329974497328) (lf 128699) (lf 128699))))) (node (node (node (node (lf 71303) (lf 32825921) (lf 8388197859500080) (lf 71303)) (node (lf 5298136284355380230) (lf 11978420542494) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 5660817894048289818) (lf 16246155302932) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 31769177) (lf 11291507836948) (lf 31769177) (lf 31769177))) (node (node (lf 40705675) (lf 203057) (lf 40705675) (lf 40705675)) (node (lf 14642600461) (lf 31490088) (lf 14642600461) (lf 14642600461)) (node (lf 17071673) (lf 11703821554696) (lf 17071673) (lf 17071673)) (node (lf 30726757) (lf 16377557605414) (lf 30726757) (lf 30726757))) (node (node (lf 6040083) (lf 201071) (lf 6040083) (lf 6040083)) (node (lf 8385998717799566) (lf 14592978742324) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 8177645701662856) (lf 14312731057164) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 6561189211801688108) (lf 6486178557617188) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 15482395) (lf 14175560040464) (lf 15482395) (lf 15482395)) (node (lf 15719492133) (lf 27681397824) (lf 15719492133) (lf 15719492133)) (node (lf 13040392721) (lf 16379155080204) (lf 13040392721) (lf 13040392721)) (node (lf 8495820645179568) (lf 8388196517322790) (lf 8495820645179568) (lf 8495820645179568)))) (node (node (node (lf 9710085) (lf 206089) (lf 8177091893829682) (lf 9710085)) (node (lf 6587436553) (lf 16513910210590) (lf 6587436553) (lf 6587436553)) (node (lf 8809175004832922) (lf 14524550246442) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 128733) (lf 8596276678510612) (lf 128733) (lf 128733))) (node (node (lf 6316368399) (lf 211265) (lf 6316368399) (lf 6316368399)) (node (lf 8316454742348964) (lf 32243769384) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 5840189336935760900) (lf 8596275067897864) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 8601235784829092) (lf 16241460828208) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 9716666118187524) (lf 211867) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 5480322201191733288) (lf 28479367220) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 14651005453) (lf 25274906636) (lf 14651005453) (lf 14651005453)) (node (lf 122479) (lf 8175715625236516) (lf 122479) (lf 122479))) (node (node (lf 25274954900) (lf 14175564766224) (lf 25274954900) (lf 25274954900)) (node (lf 33201943223) (lf 14595404113992) (lf 33201943223) (lf 33201943223)) (node (lf 32401363601) (lf 16244131530764) (lf 32401363601) (lf 32401363601)) (node (lf 16271059509) (lf 8597241703982122) (lf 16271059509) (lf 16271059509)))) (node (node (node (lf 43848327) (lf 202005) (lf 8177092699136056) (lf 43848327)) (node (lf 7931189803) (lf 14589768017950) (lf 7931189803) (lf 7931189803)) (node (lf 5696917197384345644) (lf 16795920558136) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 58043085) (lf 8597238751192084) (lf 58043085) (lf 58043085))) (node (node (lf 7259959083474570) (lf 221519) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8468059687) (lf 7191378906877996) (lf 8468059687) (lf 8468059687)) (node (lf 54366919) (lf 8174887233413128) (lf 54366919) (lf 54366919)) (node (lf 16267907625) (lf 14318926078012) (lf 16267907625) (lf 16267907625))) (node (node (lf 48050839) (lf 42793056) (lf 48050839) (lf 48050839)) (node (lf 15449483827) (lf 14180665039926) (lf 15449483827) (lf 15449483827)) (node (lf 106063) (lf 15964957591564) (lf 106063) (lf 106063)) (node (lf 62758575) (lf 8315216432485414) (lf 62758575) (lf 62758575))) (node (node (lf 11016497343630) (lf 20417892376) (lf 11016497343630) (lf 11016497343630)) (node (lf 7664855577) (lf 16520352677966) (lf 7664855577) (lf 7664855577)) (node (lf 6128138514200037396) (lf 16789064443918) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 126695) (lf 8177090820087850) (lf 126695) (lf 126695)))) (node (node (node (lf 4758337233298133508) (lf 204069) (lf 8177093236006972) (lf 4758337233298133508)) (node (lf 88621) (lf 24979728424) (lf 88621) (lf 88621)) (node (lf 11193036841708590) (lf 11014210853896) (lf 11193036841708590) (lf 11193036841708590)) (node (lf 120549) (lf 12254120535076) (lf 120549) (lf 120549))) (node (node (lf 21647138441) (lf 217441) (lf 21647138441) (lf 21647138441)) (node (lf 23802498703) (lf 16516057694254) (lf 23802498703) (lf 23802498703)) (node (lf 27030030985) (lf 8386818101245960) (lf 27030030985) (lf 27030030985)) (node (lf 29153899) (lf 8174203796737060) (lf 29153899) (lf 29153899))) (node (node (lf 21649238665) (lf 11976528384016) (lf 21649238665) (lf 21649238665)) (node (lf 7664330277) (lf 24997052474) (lf 7664330277) (lf 7664330277)) (node (lf 16383207117966) (lf 13491852301324) (lf 16383207117966) (lf 16383207117966)) (node (lf 29678129) (lf 7331016079339558) (lf 29678129) (lf 29678129))) (node (node (lf 91811) (lf 20426293272) (lf 91811) (lf 91811)) (node (lf 16257413657) (lf 14311926571016) (lf 16257413657) (lf 16257413657)) (node (lf 111315) (lf 6486175604827150) (lf 111315) (lf 111315)) (node (lf 32827965) (lf 8175442357940272) (lf 32827965) (lf 32827965))))) (node (node (node (node (lf 75403) (lf 31769153) (lf 8601228238968880) (lf 75403)) (node (lf 5299825684776764422) (lf 21238933534) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 25416263339) (lf 14522669618212) (lf 25416263339) (lf 25416263339)) (node (lf 56994505) (lf 12665897381908) (lf 56994505) (lf 56994505))) (node (node (lf 53302923) (lf 210231) (lf 53302923) (lf 53302923)) (node (lf 14645746189) (lf 14595394670632) (lf 14645746189) (lf 14645746189)) (node (lf 17070641) (lf 12940772145160) (lf 17070641) (lf 17070641)) (node (lf 30722597) (lf 12942120613930) (lf 30722597) (lf 30722597))) (node (node (lf 39660179) (lf 209263) (lf 39660179) (lf 39660179)) (node (lf 6589012521) (lf 14043757704244) (lf 6589012521) (lf 6589012521)) (node (lf 61709003) (lf 12114504722444) (lf 61709003) (lf 61709003)) (node (lf 32408721101) (lf 8386134664569892) (lf 32408721101) (lf 32408721101))) (node (node (lf 95899) (lf 19358842896) (lf 95899) (lf 95899)) (node (lf 93751) (lf 32241664064) (lf 93751) (lf 93751)) (node (lf 15192072721) (lf 13493731356684) (lf 15192072721) (lf 15192072721)) (node (lf 124531) (lf 8601364335746086) (lf 124531) (lf 124531)))) (node (node (node (lf 43324037) (lf 206093) (lf 8601228507404338) (lf 43324037)) (node (lf 14103629321) (lf 8458014432464926) (lf 14103629321) (lf 14103629321)) (node (lf 96829) (lf 14527771484202) (lf 96829) (lf 96829)) (node (lf 108187) (lf 6204151675507732) (lf 108187) (lf 108187))) (node (node (lf 4866635141830415366) (lf 198981) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 16243075668644) (lf 11980291202092) (lf 16243075668644) (lf 16243075668644)) (node (lf 28641168005) (lf 6626087655197704) (lf 28641168005) (lf 28641168005)) (node (lf 27577927) (lf 13080633310258) (lf 27577927) (lf 27577927))) (node (node (lf 55915157) (lf 27431573556) (lf 55915157) (lf 55915157)) (node (lf 23802501777) (lf 32555060) (lf 23802501777) (lf 23802501777)) (node (lf 28105348805) (lf 31180509196) (lf 28105348805) (lf 28105348805)) (node (lf 12885191691901998) (lf 8598065532402724) (lf 12885191691901998) (lf 12885191691901998))) (node (node (lf 29577265300) (lf 14587887921168) (lf 29577265300) (lf 29577265300)) (node (lf 25683650199) (lf 14183617829964) (lf 25683650199) (lf 25683650199)) (node (lf 16520779501712) (lf 16799258171404) (lf 16520779501712) (lf 16520779501712)) (node (lf 32946899156) (lf 8316179042037802) (lf 32946899156) (lf 32946899156)))) (node (node (node (lf 52240007) (lf 213273) (lf 8389848200695864) (lf 52240007)) (node (lf 5372023466279846922) (lf 16513913380894) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 49640620) (lf 16799283079276) (lf 49640620) (lf 49640620)) (node (lf 48719) (lf 7331013663420436) (lf 48719) (lf 48719))) (node (node (lf 2285640201) (lf 221525) (lf 2285640201) (lf 2285640201)) (node (lf 14914706987) (lf 23118004268) (lf 14914706987) (lf 14914706987)) (node (lf 54365831) (lf 8175024672367624) (lf 54365831) (lf 54365831)) (node (lf 6489412817325690920) (lf 16792827258940) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 48053911) (lf 10464704606224) (lf 48053911) (lf 48053911)) (node (lf 5516420680164066322) (lf 24459132982) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 6020685853485732934) (lf 12116920650764) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 29679213) (lf 6626778876502054) (lf 29679213) (lf 29679213))) (node (node (lf 13078081645710) (lf 12527360043032) (lf 13078081645710) (lf 13078081645710)) (node (lf 16257413687) (lf 16520355831886) (lf 16257413687) (lf 16257413687)) (node (lf 32940337813) (lf 8596275873204238) (lf 32940337813) (lf 32940337813)) (node (lf 31779433) (lf 8601227433662506) (lf 31779433) (lf 31779433)))) (node (node (node (lf 20573393541) (lf 200999) (lf 8319479992864828) (lf 20573393541)) (node (lf 14642600491) (lf 32241641512) (lf 14642600491) (lf 14642600491)) (node (lf 50165431) (lf 6272594664233992) (lf 50165431) (lf 50165431)) (node (lf 118467) (lf 13491071125540) (lf 118467) (lf 118467))) (node (node (lf 28093784719) (lf 197987) (lf 28093784719) (lf 28093784719)) (node (lf 32124526223) (lf 14042159683630) (lf 32124526223) (lf 32124526223)) (node (lf 31327621829) (lf 8176261622958088) (lf 31327621829) (lf 31327621829)) (node (lf 65919723) (lf 6485628801799204) (lf 65919723) (lf 65919723))) (node (node (lf 29165431433) (lf 19352539152) (lf 29165431433) (lf 29165431433)) (node (lf 8201201173) (lf 26868748352) (lf 8201201173) (lf 8201201173)) (node (lf 10892384841) (lf 16790399767564) (lf 10892384841) (lf 10892384841)) (node (lf 32409246441) (lf 6697972254930982) (lf 32409246441) (lf 32409246441))) (node (node (lf 5263726381306497570) (lf 14039199553560) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 48589976) (lf 28358748172) (lf 48589976) (lf 48589976)) (node (lf 108231) (lf 6908800389902350) (lf 108231) (lf 108231)) (node (lf 65924799) (lf 6909079831214128) (lf 65924799) (lf 65924799)))))) (node (node (node (node (node (lf 9739) (lf 65658046) (lf 8597929704060976) (lf 9739)) (node (lf 23128786052) (lf 20432601112) (lf 23128786052) (lf 23128786052)) (node (lf 94872) (lf 28369254412) (lf 94872) (lf 94872)) (node (lf 126615) (lf 7331287736023054) (lf 126615) (lf 126615))) (node (node (lf 13764332424324) (lf 199979) (lf 8600956045414468) (lf 13764332424324)) (node (lf 14645746219) (lf 24459111464) (lf 14645746219) (lf 14645746219)) (node (lf 50163359) (lf 5850794512885768) (lf 50163359) (lf 50163359)) (node (lf 124579) (lf 16789606033444) (lf 124579) (lf 124579))) (node (node (lf 28097987217) (lf 207209) (lf 28097987217) (lf 28097987217)) (node (lf 32128196267) (lf 16516057710638) (lf 32128196267) (lf 32128196267)) (node (lf 31327621769) (lf 8319473013542920) (lf 31327621769) (lf 31327621769)) (node (lf 62772907) (lf 6274934884556836) (lf 62772907) (lf 62772907))) (node (node (lf 29173822089) (lf 13763241601040) (lf 29173822089) (lf 29173822089)) (node (lf 8202250789) (lf 14595931543616) (lf 8202250789) (lf 8202250789)) (node (lf 10892382737) (lf 14317294477324) (lf 10892382737) (lf 10892382737)) (node (lf 32409232049) (lf 8386822127777830) (lf 32409232049) (lf 32409232049)))) (node (node (node (lf 68101) (lf 203659) (lf 8316180115779634) (lf 68101)) (node (lf 15829951136902) (lf 12803045880862) (lf 15829951136902) (lf 15829951136902)) (node (lf 25684698795) (lf 15971281588260) (lf 25684698795) (lf 25684698795)) (node (lf 47643) (lf 6203739358644244) (lf 47643) (lf 47643))) (node (node (lf 4830535838627795972) (lf 212283) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31855040165) (lf 27411912744) (lf 31855040165) (lf 31855040165)) (node (lf 101059) (lf 5992631513925640) (lf 101059) (lf 101059)) (node (lf 61196965) (lf 16790411339818) (lf 61196965) (lf 61196965))) (node (node (lf 76309) (lf 203659) (lf 76309) (lf 76309)) (node (lf 8737021457) (lf 32538676) (lf 8737021457) (lf 8737021457)) (node (lf 8247326714725514) (lf 16787446966284) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 31869737645) (lf 8175440747327524) (lf 31869737645) (lf 31869737645))) (node (node (lf 49100427) (lf 13763247902736) (lf 49100427) (lf 49100427)) (node (lf 5588619561984085014) (lf 32567360) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 28105874065) (lf 13081949796364) (lf 28105874065) (lf 28105874065)) (node (lf 64349875) (lf 7330466860392490) (lf 64349875) (lf 64349875)))) (node (node (node (lf 13491068014725) (lf 211217) (lf 8386824543696952) (lf 13491068014725)) (node (lf 14107824677) (lf 14040011151390) (lf 14107824677) (lf 14107824677)) (node (lf 16793237045) (lf 14525088692272) (lf 16793237045) (lf 16793237045)) (node (lf 113245) (lf 8315626333429780) (lf 113245) (lf 113245))) (node (node (lf 27821153927) (lf 206151) (lf 27821153927) (lf 27821153927)) (node (lf 14911036971) (lf 14041878652972) (lf 14911036971) (lf 14911036971)) (node (lf 7473132551373956) (lf 6485625043702792) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61198023) (lf 13081438616632) (lf 61198023) (lf 61198023))) (node (node (lf 8139287) (lf 51167296) (lf 8139287) (lf 8139287)) (node (lf 32258743468) (lf 24452825142) (lf 32258743468) (lf 32258743468)) (node (lf 31867640517) (lf 11704333781004) (lf 31867640517) (lf 31867640517)) (node (lf 63299303) (lf 8601364067310628) (lf 63299303) (lf 63299303))) (node (node (lf 10069198377856014) (lf 16512033284112) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8668436978558102) (lf 14595942033484) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 109267) (lf 11291506264078) (lf 109267) (lf 109267)) (node (lf 64342228) (lf 8175716430542890) (lf 64342228) (lf 64342228)))) (node (node (node (lf 9804456457) (lf 215327) (lf 7331431348993084) (lf 9804456457)) (node (lf 31590275755) (lf 23117977640) (lf 31590275755) (lf 31590275755)) (node (lf 8740695599) (lf 12112894105608) (lf 8740695599) (lf 8740695599)) (node (lf 58981) (lf 8598063384919060) (lf 58981) (lf 58981))) (node (node (lf 10884489743) (lf 212315) (lf 10884489743) (lf 10884489743)) (node (lf 14914706959) (lf 12530315455534) (lf 14914706959) (lf 14914706959)) (node (lf 10890807817) (lf 8316174478635016) (lf 10890807817) (lf 10890807817)) (node (lf 16524007557320) (lf 16245755795536) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 9857679021583380) (lf 10877021469712) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 32664020627) (lf 24989696058) (lf 32664020627) (lf 32664020627)) (node (lf 28105873039) (lf 16240104983564) (lf 28105873039) (lf 28105873039)) (node (lf 15195755057) (lf 8597103728156710) (lf 15195755057) (lf 15195755057))) (node (node (lf 18979) (lf 12527371054104) (lf 18979) (lf 18979)) (node (lf 8739121689) (lf 32243769440) (lf 8739121689) (lf 8739121689)) (node (lf 8600134121530516) (lf 6626363338413070) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32831035) (lf 8315767530480688) (lf 32831035) (lf 32831035))))) (node (node (node (node (lf 75397) (lf 32830049) (lf 8317004481071152) (lf 75397)) (node (lf 15691169481860) (lf 6415534129699870) (lf 15691169481860) (lf 15691169481860)) (node (lf 8202774059) (lf 16795909548046) (lf 8202774059) (lf 8202774059)) (node (lf 31765077) (lf 8175850111400974) (lf 31765077) (lf 31765077))) (node (node (lf 3938827) (lf 216367) (lf 8601373194116200) (lf 3938827)) (node (lf 14642600485) (lf 27669332008) (lf 14642600485) (lf 14642600485)) (node (lf 8740698673) (lf 7328538151626760) (lf 8740698673) (lf 8740698673)) (node (lf 30724709) (lf 13079022697510) (lf 30724709) (lf 30724709))) (node (node (lf 14317315498638) (lf 207213) (lf 14317315498638) (lf 14317315498638)) (node (lf 32123997839) (lf 16516060864558) (lf 32123997839) (lf 32123997839)) (node (lf 8177095005538440) (lf 12251138890764) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 121453) (lf 8174890991509540) (lf 121453) (lf 121453))) (node (node (lf 7612489329617032) (lf 19359885328) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 15718443557) (lf 27674057792) (lf 15718443557) (lf 15718443557)) (node (lf 13040392777) (lf 12668289180684) (lf 13040392777) (lf 13040392777)) (node (lf 32407659185) (lf 8176265649489958) (lf 32407659185) (lf 32407659185)))) (node (node (node (lf 5511685) (lf 209815) (lf 8598067411450930) (lf 5511685)) (node (lf 5513169417) (lf 14177439088670) (lf 5513169417) (lf 5513169417)) (node (lf 33737762475) (lf 16795915839526) (lf 33737762475) (lf 33737762475)) (node (lf 6237280849675981850) (lf 6696320571557908) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 73231) (lf 203069) (lf 73231) (lf 73231)) (node (lf 31859237549) (lf 32241664040) (lf 31859237549) (lf 31859237549)) (node (lf 11428729413) (lf 6625950216243208) (lf 11428729413) (lf 11428729413)) (node (lf 64342725) (lf 13080364874800) (lf 64342725) (lf 64342725))) (node (node (lf 11422413333) (lf 211325) (lf 11422413333) (lf 11422413333)) (node (lf 15179471377) (lf 14595931543604) (lf 15179471377) (lf 15179471377)) (node (lf 14649955853) (lf 23664287756) (lf 14649955853) (lf 14649955853)) (node (lf 16524545464492) (lf 6697971986495524) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 58016405) (lf 7262018771392528) (lf 58016405) (lf 58016405)) (node (lf 33200369331) (lf 14045648296008) (lf 33200369331) (lf 33200369331)) (node (lf 32401365705) (lf 16243057784844) (lf 32401365705) (lf 32401365705)) (node (lf 125557) (lf 6486179362923562) (lf 125557) (lf 125557)))) (node (node (node (lf 10231303) (lf 220433) (lf 8176268065409080) (lf 10231303)) (node (lf 14105727497) (lf 14177451154462) (lf 14105727497) (lf 14105727497)) (node (lf 16794286637) (lf 15971285258290) (lf 16794286637) (lf 16794286637)) (node (lf 24422989) (lf 6697282644239380) (lf 24422989) (lf 24422989))) (node (node (lf 27829026447) (lf 210255) (lf 27829026447) (lf 27829026447)) (node (lf 8468585999) (lf 23110647852) (lf 8468585999) (lf 8468585999)) (node (lf 101959) (lf 6486037360566280) (lf 101959) (lf 101959)) (node (lf 60657319) (lf 16242534570040) (lf 60657319) (lf 60657319))) (node (node (lf 40185491) (lf 51181632) (lf 40185491) (lf 40185491)) (node (lf 91699) (lf 7262023871666230) (lf 91699) (lf 91699)) (node (lf 16247379040970) (lf 12941289080844) (lf 16247379040970) (lf 16247379040970)) (node (lf 32409231023) (lf 6626366559638566) (lf 32409231023) (lf 32409231023))) (node (node (lf 25677872783) (lf 10878110940184) (lf 25677872783) (lf 25677872783)) (node (lf 94777) (lf 16520087396428) (lf 94777) (lf 94777)) (node (lf 109141) (lf 13490529536014) (lf 109141) (lf 109141)) (node (lf 31254071) (lf 8316591358901290) (lf 31254071) (lf 31254071)))) (node (node (node (lf 4758337232222555140) (lf 198949) (lf 7331843665856572) (lf 4758337232222555140)) (node (lf 8245123388097674) (lf 23379074088) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8471211551) (lf 15961199482888) (lf 8471211551) (lf 8471211551)) (node (lf 58987) (lf 11429486808100) (lf 58987) (lf 58987))) (node (node (lf 10884489737) (lf 211297) (lf 10884489737) (lf 10884489737)) (node (lf 23802500751) (lf 14042147094574) (lf 23802500751) (lf 23802500751)) (node (lf 5912387943877871624) (lf 7331286930716680) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 32273452232) (lf 6485353923890212) (lf 32273452232) (lf 32273452232))) (node (node (lf 21649239689) (lf 8455126335372304) (lf 21649239689) (lf 21649239689)) (node (lf 16655124874386) (lf 14043770296378) (lf 16655124874386) (lf 16655124874386)) (node (lf 32132404879) (lf 12667215434764) (lf 32132404879) (lf 32132404879)) (node (lf 29678185) (lf 8386134933005350) (lf 29678185) (lf 29678185))) (node (node (lf 84643) (lf 13764315349016) (lf 84643) (lf 84643)) (node (lf 16255314457) (lf 28364553770) (lf 16255314457) (lf 16255314457)) (node (lf 45591) (lf 6626775655276558) (lf 45591) (lf 45591)) (node (lf 65922747) (lf 6697698719199280) (lf 65922747) (lf 65922747))))) (node (node (node (node (lf 75399) (lf 32817729) (lf 8319478382252080) (lf 75399)) (node (lf 5299825684777029154) (lf 11978427882526) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25685227187) (lf 28364587050) (lf 25685227187) (lf 25685227187)) (node (lf 25473561) (lf 11703824700436) (lf 25473561) (lf 25473561))) (node (node (lf 44899979) (lf 197939) (lf 44899979) (lf 44899979)) (node (lf 8199096845) (lf 32538664) (lf 8199096845) (lf 8199096845)) (node (lf 17071665) (lf 12116138418184) (lf 17071665) (lf 17071665)) (node (lf 28625477) (lf 12117486886954) (lf 28625477) (lf 28625477))) (node (node (lf 7088659) (lf 203119) (lf 7088659) (lf 7088659)) (node (lf 8386960926004366) (lf 24452820020) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 104011) (lf 21513644044) (lf 104011) (lf 104011)) (node (lf 6561611630829410348) (lf 6626916047021092) (lf 6561611630829410348) (lf 6561611630829410348))) (node (node (lf 81563) (lf 14587878473744) (lf 81563) (lf 81563)) (node (lf 15719492117) (lf 28479367232) (lf 15719492117) (lf 15719492117)) (node (lf 15187876369) (lf 16791473513484) (lf 15187876369) (lf 15187876369)) (node (lf 16593399685296) (lf 8599302751428646) (lf 16593399685296) (lf 16593399685296)))) (node (node (node (lf 18098693) (lf 208137) (lf 8599304362041394) (lf 18098693)) (node (lf 14105727527) (lf 21237891102) (lf 14105727527) (lf 14105727527)) (node (lf 8809175004828826) (lf 14525087119402) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 113307) (lf 6485351776406548) (lf 113307) (lf 113307))) (node (node (lf 10611335695) (lf 213313) (lf 10611335695) (lf 10611335695)) (node (lf 16241464267940) (lf 32244817960) (lf 16241464267940) (lf 16241464267940)) (node (lf 28642218693) (lf 6203875186985992) (lf 28642218693) (lf 28642218693)) (node (lf 118375) (lf 16791216646192) (lf 118375) (lf 118375))) (node (node (lf 40184467) (lf 14041878648867) (lf 40184467) (lf 40184467)) (node (lf 5480321169996402704) (lf 28485658676) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 12502469133) (lf 25543343116) (lf 12502469133) (lf 12502469133)) (node (lf 12885191691914318) (lf 8316453114640420) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 29569922196) (lf 8458424870280208) (lf 29569922196) (lf 29569922196)) (node (lf 24878337687) (lf 26875052104) (lf 24878337687) (lf 24878337687)) (node (lf 14390073069712) (lf 16793889441804) (lf 14390073069712) (lf 14390073069712)) (node (lf 16807930421) (lf 6627329169190954) (lf 16807930421) (lf 16807930421)))) (node (node (node (lf 52236935) (lf 205077) (lf 8317830188539960) (lf 52236935)) (node (lf 6320051723) (lf 16513910226974) (lf 6320051723) (lf 6320051723)) (node (lf 11126790997698604) (lf 14527776202812) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 113365) (lf 6627326216400916) (lf 113365) (lf 113365))) (node (node (lf 7259959083474566) (lf 206161) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 6319525391) (lf 7472853885685804) (lf 6319525391) (lf 6319525391)) (node (lf 60658375) (lf 8315624722817032) (lf 60658375) (lf 60658375)) (node (lf 6489413298765219912) (lf 15968193531964) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 41758355) (lf 51181664) (lf 41758355) (lf 41758355)) (node (lf 15449482771) (lf 14592981903414) (lf 15449482771) (lf 15449482771)) (node (lf 10892383815) (lf 16239836547084) (lf 10892383815) (lf 10892383815)) (node (lf 8460704723606702) (lf 8596691411293222) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 13078217176214) (lf 14588952203288) (lf 13078217176214) (lf 13078217176214)) (node (lf 16255315509) (lf 27680358478) (lf 16255315509) (lf 16255315509)) (node (lf 6128983214411523092) (lf 6485213532145678) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 126647) (lf 8319477576945706) (lf 126647) (lf 126647)))) (node (node (node (lf 20573393543) (lf 207141) (lf 8317830725410876) (lf 20573393543)) (node (lf 6588487205) (lf 16803880) (lf 6588487205) (lf 6588487205)) (node (lf 11193036840655902) (lf 5780013451320328) (lf 11193036840655902) (lf 11193036840655902)) (node (lf 124645) (lf 12666437398564) (lf 124645) (lf 124645))) (node (node (lf 23794622089) (lf 218465) (lf 23794622089) (lf 23794622089)) (node (lf 32124526247) (lf 23385374766) (lf 32124526247) (lf 32124526247)) (node (lf 28104298121) (lf 8597924335351816) (lf 28104298121) (lf 28104298121)) (node (lf 28628523) (lf 8596416264948772) (lf 28628523) (lf 28628523))) (node (node (lf 24872563349) (lf 19344150544) (lf 24872563349) (lf 24872563349)) (node (lf 7664330261) (lf 24997064762) (lf 7664330261) (lf 7664330261)) (node (lf 16383207115918) (lf 14316489167884) (lf 16383207115918) (lf 16383207115918)) (node (lf 29676113) (lf 8175441015762982) (lf 29676113) (lf 29676113))) (node (node (lf 84517) (lf 20432584728) (lf 84517) (lf 84517)) (node (lf 16255308313) (lf 14527762571272) (lf 16255308313) (lf 16255308313)) (node (lf 111303) (lf 8175025477673998) (lf 111303) (lf 111303)) (node (lf 32823869) (lf 8316179847344176) (lf 32823869) (lf 32823869))))) (node (node (node (node (lf 83595) (lf 29672001) (lf 8601365677923376) (lf 83595)) (node (lf 31052353159) (lf 6556821374921758) (lf 31052353159) (lf 31052353159)) (node (lf 25416263323) (lf 14523474927652) (lf 25416263323) (lf 25416263323)) (node (lf 56994457) (lf 12940775290900) (lf 56994457) (lf 56994457))) (node (node (lf 13904191757451) (lf 214327) (lf 13904191757451) (lf 13904191757451)) (node (lf 23801976485) (lf 26868748328) (lf 23801976485) (lf 23801976485)) (node (lf 17068593) (lf 14315161690120) (lf 17068593) (lf 17068593)) (node (lf 26511909) (lf 13491876431914) (lf 26511909) (lf 26511909))) (node (node (lf 47000211) (lf 218023) (lf 47000211) (lf 47000211)) (node (lf 8737021485) (lf 27400372276) (lf 8737021485) (lf 8737021485)) (node (lf 53843595) (lf 12251944200204) (lf 53843595) (lf 53843595)) (node (lf 32408721069) (lf 8597240898675748) (lf 32408721069) (lf 32408721069))) (node (node (lf 41760403) (lf 19359891472) (lf 41760403) (lf 41760403)) (node (lf 7664854567) (lf 31506496) (lf 7664854567) (lf 7664854567)) (node (lf 6056785156821782544) (lf 15967641956364) (lf 6056785156821782544) (lf 6056785156821782544)) (node (lf 32303731) (lf 6274935689863210) (lf 32303731) (lf 32303731)))) (node (node (node (lf 51712645) (lf 208141) (lf 6909080904955960) (lf 51712645)) (node (lf 7663276581) (lf 13765133242398) (lf 7663276581) (lf 7663276581)) (node (lf 8740173365) (lf 15971283161130) (lf 8740173365) (lf 8740173365)) (node (lf 128715) (lf 6485626654315540) (lf 128715) (lf 128715))) (node (node (lf 21378702987) (lf 200005) (lf 21378702987) (lf 21378702987)) (node (lf 89647) (lf 7189592200469548) (lf 89647) (lf 89647)) (node (lf 30791801541) (lf 7329775102217224) (lf 30791801541) (lf 30791801541)) (node (lf 27577895) (lf 14317583900722) (lf 27577895) (lf 27577895))) (node (node (lf 28628560517) (lf 25007259706) (lf 28628560517) (lf 28628560517)) (node (lf 32392961709) (lf 32244817972) (lf 32392961709) (lf 32392961709)) (node (lf 31864494795) (lf 31717382156) (lf 31864494795) (lf 31864494795)) (node (lf 12885191690853422) (lf 8177090014781476) (lf 12885191690853422) (lf 12885191690853422))) (node (node (lf 81439) (lf 14587888969744) (lf 81439) (lf 81439)) (node (lf 33199842983) (lf 8458432923343948) (lf 33199842983) (lf 33199842983)) (node (lf 108115) (lf 5780426573490190) (lf 108115) (lf 108115)) (node (lf 64349412) (lf 8597654020845610) (lf 64349412) (lf 64349412)))) (node (node (node (lf 43855495) (lf 214297) (lf 8600954434801720) (lf 43855495)) (node (lf 5372024290913567754) (lf 21238968350) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 97855) (lf 9776422983688) (lf 97855) (lf 97855)) (node (lf 48671) (lf 8316176089247764) (lf 48671) (lf 48671))) (node (node (lf 6581132813) (lf 210263) (lf 6581132813) (lf 6581132813)) (node (lf 14910510607) (lf 23118016556) (lf 14910510607) (lf 14910510607)) (node (lf 8106588688450694) (lf 8597237140579336) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 6489413298765205544) (lf 16793095694398) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 48049799) (lf 7469551592681488) (lf 48049799) (lf 48049799)) (node (lf 5516420955041973266) (lf 24460181558) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 6020121941324106766) (lf 12254360128524) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 15195757137) (lf 6908253855309862) (lf 15195757137) (lf 15195757137))) (node (node (lf 42286745) (lf 20417898520) (lf 42286745) (lf 42286745)) (node (lf 7664849433) (lf 27681419342) (lf 7664849433) (lf 7664849433)) (node (lf 32941386437) (lf 6485350971100174) (lf 32941386437) (lf 32941386437)) (node (lf 31779385) (lf 8601364872617002) (lf 31779385) (lf 31779385)))) (node (node (node (lf 27017945737) (lf 202023) (lf 8389848737566780) (lf 27017945737)) (node (lf 8199099941) (lf 31483944) (lf 8199099941) (lf 8199099941)) (node (lf 50165423) (lf 6624438387743752) (lf 50165423) (lf 50165423)) (node (lf 118435) (lf 14315704852516) (lf 118435) (lf 118435))) (node (node (lf 28097979023) (lf 207203) (lf 28097979023) (lf 28097979023)) (node (lf 25681548967) (lf 14179591298094) (lf 25681548967) (lf 25681548967)) (node (lf 28104297097) (lf 8177086256685064) (lf 28104297097) (lf 28104297097)) (node (lf 62248651) (lf 6626366291203108) (lf 62248651) (lf 62248651))) (node (node (lf 29173822101) (lf 19359879184) (lf 29173822101) (lf 29173822101)) (node (lf 15719492147) (lf 16519547359296) (lf 15719492147) (lf 15719492147)) (node (lf 13040393805) (lf 12255702310924) (lf 13040393805) (lf 13040393805)) (node (lf 32409246417) (lf 6909078489036838) (lf 32409246417) (lf 32409246417))) (node (node (lf 5263725831013024772) (lf 14039206893592) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 94902) (lf 28362950668) (lf 94902) (lf 94902)) (node (lf 126675) (lf 7331012858114062) (lf 126675) (lf 126675)) (node (lf 65920703) (lf 7331292299425840) (lf 65920703) (lf 65920703)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c3de103a2022048e6613a9056106801e5369a0a009a1f2153856266d999620799dd536c3de415841a020991e636804e0078e6613a926e67d840e880881249c870a1cb99b667786d21528562895999668094da0488a7287784b9415d8da39984ea356905666592726698d4e67f9a023b994da345926e67d80660488a728848e29399d27266983de1048d5a680a26a39953030f7930189cc23e87c505f4179221889d25643d440f0f599960f7840e4158d5a1538411103c3da66d83d666583de13aa22610350570098e664159a09880d27266983de88084ea104a26f3569a0289ac52a63662030f7a2023568412106856202099de647872e1be9a0a888e24666d620349b99f60f79a020099a0a5368e664159996888841a01398da0488a7288062230099a0a399905666594da6808d2a49b99f649c99a635399fe3b998da56cc12229ca1ce12f526f0f7808a8884f2b34a89460198a7225a8f6e38c4e670099a0a680927266983de105841210399f63398d4e005808267f98da2a6991e3b98a7256c8e661c2872249b8f2a66d99c61d5a14d536c0266829a0249c99a60f78de637a8dee6819996415841610399f600684de6368a9a1848a723995057680927266983de15299de63687161bf872e67199b6647808208f841a33b8d4e359a1261b799fe67d8a9a1d587521318a7265f94da67c4027680927266983de3588412106801e009804e022808263699f62a6991e29ca1be4158de637a8dee681999615299de1c486fa67199b63d3a1f21b68d1221384c61d58d8667c997e67f94db11b859253661bf89a9a01415da0234b8a722518d6238a921a487904e415918241e896a2e78156048999615299de1bea1be66d626b3ba99a5899c4320279901898ca52055625f41390fd875e1d6665625b37b84b5895d996669a196161877667c62530d98c89893d0f6495912149dd8da680894e67d8a9a29c9275892c03a13286dd889d8da006927266983de148852a6779a0220ea225891cf4e3df6243636812213d84b188fd25a443623b17584d91acc2321ac61d316a999615f85c6170a1d188dc12214288a612ca1ea456441f0f7841d88cc3de10461cb0f7a1c988bc94e0228d66264622b253808a3598995889ce0213850b341590b187dc3de353841187ad256442527349ca1e92a9c02a1374a9b2a98c662a652730f7855a155853e68099de636999687d927267da2233598419887ca3e2a7621b00b89b20a18c42289621785f8375884c156487a20f4769079882cc3a881ccae2f3620312fa1df877910987fd07687ed24e460527363680661569a0229c8d2e2518556677853e665a1f60488dee0f584ea0f7841a33b8d626828ff238c92164869046413910a46084be25a88122078ba266d927264761df411a1dd87dc12237b83d613a83de007804e022808267d991e2518d2e29c815641c9076411904e442918212f896a204881e2e899b6682a1f33d386dd87ac3de10599f68798412020991e636804e007801a25183de33a8cee3458d4e3568d6267f9a026828a722e8896a45e9182411904e43d91fa41da1ea665a1ef048851205561eb137857e17885de1759a06640997e37a8d7202783d2338843a3d0873a1b699b5879c3de10344170f7808a3598415878d24e43961db02d8449875c83a677527308f86dd49be1d665f8da618d846e5638d7e15f926e49c801e01398da399a1e2665861287661e3048a1de41190f6442842e12c873a1a888121b499b5877d07205561db6818ece3cc95b1875d97e49c863655fa196165859a874d902681812e38384dd873ce2a442925648561cb20b93031b486d60078cee1074e676368636640821a06f9301397ce5e33a8e65871c3d602785ae10c61c305b972506bd26a43141ab06a802a06b61bf3d38f8586ed962677872664747bb1f987ba1fa93a586dc7c21fb93c9683d9de24d99c54dec3ea0cc833a1b7531b4c6937a3db939567ed9fa6838a7263761b30268d7e10c61af0cda1ab04e8c89869cfc63ee99d1868c132322619f04b8e02139619b1a1821d865d97e66985826654de3061a191377cde23398ddd648c46e1159965642d90a648870265a590b1c2870664261930cb83a9863ca022798c11862cfe23f78d11861c3420124a2b35f8435287ca2a2fb8a1d860c94e2f08d5e2664e073828e06322617f0cc8336012617b310832185dd1e2370d26646d4dbf3708cc636f617326a8aed85bcfda403616b3f68f561b7616765b999e11d99a9858ce0e139615f32f8c360a387ea0e3a15b0b4a157431926a42d486713584de0ce8e120c9ce1632243130c98bf60c448632198c862184e2737b8e25854cd7237c8e750cfc2ae0cf83b9853c61e114614b3518dcd851c3460eb61431e888c284fc6a21d2613b1ff831958cc32e0eb47b74f487b65a487aa59253d34fb93d21e893c51edc7ce1ed963184dc29a0e161336819a023b099a584bc082107612b0f585ba20684b5849c23e1b661230f383fd) (ReplayFast.packedGroup 6 0x67f99c665f8d921d5844e1afc02e1b446b74378026658806267c83ce5fb911241391321af997e41284060fd8cce3458d323498d3e115845a68099fe67d99a66718f161578dde37499de2798a0233d8cfe362881a304907266d87461ad50731d682421b6504b444904e44c86be65f910e41290fa485917a4378026658806267c97ee41c9a0237b8d32848845a11899c667f97f268287061cc8f2a66d991e67da22335287fe203875a1d782fe852e18e3048d8e37657f365f802665890de0188d32848846267f845a6718d461ff880e0aa97f266d879a1c08fb23e9991e8528f862f099f55fccd46891507300999620f390726828d525fca122331842e1d1a2215fccd5200999625fb8456116846266999c667f8f1615799de86e8dd237786f633d8cfe3638d8a66da1263e1875a59fcc3a3045073009996234e872a84899de115855e66946bf43784a6009996201899f241c99fe36486be66d967e871a26a67da14a680a26e682871e5fc99c589bcd42891614b25180266588062485917a37b905629c8f2a3ac896268289c2852626b0f88026658a26a15b857689b9a0a5fc99c61c6991e08f88b687c626f3528d920f8802665897ee1c78732671991e1d58446113a12619f80be3d4a18e375626b3528d920f8802665897ee89a9a0a1c7872a1cc99c6677991e1d5855e111844e84980b602f8f5218ba18e3be8dd589acd4a89161c700999623458d3a8919a0959fcd920f8802665883ce1018d1634c8d3a34f9a0268299f63d3894e3448e3e37446bf41c99fe36483e2437802665880620f3882259f84063338d1634c8d3a34f86b61af9a0268299f61ce8232113991e005a1823928dd159fd07267f8d9245e802665887021c1991e6828d4637689c259f99f684bcbc23e3567f0099962018894634f89662e78f8d41cc3e248590de41c8122009996201883ce349a122101848612399a6671927a1579a0284b8eb63ac9a0636585ee1a5844606d875605399b62948a7259f99f584bcdee38a905629499f659f99b65fcc7561ff57eb030844d59fc02665887021c1991e68295c7021a18149ec3e20099962677a1ba1bd872a66d9a0a1d592733d3a125482d24e482434b0d3834a012524b3bc8db1490c3d643d910a10c91d700284b9456ced619a512f3fc95c5430da06188990142ad112897a1c5418cdf2681504341080113cfcfea22a4cd316886692a3d8da680894e67d8a9a29c927929bc57e296809e67c8a6e10c4a833568e5522bda023fc88ad29bcd821839a05296c57e0f4874210b842a360809e681861264049333848c89207d24e48648172518d362e88969104c3de84b422f2a38a8232240270f7802613a8412009927289b99a5009c81e67788166828932334801e01398da02299f6020991e3fa802508ad25644b40272e88d36671802649c99a60f797f25fa822a22c88ae247881267c822e3dd823266d87521b4422f0f78f3a3d099b61d486d908acba234d8946457904e42a9182490826609a896625a8f7208a822e30c8a6e2968f3e31791d60b49062430504731f8a9d3ddcf7209990b24924e670f78d5a1064d2b3dc8a5289a4cd349c83de1068d4e35699fe3cd8816682881e6779a023fc92726698ee6009967d24cc81e6778816682927266989326368d2a3dd8cca3348d3667d84161539996399812212e910a411915a6779a0a0098fea22c4f7720799de2059a0a3fa8f7589acb9e2e8899a67d61fb02e8c113ddcd2a35683de3dd841986fc94e2664f7749c99a620799de24c88166828026022808267d991e2e888b2457904e4908fbe3dd53130308c1134ad26e49c99a620799de24c88166829a024c498da00983de67d8d2a647808210654fb3618dd134aca7201989463fc8d2a2e888b225aa1fa4575313680802649c99a635399fe3b9849a3cd94f9207c816682802649c99a649b99f634d881e3538d5a67f9a023b998da2a68a72563854a6658e66415cdee0f5812229c9055207c816682926e67d8d3625183de104841a152856201380826658e666369a0264783d60488dee29c8ba212e896a442925645e48170f78d622078816677854a104481720794da153a1be205a26a13198da680802649b99f62a68a7258e481720794da636854e6808d62009927266983de204a27649b841a67d8a9a0078a7287c99b620599f2182990208681be4c4627786f881e536854e89ad8da680802649b99f62a68a7257062374969125884da06640a20304ba161877c442111802a33c84e586fc81e5368d6215383de86f8419873cd9267f61bf6369a020099272669808a67d8a9a29c94f2191963d536cd6288c481f35883de10499962079a0237b927286f8e660f5926e63699f60488a7234b905787384b9207d99635883de15899de415881220799b687c801e1064e676659272669a1961628e6602d9901415d8da15899de66583d6358802649c99a60f7841a0058e6624ea235399d99649c99a60f7857e865858e103c44a3659a05)) (q (ReplayFast.packedGroup 6 0x439907a0ff846267f8f1605186998a8c0468a7e1d663655973fc95958a6e1ea43762970fa8f561b662934769185875c026658850214ba1d58a3c11a048811e66599021518e028a2c5de13762873948d523fa9a09051c1b605162833508e51418c02665883ce15f85f641884b549ec0266588d260f3927989ec3ea33b86d949ec4060ff927a89dc46265f62033548f7d852c02665883ce10190de495910a89684b612c9a0237c81261579a0664085fa55d4f3f37b81221ada1ea12e404789d83ea00999620f3a27a1ce87521d599f265f8d2a01199fe3498d7e11883fe437925643d843610b809e15f85aa1719902665a202681404789e875e1d683ea5fb80466828f4e87c8d4608f82673e1880e32b8c3e8528bc9011c04600999621ca8732677991e0d6993d011e27a1d5997e1d499f21cea27618883ea00999620f380461b7a1f26828d3a0998a2b23a8405099cd0200999620f390de49590f609999fe35f846228a842e027857e16a9902665812e139426743792564898cf633b8dd2089ceb23c28f166819a023608dea1718e71011e27a1d5997e1d499f21d7875a1cea276188802665883ce0078046089823e1b2991e01aa2826828f3e3e28b9e09990ae48c90ea87184053cfc02665883ce33a8d16351840667f90de35f846249590f63cf6283009996201a83ce34e840643790e643a9256493923243d907642b82662e78ba267da27e33a8d4a67f8d7e1188f3f3cf842e16a999589fc02665883ce5fb899a2658a5286399fe1188a2a0028156636627b89d83ea00999620f386d61b48f4e089823e682991e34e806a1cc840643a923242b82620b187f989dc4ea89b88ba677626f009996214b98d989ac5de6819902360809e10e626716a881a12d84b2335800a10e612b3b78e25491cd8a3444f3f0fa802665883ce3cf84e600e812e1b899021ce809e10d4f3f00999620f3857e177a265208c9b2012480704881551afc9462e88965188d9a60099962188845665f87560fa848667f8d9211380be030802e5fb86da33b8f5230488063108dd9188d9a60fa86221d586be20488226658f3e11380266588cf63658d9268199fe349a2693cfc81202da12a6408f4e3cf9a09208d9a618886be491857e009996218185fe20e9a0667c99de1458ed620852471d583ea491a12a110626b0fa802665883ce13b858e37c84b6444924e43983fe01aa126647612b1d594eb0fa802e1b652471d583ea33d84453cfc0266588d3a0f3858a13b812612c911249390e63cf51330fa8cf2340845241cc02e1b846bf18887560fa91321af907144cc6221d583ea33d86d541cc6221d583ea113491f68199f237ca129208c822247904b438a23619a4cff0fa857e33f8f7300a803a1148cf61b84cff15f83ea3dc845200b80b61b89902340858a33f4f7315f8cf236584e6681858e665462366983ea65f862215f8596865859a164990268199f204b8e0e21384e5188d9a600999620f3862249590de333a1c63cf4f3b08f83ea00999620f3a1261b7873a204883a10a999643ea23e12c482300999620f3887a14588226828f3a6808d323cfc8ea0ff4f3b0fa8f4e41c802665883ce5fb8d5234a83f60ffa1ba34f8d2684999f667f875e25380862f0a18e2654d2b009996223ac06263648230f38d3a1ca83f9188d97e6698622458910a43d83ea00999620f3873a208875210a8cd636099f2002809e681990233384ba6658e0e184812e139881220e99de24788e9333c026658851a636462365f99a60fa802665886221b486da3d39a0a33380266588d3a20483ce2809996213883a67c99de247872a0fe90e6493915e3cf4a0344290f612d84b2335800a10c462344299a60fa802665883ce00e801e0118226091824208f991e01a862228086d633b8d023ce8f563d48f4e6828d3a1cc840243990ea493923248690ae491904a44c84e234a99de1549a0253a8fe63dc54eb009996234e97ee2e78ba267d8996266a18e29499fe3b98e2934ac026658873234e94ea6808ff234a8e3153ac026658873201a97ee0998b9e2e899f608b899944cc02665883ce442999612e904f04898d9412c02665884ea13b84e26654a0300999622808ccf14584ee8754a032048026658991e01a83ce12d9996213883a67c99de86e891e22983f5188c026658823e647806a44290f665f99a60f38cca335842e10c800a027990218888122809996213883a67c99de86e85162478402229d0e6493915e2294a030f384ee12c46233328de6009996208f991e01a803a66983ea0f386d633b8f4e682873210090e2439925a493912641d8a0268094d253a8cce6658df2681862267c88c253b4a033798dee2808cff1399995333c026658806a18284e267c84ea15498da677891e055866a2948eb23944a0337b8dea6658612681482300999620f3873a1d5997e115842d1adc122009996201899f20f390de1ad84ba12c8cca37b881220688228489a0267799b615783ea669848611f8456) (ReplayFast.packedGroup 6 0x13a83ea0f3885a12399fe3648f2a188990267c812616d86b5216c0466718026658870e20682c613a88b243790e2495925a44291462168e3217985ee2474e330fa802665883ce38c844600b80b633d8d961b8990268188120498df216f84c12a3da06640899b37c85be04984b9246c3ea1b4485b01199c600999621c3873a1dd87f224699f1206c4ea0899996216997e20680b617a8f3a2a38226665904e2664f3b6778e3338c80466718026658870e22c90de495910a0fa844a1108d961dd891d3cac5ea364a1d938cc04667183ea0099962123a1ce1124a8f0899996216997e20685ea0fa8a8e67c85ba6818d968764a8f216997e20685ea02d83ea1dd8441206c85a65f8226665990220685b616f8e3267c481b0899996049885a65f84ea01199c600999620f3899a677870e2a3881a22c90de495910a12e8df238cda06365862122cc02665883ce22c481b13a802665883ce2064a8f01199c6009996226699de216997e089999613a83ce12399fe3648622206d9f21adc81a12c910a49586b6636499b216997e089999613a8046671802665883ce15788ae68098da179877634c8dee01884ba444924e43984060ff87ca1e995cd216c22666584ea01199c6009996211688ea216990204985ae02783fa1c6871e1c3991e68299de3d38f390fec09e16b83ce26684323318cd60fea29a1b1499b0f390f643e925649690de44383fa33286c523ac026658845a13a83ce67c85aa1d088ae677870e38c925643788b334a83f522bc4ea00999620f3855e6808f3e636485b64f81f61d6c39e0f246c704985ae12e46c316c8d8249046230fa85e61dd8445089d8da15099de13a85466808fee08942670308449089c02665883ce34c806201199c6677870e10190e6493915e68388b1051c286024ccae0dc408f04ba289011c1461ff875665f875267c80461b086c61d7875a1ce86220fa82268a788ea665802686e99de20499620f3885a43790e6495924e43d915e0239a0a024a1d255d85e289a409315188ad023c02665883ce5fb826667f846235f842e10da1d202485461328a8e012808e3578f7d216c026658991e01aa1ba0f397ee21648eb0099962647806a86e99de0f397ee13f8e3249590de216c40649e8d3a67f8266682422705199de1ff875665f875267c873a188802665883ce089885a13a854666598da16a8e3249586b5216c22605199de011802665897ee23a99f6216999613f97ee011814608988ea67d885a66587fe1d5997e1d499f2677873a00999620f38e3249590de34a8999216cd56216885e380822e398499b05197ee49ea22267f48eb089814667787fe1d5997e1d499f201186c61ce862200999620f3895a34f807223a999613f899a437925638cd0f6442a265266d9de00999620f3840649e872a67f9a0a3c58d4244548eb0fa87fe1d5997e1d4814601186228a799f287499de134957655e889a56044d3178a16d089c14667787fe1d5997e1d499f201186c21d7875a1ce86220fa802665883ce6808d3214c88ea43790e6495924e43d910a486907689998da665822687484d267d8a9a29c957e566958e178889a6818dea38c44d3874802665898da01899de68085321ce894e021899a44b8286134812e0bb82161a2499b67780266589a0214c8bc2682872a565422700999620fa80461ff875a1d486c21d5997e0519a0223a90de49590f663680620f3873a677853244299f2899999643b91da4618d321d797ee132907a17099020898b9e3ca99f625380862eda1fa012422700999620f387fe1ce8146677853223a90de495910a1d5997e1d499f243da266665804613184ca0fa86221b098da439924e41d921a48982262948a7267d894e021899a263804a352a219089c02665880620f38156056800a06d922a10d84621a5822667f522b009996234c8cd638a92233ac869541ec02665883ce1ff873a05199de680853223a90de495910a1d5997e1d499f243da266665804613184ca0fa875a1b098da01890ee4769186439924e41d921a34c875e49d907a44b99f62a68a7257795c2055889a0028e32335843944bc02665883ce021804a024a27e10e8d4a35f99fd41ec02665880626808d326778b9e3ca99f62f09a0a1ca912d23ac02665888ea41e924e48b81466778026658853234c87fe1d5997e1d499f201186c618883ce5fb840649e872a67f9a0a351a22208991173e18dd23778bba3638a1941ec1466778026658853234c87fe01186c60f397ee46098da018840649e872a67f9a0a351a2223e199f62e78f2b2518a7225a41471ff875665f875267c80461d7875a20486220faa1c620e999616aa2a20519a023ca98d9099cd460994f2b00999620f399f265f85aa896911a459922244591da41e910e496922a444924e46090e6442925637b97ee01881221ada14a0ff97f21189a0a67f87323ca822664799f61a6894e021a18e35281b62648a52053414700999620f3855e63680628a384b2444911649391da))) (q (q (ReplayFast.packedGroup 6 0x65f804667182266698596636893e12d440f0fd862212c877e437925644283ea00999620f3840e67c8776199913222b84be1399902665899a6818d96111466710399f20fd862212c877e4379256442802665883ce17f861a1858a8e665440f0fd862212c877e438925a44990de495910a01199c6009996208999a611f83ea0f38926103873a33f866663681be64084be1878602681999637c812212e44bf02d844112cc22633399a5103c04667182266698926103857e12c9996180990263684b70fd862201199c6009996208999a611f84b512cc40e15f8046671822666989260fd8622009996211f84ee1df90e2496912619a866612c861e12f44b36698ed6681440f103822666984b2665858601199c6249802665884ee11f83f6188877e438925a4498666437925645888ee0df87f202d84bd1fcc1b608999a606884bf64081be636440f08999a612c9996161802665884ee0fd86221df90de495910a0fa83ce00a811a12e8df210344b301199c608999a624983f61888026658847e12c84be64098da12dc51a06f877e12d866512fc3f6188804667180266588226669847e0fa812e86784d685884ea84c904a1df44b788d90e112cc3f608999a60fa85a2167a2110fdc0466718026658822666988120fd99f224984b2665883a677870e14588a612f44b301199c608999a60fd99f22498812009996211f83ea0f384ee16184b61fc99de12f90de4389256496910a4588a0244984b265f8666046812636581b6640861e02da14e068873a0df88f11fcc3f667c82266698586009996213b88120f3884220f87f2206877d1fcc226669802665884ee01199c611f83ce1c6871e6479a0a34a87f20ff881b4379256442a2411fcc02665897ee28a44b70fd99f208999a6161802665884ee01199c6249881211f83ce6818df212d910e4969126456477f01199c6009996208999a611f88b112fc04667180266588226669847e1c388b10fdc81201199c6009996208999a611f83ce213882e66599de13b870e22c90de495910a0fd9a061638df212d43f701199c6009996208999a611f99de1c3999613b88b243792560f383f615f861a280997d0fdc046671802665899de1c38226669999613b847e22c90e24969206437925644284be3328cd637b9a021df85660fd477f01199c6009996208999a611f8eb23be99fe1a4cfc636c44bf08999a6009996266584ee0fa83ce12f84b6049a19689588190fdc04667180266588226669847e3798cca3358dee6808e563548d4268299fe3f09249089c0466718026658877e089870e188882e6774227009996263680621fc877e08980460f38aa6204884e20ba1d666583f604890de4399256493910a41d915e41884be3798dee37c9a026818f0222a8a5205381b61a448ab677a28668388a92a9caa6677a26e1fc804668382265314e3304d8c892a9c22622e491f1768e0213648af0fa8f711fcc77e01199c60099962116848e65f88ae67f477f1fca29e089877e01199c60fa8026658891e56295861ec94c11dfd9f20898046671877e24a95891dfc7f267c822601199c600999621c399de210892a531845a65f877e4024a2b34f8d3267d9a02021822e860491f1c6871e6479272682485b3658e0e2a984511fdce0288e47f367c87f601199c6009996212399fe08997ee1fc9a023c58d4221648eb0fa8f521df9072113485b3958e5e3408dfe37e8cb24de8c891fdc7f667c481b365990202d84511fdc046671892a18894ed1fcc0266588d32188822601199c60fa83ce116997e3648f2a64087f21fd999637b812616d84ba444924e4398a291fdc5d6135802a11247f3009996214d98d9188c04667180262169961089c046671802665883ce13a881a0b18226150855e6659a026368d3237b8062048862267f848e0ff90de4389256496910a45184ba12f88121fd99f223688c61fc885b1c6871e64786c268247f7089854266598da04884ea00999620f3855e6808dee0188d3201199c618899fe12383fe437925644284be20484ba15f90e6493921a20687f667da12a21680463f99a0a3d38d5e1b08f8a2ec831d1fdc026658806234c83ce01199c612383fe439924e41d88e9188c91e089854266598da048802665880621579a0237b8d3220684ea01199c60f397ee188882e22b997e11683fe43790e6495924e442907612e857e21687f667d88eb29c81551fde2621fd48af0fa877636485e611146230898542665804667183ea67c88ea22b997e16d8621247c2261509996206804667183ea2fc8c0e3d4831e08f86de849882e1df88ea65f485b0a8877a24547f7352894e863898a2648c3e021831d1b0c3ea89c46233ca9901089c62208999951adcdf21b0462313a99de01199c600999621c3862265f845a22c90e2496914620682c61ad85b26818026658870e24d87f63ef8fc668299fe3518d863c28dd11adc02665899c611684ea677870e23a83fa64085f268394d5188c046671802665899de) (ReplayFast.packedGroup 6 0x2a9440f35c840d415c51241551831cb9181445cb525304cb732d91150ffcd3e0ff47f70f887f547cc3e6877491f0f9891d1b1c3d21b1485b0f98859476c7e686d51d311a99211acc03e89243db0f686b1473c47a86c438b32f838945dc3e285346bb0f686b910cc3d210c443b0f4843910bc3d210b44bb0f584b9130c3d613049632518961259c946259496b2518969101c3ce1014abf32e8abd2ebcb822eb4ba72e08ba50e4ccbe0e4438332f83810e3ccbe0e34acb32e8ac92b1ccba2b14abb32e8ab92b0ccba2b044030f38401455d176455513745d9135317d1f2317509b47c909945fd25a45f50e349690e1425d23e425505b4949059428d266428518f49a918d08dd26a08d514b49a9149459d16648e51cb4599211462d16646249a747689a546bd1da46b5087476908541ad1da41a50af48c90ad338d25633850434959041471d2564894ce347e8ce1470d1fe3384c5f4748c5d463d1ca31750a34738c5d2f9d1c62f9505b4708be5269d18e26942374288235004d05a00459f335f84370f48435671c29a0e1ccbe0e159b730b8cc332d8cc1669c03a1b74bc730e8caa2f159970cb83be0a883ad1b4c3ea1b4481b2e3881923acd9a23a481701b8815266c3d6266408f0f9808d65fc3e287659630f9a19d64fc3ea87c59030faa169636c3e6858441b0f78419262c94e262499725389953d6cb963d6424b2e68249113c3e211344530f88451135c3e6135444b0f88449111c3e211144430f884412f4cb8e2f44bcb2e38bc9293c956293498f253898d264c94e26449bf25489bd139c3e613944db0f984d9138c3e613844df0f984dd5fcc026658404701199b51b7c3ea1b746e30fa86e11b6c3ea1b646d70fa86d5492c3ea84948f723d9249430cfa24304f2b0f88f295fbc04a296829e0c557eb01f8101577c24e0db55c332c836d569c3823168abd43fc29620fcc2e32d82d243f883d412c28e4124f3f2438f3d568c206044559f0a5874d22ccfaa22c55770979575562d58a568559b32b82820db55973628dd9460c7221cc9e41207ce2a2079181061c17e0618049563c2a244f558b569901e567519732f828e0e150d74949195333d0d6333894149dc91249d55873a590064038c063eb8916066912d560c90e199557f3a58196401957b301912d2eacb822ea55773da88ed534d19e42354cf433910a1d3505300491da41454cb0a382cd531ccbe239a135530c9aa43d509f45d909d49ed0be424519f49a919d2a3c3e62a34bc72e38bc51fccb8e1fc52773a6900d49cdec6128a165498c4261d3524f2d4a171447d23e447524b0ae878b0d183b91e1c7863038789490c28e23b522b31a8c6e21a51ef2b581a9479c0fe85e40ef03e80ee01251d72e3a209453d26645351bf2e0895e2e9513b49a91393a8cea246951b749a91be2f951a73e88faa34451932e3a205461c6f673b516348f91a5457c0ce0b4515b28d8ae1451cf9a1eba13d44fc90285151332e58c8944bcb5a2bb51173098b3633051130288109436d176436510f7629dba1c79cf1442d25244f50ff47990bf49490bd43dce962b850c70a588de4124d2b32d832a33091de49a828e2388d29378cde2431504b30b8cb60ca904a0e150e73f58fd234450c32e58fd23d650bb16fa0092f3cb8e2f34bc725b8bc541eccb22d38a362a550730a68a01419cd423954f3f0ae8f3d418cb8e2f1504f47c91ed1b4c23e1b4504b85582cd3dcc28e2804f3f0f096313cec9123a9ce9a404411726c8c11044c1120058115397cea23a98d11379ce863a38d11378d26a4774d2b4318385342c2b637843430d0817e0ea4aa71f38aa523bcc222e088ed33fd1ee333d1f245c4aa72e08c220a3825e0b390b642e926a49990c646d83863138bad2a3ce02137466b23e866929bc32a3f38cbe0a686a2237882645392664328385296c27609b804928ad26649848af22b94c9280ccbe232832a0e1492727788f346d926646448ef2eb82ce46d926642e431b0a8831922ccd8640148af531902e53348ab47c90d5229d0c649a916920fcc2e33043ff01c83fd206cc3a32b8bc91fcccaa25b8bc91dfc0de43d925641946b73678d9a304466b3f686673eb9009188cd1e3ee8db112fc3e236797e9099c3e21ff87723048d9e09942473408d0a09186dd12dcd0a33c80aa11244b3357a12d10acd42374440f3b18e710fed0fe493922e39c43f73408f7d089c4ea22e404700999620f380466718226669847e0fd862212c877e437925643d840e65f84b610a99f20fe99961828a6e64043fb10a99f212d840e65f83f618884b21df90de495804667180266588226669847e1ad83fa430442b12d857e103997e0fd862212c877e437925644290f601199c6009996208999a611f83ce1d08a5a10b842a6658cd647544b701199c6009996208999a611f840e12da1960fd862253444b712d9902103997e0fd862212c877e4379256489822666983ea04ba19e139a16284c8de6681859a3608e7112dc40e)) (q (ReplayFast.packedGroup 6 0x79d63df796a0be1219ff58f6c82e1dd86d58f5c486124999d8f4c12e18084dd052c066258a1fe05263cf03080b62b9408f3808546023631735ca3158f0c1228f06317349a3168f2620b37d8d963bf8ad688263cb018a1218f1c9fe88b63c337c858e19ba23e12e624f027a24d8efc612137624f35f859619ba24e10c4cc73318cd638a63bb462906d8edc12216084b9725e3b6725872678a63b71be86f671563b32688b0a2af63af1c686ee783477b090877a1b64e933a489b62b863ab32a8a362d28e4225f8a91282ca0a352a3a701f89958e8ccb20dd40fb30f80fa09f83158e7c27a8e6ccae0db63976c19e1614da0058dfc57a1365e0301f8d4a282899165bc27a2f2596765b9e4e77a8472659596f65b845a122998165bd9ca1179eed654d952121846e1279949654d952124846265b59538df995166ece962db8f35650d942749845e740597366e8492118997166ededa11799b96a9c07604344ff13f9e661409b5513fc50a13f9aa56bbdf8a6bb852e7805f9f8e59f9e6b885066a75f9f1449f9d8e5db5e79b85027e463938e4850a14b9e058e4daf613f9aad8e3c46211b9e150e5c39604a81a18e2c2ea040638700c8036469614b356841d691c06a01c80626914eef3bb8db547dcc16852509f42791f5378cc163785f9f14d9dfd44dc52a7e7473746e91361cd638338384d98dfc47a776637b76386ea73d637759d96e61a896b98dce3728dd9e3e1c89c518ddc71e1c69ca98dce052725873278a5a978dc9a9613b9afd8dcc50213d9e0d8dbdada7cf851a77d636b356a23145dcd9645d636740794398d8cac28d7cc4a330635b09383798d5d00e4048faa43963534838db58d3c0822f4634b020808a2f2634732b90618d0ce962d68f318cfc8be39aa16d8ceceaa85b63370ce83718cccf4e88061871b58f563d4900937fcf7e3578bc91fccaee2ba8c0a32083b90decc3a1fc42b737f8a4d0abccae0a08379061c2ae061409385f8091061c1860ab83b60ec82b6861632f46990118cac18206280498c9ccae8c8c32e0db436b0da8c6e0de631f4398ea34028ea2403483f2cd883d8c6cb523a58f318c5cdb647290f18c4cbf63028a218bde3128bd87021be9cf18c4dc3675d872673a4a6f2238a6d87ee1fa25856332da82210abc2ae58c630f36d80de41a920d8c2ca322b05147451914285162f3097a2f18c1cc7e40352670ad92658c0c57a65885658bfce9a3c951470a691458bec3322938c89450c8aa45059f705d99f60e462f770f86f670a514723791458bccca223b62ef6c685027d6507787890758bacf663d896698b7e2de8bba2ea7d1852e6b562ef13b851a1459ae18bac4fe1409b058b7e2de7859a921429df18b7e2de6a3852277f62e713b851e1459f918b8c4fe141a0058b7c4f613c9a9d8b6c4ee1469af98b5cd6210762d3006803a0a152433249241501cc2a50162cf021a1bd20fc0ce20f54073078c3650162bf3278bad362cd8e3628c11502d40a30b97c18aecd623e162b78afa2b61bfa2b98afddba8af9d854c7cf6a4c762cb3d492498b1cf4e49262c300684dd8afc6f674362bb1ca9ce98addd761c19cf18acc4c621b62af1338d1188fe23e44962ab68598ea0749b918a9c33a884497b25e828220662a33eb8ea5378cde2895629f2bf8a3205d9a018a3cb660864a2b28a90c9041c01a041628b04b80498a1cad62dd627f38386061374a833808a8167dd9f62b162733578f8589bce9e89acb4a2ba62672558c89898ce9a85b625b03481e5895cc92330624b06b91de32d6243239816a0e3623b439900588dc32a888c8e20e2621b37d8d11470d1c28a48961884cfda21a620b1878ead881e1fe2584c5b05b8c5a2b047bf03287bd87ed18a43c61f33558991876d0064028e6a22fa1da2b161df26f8c11463cfce46361db46a90da0e261d706b8389874ccf63df61cf3d28f7d871cfda40561bb26a8ae186dc2a60c561b32d98a9d867cbf23038315865cc822a7618f35789952aec9a22ae61832658d562a7517702d917585acde233061670a883423428a59858cd6686f615739a9011853cc0e0c851eb45891e9852e14a2eb4bab2eaa14b37091e23306147237832a67157ef0a997ed316cc5a0e0613f3018af10ebc90e0eb49272578c9e2498ba984dcc0e0eb6133328825e3db8bad84bc2ba3eb890e1e3612b31f8aa1849cfae2439015683c0a20415a0b2409a073f69009680d00a40188be39a838e2b099f745890d1045c0b2045592301f8a9956cca3a34455a73448a423a28ae1277c07604148f327788f22e94e0746990052b7ce062b78a4d561ca3e2a5557f2688abd530c07e263526b06b838d499c2ae012525b04f80493e3cd5e2644f833e38cee3e0525728c8abd494cc5a2af523f365845148ed0524704abb28c8ab948cc08626450ff3528989285c9aa28547bf1ef90fd489c07601f8bc90afc2be484c0ae3044cbb32e95a547fcd2e56c51fb55f9585219c3e62194d2b30b8d292a9ccbe) (ReplayFast.packedGroup 6 0x1d890093a7c19a3a7912d97ace4a1a18579979c8fe85b65e302d844d498c29a2399261533cd563549061531c29a23994c610994cd977d00a4018e9a24565db0fc9e59975cc820dc65d349b8aa1973ce1e927851214a9f41972cb6608861830a3829a4f544c71318565130c5be13056078608a954c2d60605b9309971c64e07965c33eb890a40255cb23595c986dcb660874abb02d81a1260cafa2ae433325b996d03be39e30f827a65b83360cc898201280ee86d48232fe8c8903cc96e30e882203c8a1996fca0a2a655d323588d257465bb22ea5b73928a9d961ce9a96161d7875916996ccb6a3cd52572bf92558acc6968ac8699307c95e3078c9e2e949b30a989b196bccae09e837596ae59e8ba9679968c8b60dd498b3558989253cc420f1827a25ea4b665b894e96865a71099615968e17e8e7659f8ba8f6a5f1659b3858a4d965e18a32265938378a726d5658f2ff9005898cf82768495323fa261208c952208658b1f787c658965873eb890a4054ea73eb890a3a961ab3eb9005219e1aa2194dcf3508dcd1dfd1ce026877d960d06a037657331aa57195fcc820dd657b1a1857185cd12e0dd818e9354b572d5a17195dd8da9508336322650f3a5a50d95ccc860dd656f23895e595ace46358856d874cce6874656782487267965c977259e42810870272b65631ad844d255c9562918a59957c2aa1e5563302881a14ebc0fe58c52bf4eb80d24af6163022a161956cefe401655749e81e5954c08210659631829961953c082852654b08f86dd951c66a5ba40bf110844602f86b5197ce2219781426c5654304e84e526cc9b259f653f38084e194ec3de0f9856594dcd662f46533020828594bcbf22fd878d0fdccea0fd652b0288101949e0b6794849267365233eb9011947cfd6138651b3d3a4ed945ccee3408e51463ccbe463418302881829356513066a17149acd6210650b749a90b5943cb5a2ba64eb32b91d693a650b06b8b898c6ce968c6650732b8c89940ce9e0668ae98d4c9aa59f519332b8dff37f9191252c94a8d4631b445a31a31f8a42381cdca38164ff238a4554c3cb1e2ca930d58acf623d9962993ece3e34459bb66e8f2593dcafe5c864f302a810993bcd623df64eb88b8bd1910cc3e91044ab12a8829939c27a8afa4e34898315937c33a22d8371045ca4604581a1936c01600681a155dcc9e55d64d709c828201264d3788a1b27d562b323f8fda8ac56439348f663d89641934d64e3da97358acc33a22da2b1933c3360dc62fb00e8b9a8be64cb17b85e640562bf65b8c3e3e3a4415fbcbf65fb613b2fc8c0e3eba1391cdc7368af5f4b7d2852a13d9fa57d2e01e1449f49931ccea33c8dd9092c29e09264c331a8c860db64bf0fa83e21e464bb2ff8b9644dc6de1e44b2f13d91352c0ca262868d4a86f40eb2cb8b262c09369039c0e600080e9463c32a46340fb65ba44203e8f8d92dc2a603d8315910c27a46463e33eb8fa21b6639f0f1a39d893c46e89362f33dba2f1859c3c28594adf3198add249cc1a24963d7082a4418edc4f68ed638b01da3898b8c48e8f551f732491f5890c7228f861b313ba2e1502d4065024b8b0a6a241269ccb286c42372e28235252c94a2696483357a48184cc07a879558732c95850ebc2ba0eb5197308a1310ffc3ce0ff47f715187f5247c546247485b18188592ebc25e30b8c922eb91b206b91952eacc163248ba9342c3c234264b33ea8fa24398de6403567f2e3967d4adcb8e32b8c8a2b7c1322b7431b0ef83194a7c0ae27a89bd4a5d29e40b901e4a5529f4a7903a4ad64af8229b3229ca07d92accb20dc6497253895632c8b662a5596f32b996d8c4c94e2558aa1654e37273086ea71a51d3654a4964749dea12099816bbe31285e44ff13f9aed929c3ee7e785328e448532148c898dfe37e15a64a30979cc1378cfae378596f30f996d927db026d084fa6b7649b2da8101925d95266a9e1e1179ec5924ccae2f24de30aa8c110e1cde20e1648f0ae8795922dc361c19c29921c82e1b74a172d48a15920cbc2265647f23f9a058efc12e383a3bd91ecb225be41b3005801a06c55ff05b95fd527c17252764770fa83e621c64733d68d1191bce1a34451cf0f491cd91ac0aa040646733c84dd085c0aa085646307d85f206a645f1d8a45b3648445915c32a4656453353a44f01e841d912d0ee41a80d9911c0de41a90ed396cdd633c8e598f0c4f68f064433c7869956aca7256a505734b905590fcf4208c86b990ecd9290dc0aa113643337b84b990bcd96111642b02d84414c1d5e205b9305909cdea38a61532ada151908c0aa112623f02a844119ce23e19c641f3648449906c1ba02580d954dc09a54d64173658449904c09a10d640f02881b1902cdf212e64072ca8b062c89765900cece35c8db58ffc0b618581b18b3cbc28b363fb02785ca54dcd8210c553354f95362bf95318fdc12e6366257305a2558fcca6254c63ef36da3eb47291058f9cd9665f63e31c4871a)))) (q (q (q (ReplayFast.packedGroup 6 0x25fcf6e5b8437b05b816a58043335cc83325c0428319a969503cc2d203c837a40b974503cc0f20f182d20a08cb20ce8fda2ac97be4e5974e05b8b162ab8822477a2565f2866a2e3a44265b897e5b08c8a3df829a28b8fa26804aaf23488d65b0a586588428332c833a3f68ab285c80f20f182d2326902e19a89524ce97265a495ee2c5829a23992520a091de89597310a0c33a32c8b9e0cc8aae0a0970132ed7ca0cc977530bc9a231248232c5925112ace4a2d78a9d09cc33a22da3a103cc2d209c941603c82720b4837b5d1903e5f640f319a827220882d20df89520f280f242d8c2e0a3974e4ac97ca58895d212a825e32e97bd03cc82209c866a42d837e0f2895230b828e32c833a3f682d22e380f232295d228b8a3630b828e58897be05d838e43390d242f91620b3a3b2093837912ae4962d9833a32c84a942dc7ce1ea969532ec17642d82cd0dec37a5dd427309c902e32e42730a3866a09c902e20882d25cc87b68bc427340b827232ec2d24fb42832c5816e3098cb626891de312919e32e427340b82d20a38c2e8a7974603cccb20ce8b8e3f68c8a28fa17219a8b9e0b489522d9a35e0d6828209ca47601280f28d6635f3f6a1722e7837a8d6caae5a495ee5c088e605d8b0a2688c4a0e361c723fa1c58cfc57239985656f8c52a6a752f74bd80ce54e5a2b35384112abd2925cc8aae5c951eb68a81d26f8507b2e68b961b6482347a82d240b968112ad07a28d882212a8d5626957475d390265d151eb0b496492afd1ea2af629f0df83c989bd38e40993952ebcbae895626b2d38219208cfe23a28821494d19e06b816e0e3838a2f89251456c28e0e3482328d8b4a20891594efe58a4ef87ae4f26223372a2215a1c8e25a162673d7a44259062233718d11860cb6696e61732e4a26566dd3222c596f558acaa22a68a362dd55772cd8b0a4ca488b22296d5066c19a2d38a362ba53d74ee889a4f554cb0cea5a1531d62a5ad8f6a58d4fb73eda3a14dcca362d28a9d44cc0c60c750f728da2692abcb8e28d8b4a3a48aad435ca3689b50a305d93713edccb23208aa1393ccb2393857a3a7cd662a8474f0ca874d2d1ca362d1a1b9316c0ce0794c4b43481ae45891de8d78abd12ace9212a4baf94291dd0b4d03a40c901e0b497492abe3aa96544ab344a18a44c43873138cc10b4c38619a82d240e901e30a837e4cf83ca4a596960a684aa5c68c962ca8cc247781ae2ab8b8a5ca95f23a5a5e512acfda0ce8cb212a972a2acca3620889c512accb219a96960a6929a3f6833a2c5816e2ab91de12a8cc25cd8c4a2e3996e6808c8a25f8bad2abc16e06b919e0e3a33e31649db43481ae45891de8d849c728d8b4a43d43870b4903a4078c2a0df933e0f296d60ca83865c68b2a3258cc247781ae85196963a995f21d3c16a88843870ca901e40e8c2a0e196960aa8ea63eb95f205a88e20e290ce06b90d647784aa5cd8b8e30f996e09e837a304895a5c1899e2cd89da36a952d12acc928958cb62c597065ca8a364454387407903a451964d0b4d03a40c901e0f184aa4a593f24a6974a5a5a1821f18fb65c68cb22d982d20ce8fda0e18b8e3228a2e28d8a3a5ca874e4698e4225f8a991d3d01e40e8fda30a9a0691f88be57c81760e39a024338b0a42f97068d694c90e1d01e40e973659396423a742d340e901e5a593f21f1a18230a96d685190c6433824e42f82d20e197360de9706035952d0e1cc2a407903a4fc96961f1a1825b5a14643390be0b480c63e688de442874e432832a40c974a2d9929a4a58cbe0df8b8232483864168aae271899e47e97065ca8ab29778bf23e88a1a54b880a25c94c611a8de657c86827fc4fb712a901e0f1a18240e969640c974a4a693f24a58a5242895763ed8bf23e891920d68fa23018b8e3f68cae0ce8c8a0dd924a21c886a385813a400a172293557732596d685181ae477a61a66d50a312a903a40796960f193f21f1a1825cd95765934fb73f6900691f8e9657ca29e5ca4baf28e91a512ac3c640e90324078c2a9878fae19a93f25d296d65c68ea657c88e291590ca43390d206b914e42f91624778bae12a824e53287de59344ab5b588e232c832a0de97063ed8fca31f8c862698376392887a12a95893edd00647e8e6a5ca81762c2a3612ebd01e19a903a5b590325d28ea657c88e20ca973659396422eb4aaf2e08dc22d98cb24a68fca31f8fd63f490a22698a96390895a3448ba63a48fb65ca8aae416524395f8a953a7c25e49049ab26a8e9d987cc960f1903a40c901e19a93f25d296d63a995f234aa61b2c78afe5c1972a47e8c7e44559ff67f9e7e1179f25985c90a9328795984c9b6304660f19e958993dcb2693d660b4308de5853cbf285364b392c9009981cd5686f66030cea47597fe5fe4ea87da4ef65ff1f787ee53b6483021a4812a9cf6a2a955cb23495c997ed1664414f8f2f28f8e2f347eb020a1e51f9c7d21f987ea4e865f70a688d20e344c719e84c597cc46a54d65ef) (ReplayFast.packedGroup 6 0x6979a7e13e9a5985ae2be2634abb17a8ab9277c9de0db6127022a34d0ebc3ae321a1255a0c8b2376567b0cb95c1593d64e591d67659e9022591564f962901e593903a5a04c2f8c18c2d44cc79e44c61671d38b2a85a57ef14a99e53dcc9422298f71293ce0a293509b42691710c8d7ee0c8494f32c832e859836d03bc0ee253a2bd99eccb293765d732ca5d62a86677358a55184fcd2284f400f0d18fda240886d002c00e002873e1ae8cda10d663f3608df216ca63d27ccbee3028bfa36289f2375667399c9de611e99fd99cc3ee12499fd99bc3be86463eb10ca3ea36c666b2c7a255174c64a174574b8b7856656257475d1901e40c974925fc97e5bb666700c803e069543b5089439998cb961b7592f0cb83ad590c2a20ea5437508943550ed64250e55cb3e09d6d50fc132069542350894be3db94a5508cf663da94a9507da5e06e992d230d5ca230943e231941d230c8c22339421997e1fe055665b2748149590cf6250c42a70a99211572c8ca572531f4c79ce5575c51277c531f74b8502697531b4c6931e43655cf590974e5cc8f6e59249bf27b80ae26f48df575942623795cd995c2aa0a889154c7cf624c748670ce8856219645719a8e128e09005769c92e76961b3915a2e686c9f45915de1679b84fa77f615b856a455959c48a11c9de1580df021169e65460d602460a56578ac72a78a64631bfa051810e0421bc871e78b6043790870681048f32c8895e23c4e8b3a2a1b967dc39e91842e30c282e2304532f0bd932d4dfc33a21288654ddc55684c532f01d81ee94a426702f876e09951ab26899f5436d32e4dd902e4df439332f91a246a905a4368391994c0c2112617b2338942229a63503dc2a603da1790b3c2961f182cd671c7a233399c5470c946470646f3f688b94fdcede18850ab42a86c54d2cb922e58c7231da46d4bdd2f670f9dba1c89d894bdd2f670e871671152f71c4872e76852bf4af92f603580ca4d252bf4af93f5993cd4a265664b29889ce258647b3f486d5816c7021c29d0d4abcc7640252a7155a2314a5ce4a2a6528f4a5928e4ab90224a955f357ca05a5849022579605b40b901e57b55f3588961640e95f179de47a4cc5e3f00a801a042476b1da87fd72ade3e816a64a1ca86f672a5e3f9939e3e79d870a78b5e3f1be872e78f664f7149c5a1bf9c69992e05a7268706732605b1cc87261c0a0598e4c02a00681017e7df9e8e4853a1439a8d798dffa79884567bf4ebf3afa425991c30e2848111100cd261006643116840198fc43200284b998ecc860ee47f32448eaa06787f198dc17688ec29a0e3515f3a591a688e4c3330c915d2c0cc422c0663370e86d275c662f0cb83b903ecc3e25383c603b80f998acf1637766271d48919098c23209866233518f7d987c02e00e81a555ad56a548956240d955d55ad56a40c901e55b556b55a902655c661b09e831196dd26e1068d4e288647f04b84e5427d09e0785d67759a47d8efc9020d19a0685b8c0e8ef83b98eecd2227480e68ee8961968ce6615ca1e5938c12e135427f30f827e93865973d386d5962d68240b9649961ccb228d8b4a96d40ef0f180ed3b8cd1a35f89d63b88db595fcd22473896245f90f98e5c3020406093824857a6588565824c082399841a15c8cea04b860a1395be38e59be1814e09278fa05a1c3a051824e57e79d86ea824657f1b986f679665431e984261a89ed189fcd96181a54289f45d310985d126ecae22ba89ba068654300a8449942c07a92dcd4e1065c63121a3c96a8c11e0535a47027859610c405f691805e68c806e6a8405f017806671864977849e4e11b9ddd91fdce673b849a7405c57715870a79643b30cb83b18e5e47e8e585161469b5d8e5e47e6c5852e8e5647f14c85361479b056f8e47e6f89a9214ea3956f8c5266f8647f7889aae1489e6d759dd66121847e7665d67759848e75561df1ada1dd1eec7ba1ed4e1338484d93e2cb8e2e58f89316cb3631663b32caa16a2e263ab3e687c249863633eb90158d7c66a3eb84e638490058d6cc0a0ea62f33508dd90e4cc560e443832c588220e091de0e1629f3f69005896cd468748dd9870c01e006883a15284e234086dd85cc33a05161570148d1a29ca13f2748961730c84e6365caf153a1495b8c91a1b5802e33d8451580dcae730872a7154e1738584dd57acf0a40152530ca88ca0e24cbb57c902657a4bdf3eb8eaa24290112acc7a225043870e3838a2f783852abc66289649db00a84e50e0d0d227691622f58ac50ccc2d20cc8b160e043330b483320e0d72640b97bd0ccd6020ca8aae0b4816e0e092520e291de2aca2560cc902e32e43835808aae0b488ca5d38c9a0e0a25632d83310e0c8ca23796923eb88be05b91de06b919e0e08be28558ac5580c0f20b496d2574d02e5bb43830ca8382280a1c12b7cc822b751ff310a4b50abce1695040930ab809123ccc1a23c50b70f591fd30be13e4044ab33098b3605b8c2d2abc1b68a74a2f28e8e19)) (q (ReplayFast.packedGroup 6 0x30fa4e579fcc0292e50b737b90b51f9c7e697f5e1b0f083696f8e50a088457b6f8857977adc7a1409a3915ec57a2b04cd324b8cd1779ccb232ba1bd776cd3e87e83fd1abc0aa1ab461f187a3e56bbc58a049a431667de4e11e9ddd660d9826679e1a11b9e7d667c462115a025660df267b0848677952736679aee49c849a12599816bbd99e65d9eb61279eed667daee667846a11b99c9667daee667847a7fa5aef119847611c99a9539d4e66bba496119847678754e777694e611f848e7b15ddb7779dda1269de96bbc4561189aed773cafe4db5dc388ca1e633a801a1385d4b7738a727705a3f6909a4e1bc9a3d2e9c7022e95d2b184a3f5744dd4a74a858e7445d4b166858275261df1ba9ce5528d4a252d8f6252c419f2448eaa0678c2d0e2c17623583897e7cc0e68251b73e6829646d498330989824679f9d875cc860dc61bb30ea34584fcc4237852972d99295715c90e56082ba98e4c4b2688b0a3125953654a3721bc87067155f9f4778a5578acac29299f9d466e0524669e2a810519b8148716810518f0d5a2512e9c71a75c4a772be8ca62e0895e306918e46691b229d8fe62e961271938941295cafe2954bcb30f8bc9654e37265486ee1c09e597f9cc76304509f380a3d139fda9a6b785066d04e7b4278cc1335ce7a3358e7d7e6e34a92d5eeb7fa8fbe80d4fc76d28fc66dd5ed33f19ff575ace4693e5d4317a997d749d1664464d1f34789d21af5cdf0e7860a58c5c2f37c8e81630c1be6305c1f6c09a9a13b9add700ce4a3cb5bd3657846a7785ba70af92260405aef1169fe96a0c3c292a5a7b3eba6169085a738de9d790a8c2a299b5a6f243a521696cfc66e95a57695858a1679f99695dc1e1619bd168bdf767fa85821629eee45d9c01685e34a8b5592b1e8a1794c4c39e06a48774c4a1dd0c9c32621d56577bd9dde1c19ed156fddde1c09ed156edd261239cdd56dd5b67f99eea1159e4956dd5b6786846677955b7116847e7b0483f0a3883d461dd724619d89562e24a1d354f3325a3b1534c05a84f4ac73a18e19079c0ce26881722c381e65348ac5539deee1219eb5537e56665e53c3239a635470cb622a751ab7ae9bde16b9f45450c32a314509b1d8a42d424c0760a1508f426894141bc3be8c8504349891422e24f9f111a42e36690113e5c2fe0b68c1136ecb5286e4cff33d8dd9338c0d223c47bf2ca87bd23ccc9e23c4c5387589412b0cac25624be7033a55630c4b870ca828e46a4ac32e18ac12f1c94233fa2552e1d02e40895b52b0d5ba40e95bd295cc96330496720b86d50e8c9fa375412b0e8812a26e81a9252d4e6535902e53746af17ba415078c1e22f185129a984ea694841669c440f05e916642241e32f185129a99a520788bc6144825669e43d7853a55d095c4ea87d423730f9061078e6a62f181e21449a51078c1e227493c22f1851213e9a5e4dd98c1078cbc614484fa6978bc64f08256078857e34b851237b84ea9a0a1e64dd9a8602098c268b86be45ea22647191ce69585ee1039a81078c51213a81e2879937688c80166308ce61129a56085c47a53c41e32568e1e13a81e22a6868a2d9868d078c4ae1448dee13e83d613a86ae1a2868e0859a5635f85ae16c9a1607b98c2016847a07842171ab9a6e08d9a1616f9a823658f0e085844908dcda6256a42a07b81fe1d898c22879a7608d9a651abc5aa16e85b66959a828f99a15095cbc6144a6a66944237128a3f1078cd2e251809a36e9202481920e8898ce2410917e41aa4122e1a64a84f896603880de0a586ae3e78e222958c2209581e2423909646782362b08c522528be536ec09a34b894636e8db63b88e2284f91c245e918a3e5a226410906e90480e203782961ab87c6078874a442909153ccd7e274805a34ba57e4738e228fb53c33879d692f1daee74da12674f93c29a99ce213aa6827538d2e270a1e688c8016007808201e9a5a3398cee3539c2e64a8a727508ba21af917a889822a5959d4e2f1847a744844e1ce875690f9d312f1d4f22f194f56bbe1264f0a6a673884ea1e7a682753a1e688c808201e8d4e70b992a6bb9d421c884a20b293a11afc06e1af61279a99ce2594c4ea10553c39a99ce213a93c287d9d414f0e6a673884ea1faa6ae64aa6a673884ea1059d3e2749c2e6968a72855917a889a1e600794da88c9d4e33b8ba24f09652595c70a74c86da1ce875674484370268d7e11e8435594d6565948caa84953c370b992a74d83120b287224f066af9a99ce29aac4ea84c66a7141853669666a302982e60405d6b75a9a6a696850e69f63eb35fa3e99a7c2f6203669b3ac86214dee54a4de836d9a5d7165e8902e5e5669329981d64d0668f35692a59a2c4ea8da668735892a59a0cd6299fc4ea88c658b020a34f13aa1e575add6a751850a76c5d6b14e851274e5d2f74b9a5a13b9a5174bc51a13d9ce1210c8423d586dd3dddd2e8d34f432e8806e08c8f421c28f7574bdd6a14a851274b5d6b75184f675a634f) (ReplayFast.packedGroup 6 0x23ce5ce92784f67de474f9739fed0e5c396146852a13d9e050e5c3966ab84ee6bd439713e851e6a3435f3548f89017c7e253f403f0e781f617ca3e667d803e47b8ace1d389163f6a29e2ff8fa201783960688c8a04b83622c0405f0e785f21d381f600f91ee245a29e2ff8fda0d799f62b3805e93680b6028833a2158c8a32c96722d48f1a2a188f23ee8e6e30799fa8ba95664e280d25dc48f357c8e6e30788f240896be5599772423842636a9f1d23ccf625cb933254880d236a88f1215cb8e941474f07d839e17c803e47ba1aa23e839e07d99f600f85f21a583ca0aa8b4a9368b528af868a31d8c6a0d78ad247b874e01788563788fd63f482e20bca4be2ab915e3de8da22ae8776885855665496460b4a3652abc3ca0aaa3e6339997e44d474f00d8042068474b8a789150d7d9f600f8ad20e781f617c91ee2bd815e0d790068a7891631d83ca378a13e30f916e1d28c9a5c0474b1d296124e196e65db874e43490962ab95611d2d11647781ae49495d10d7d9f600f8ace0e781f617c8af622f815e2fc8c0e2ff8f922158fae3fe833a322836232c835e32b83ca2f188721a7916e323918258493865aea5f60a690ce434910a425874a44ca5c5460d11647781ae97d902e5b0511740ba2565f24bc70e781f600f83ca67d8ace17c863622f815e3d0831e1e7916e2f18c8f5c5973257b933a5cf8c8e5a44bc745b95f22f1902e5e897ca4e596c2323cc1653c4bc7323916e5f097d65ae979640aa5f65f390ca4458dc24298bc6306cc1a46f516f51b900352c902e52f4c9b5cf946e57b974e4ce96d232695893d8d6fa5c082d2515403f07d85f21a585f20e781f667d803e2498a4606880320178f623e88faa4a39001429d77640b976d00fc39e07d85f20178f624a399f64018c7e3f48ae226e89b600f8696400cf2275a86893d8d9f617c81f63a586952c0c6da21c4adb0d88c89249cc064008ae1098cfaa3e89d69045c9ce9a4405f0e781f617c99f68f48f163c78f0a460a4da0f2805e2918ada58c81162c0839e17ca3d23c2805e31fa21207d99f63c58f1e4608c66045868a249966209896463d8824e5324f634c38baa47d965a40b95cd39bc2d240e8dbb4079471337d796307d79a40897112f1d4a23078fea2f14c1f5d08f625cf4bc7250916a45b81ae370a5f65a696ba30796bd017d9f68f48f0a3c78ae22fe85f207d812a0e783ca51f8c8a26e812e00f8c0a2fb8f16460a4da36ea16a8af8e920b189264a38eb28f98aaa18d88be3e0a4b61a29e3e15d887a22d835a245831e1ce90e6640879e5988d1601795ce0988bc696a96752f1d30e2f1426359a966e0b49431017c05e13a931a520948e098823242990ae08a91c643a86ba1018cde3368e6e7a3548f81e8a6281b54837358a66693547f67da3d23c28f1e2b88c0631a9005460ca36450ccb22a749270e781f617c99f68f48f1e3c28f160458f821a2a4da92d9142369a3e622f815e460a1be51f88b6245a1aa31f990236e892551fc39e07d85f267da3d23c78f0a3c581163e0868a936a4b68f9947e0a185760bb812e46689ba21382ad51fdcaa33894631d487fd460c68a3c58f1e36988be33b8dca35289261b788b62138575338d18271aa242716871e732492718d89264c68ce2518895e51f94824089455518d4a652a90225184ce333882d24239022508d6fa257972d4d5d7062579735423d77225797c5338d35642393965dd97ca33895714d5d7024ce97323389529423c636226908e4c6895e4d595421f2976e2ca8bc54c6e1128428a6a6db508f42390d9249d31a573942252389262268f6e423d55a582976a03487ca2c8908e97149275dd97ca55c8b2225780d2818870a249548f0b4a5a9045e4da2e383ca8afa4423108dba8c88115450c1f617c839e8f48f0a1a2a4da92d91428f988b623ea29e3e087fe8f8919b466a04281451430e781f617ca3d23c28f2a8f9863622f815e245885686a8c6a32199020f2a3ba1e4879e0bb837621e9142516948e40e94855b1c2aa1e4568b5a9968a40896a1450d1425b196da40896dd450d1428fbd7165c4901e5c663e700b803a06863d317c967307d8695466e462466565b59c895e596566358f9666408966171ad182890870e1c59c69885c02a00f804288563bb0aa83c9884e1aa24548573eb8915214c8562144a872a18cae2635d2f07580dd491cfa64915c1f7079d2e78484f677e5d2f14685027d0531f74b931d4c2c34688450a34c2816a4284c1f3d88c1d237c8c223763b3016a57d8e5c05a8ee61fb32ba1f9776c0727765cdf014a4190b3cc360b34f4304b9cdd34dcd363d04ac73f58ac51efcc961ef637b3eba4558dccd2e9925da724e9da579fc2028e55c631469c610e0c16e0e05aef2e69e7d42dc51242d509b13e9aed2a0c54e2a04e8b1869099259c7522594a432908e891afcd361af63233d1a621730c60e7304adf31c8add8b5c07a49a413b04ea599385c13a3856253383a575892c3c208761fb))) (q (q (ReplayFast.packedGroup 6 0x3ad8b762b59885036d87e5f980561248bc643c91ca34985a261e82920369885168c0865f981d6600429361f808606d97e601584922f190ee41a80226188c7a3008f0e0a4981602580e260b82c60f283ba17d86950a4c0226188f0e61f808606d97e60158492039cbc6437a2262c08695021d7e601584922f190f247290ee41aa20e3498022618822a13a808661e80e66218292037809602698166168d9675042933c389c26008292294814e047981607fa2850a4c9c208c8b79039d7e601580226188d261248bc643b906a43c91ca021987a35c80da26298823ad8621036cd723b18db5021c9d6037809602698166169d421878d6e6218eca36d40235f9805608a84ea002986a1208bc643790f2438a2264729126036987a07780226218eda0a4866e616857e1689872917987e34989d690040235f980da61e81de01584822f190e244990f247290ee46b906a08a84ea5f78b7e008987e3bd89d60398dbe40e8675008d7e6036987a07780561208bc643b906a2e38d862cf80860f88022616809a03789c2273a64e61d4b3f18d822a0fb856d036d7e601584822f190e2449863608a83ee03689c2334987e2cf8d863c18b4260581c6323985a0f8808615b4c8f08a84ea165866e323987e3618dcd2d0d7e618d80da334987e2cf8f062708ad63268b752cfd7e618d80da334987e27080561208bc6437a22662182922cf985a0718d926058aca2d08ec262040db5f980561208bc643b906a18d822a0fb80da605980215b81d2037809a6168cda88298863b58b4361f97e62d09885336d86208a84ea0fb980215ba20a6218ece8c54cd308a83ee262856d326c1fa60b4c8f3ba9881307c61e6214b4301584822f190e244990de889822a13a800a61a8292334985a61c86169174b3f01584822f190e244990de889822a13a82926168d922b298823b0866e15f85a665f98152b2cd423c48dd50a4c59a97c40e707784820158d263bd89d60368db636f8b3e03780e62d08d7235e8d7630d8a320a4905a4688ac9262cb8e27089d261d8a8a26246232e58b8e36d8622274988a89c98752f1c22a13a8c8e8484b0315f85fa17a988654d98592b3cc762ff845e9329859263cb8e22bcb9a1aec2f6424469379f982d108c1f660b422b31d8bfe402900608a85f61a3800a61a822a1088c762ff900a4018f023c2988261f8e8a3f98fba55c8462616451f274a3b1108d88a0d798822b0853660044032e58b8e3518f850f6c30260b422b6188ac21469801021cb962e48d42886400b002986211f808661b85160fb88ad002c08661b8936002985a08a98861ab97e636583e22e58b922fe8bea0f68df63448d423548d5661f988a61d8a223f089d25c043db002985a08a98861ab97e61228086620986e3fb952d0f3cf0237d8ead08cc20e60b422b39a815731da58d036c09607180dd021c086002985a0f883ee2e48b8e2e6907a608806a03697e602a822a618847e08c987e10090ee88383ce6228fc259b8ba261d807e600804a146811a564815615b8a5298143cf08a839f61883ee0d79882147835e0b2c56e2b042336188b8e28294f661d8ba2622835e15b83962b0422b03697e641e982201a8086002985a1e786ae621822a61f8d26123840235c90f247282320d798823ad869108cd87e6228fc253f422b31d8c023649a7a90e40db41e9822021879e3008bea031848a0b2831e4e840871c3871a423986d002c79e1088b02002870e1ba8bc66bb986e20b9865002cb021168b8e30790ee41a800a34f8d3a3499876622987e28298025f980620268e6e03780da27082ca9209821002d8021168b0230790de889822a43b808661d807226383ce002887a31e8b8e2e68c620dd837201d82ea0a1400b61b982e251835a6088ace108879e2ff8c021e498661cf800a08c83da41486ba204809e336981610b839e15f89152b3cb962e6a485263cc1e021987601c90ee41aa20e2c0845a5f9809a39b8ace037982260b835a5f989ce61e8e6e01c83ee2e3986e14b88ae083803e43698162579aa122bc56622b408743c91ca43b906a8838b0211683ee2e398020188086326986e14b8da25f9809a39b80de270898e2948159368cb8e282987e35f909661e8da22708eed368cc722e38c6236850972e389fe2638a8a15d8ac1326d0ee41a980202190f2472845a2e38c9a42597e628289fe530987e8638a8a35f988a4fd9881425cb020268e6e2b3908f608907b0d6982d39bc1ba39b40872c0845a01f80865f9982202682ca2b39cde39bc1d2605982e00f9861326d802018845a61e8c9a01f80865f9982202681d62b34c9b61e980243c91ca43b906a31c8b8e3188c9a61f8d7e3bb89c2368d6062634c9b2e38a0a99397e6270809a74b4c1f3078c8f3458d3a3e29889307e64201898012f1c6ea41e98652c0cbfe4ab4ad318293112b3c45e015871a0b2a44a9904aaf360a3fa97e8e752a1c4f26d748fb23e8a866b5850e6c14a8714e85127d148fb6c59f56142a005) (ReplayFast.packedGroup 6 0x61f807e12785626009882074814e49b9875053ca728e5404f002983a01a97e6008804e61840db002983a01a97e60089862036804f353840292d988a87d926e954804e60084ea158987660881d26208a7220580e7462907e05640db002983a01a97e6008986261f849e60081d201f84ea15898823468ee60369876274a15629ca292487920e3318db5036c00a60e8c722e38b9a318a16288a808a2a782862d78b6260892c64c5825e436407f61f800a60e97e62fe8bea105987628889d2036835e953988a01f9821036d87660080226188c7231898822a8852a56a407f5f9800a60e841661d89d200898621278b8e2e8953901cc1ea94a406b008800a60e806a020a33e1fa406b31e8c620dd4057002926e60e4023002983a015855631e8c762e58b9a008806a1b786da1d4886d01ac00a60e8056155986e619806a31d8c7a21c855a620980231c8c6249b98762a88a7258e963e3188c7249b8aa2221966501ac00a60e86fa1bf982299d9889008c00a60e80561569882155986e61a806a62287163fc9502002983a61a80225f983de11c84a2616987e3648d4e08c8dd101ac00a60e80561558c7a318a6760dd4057002983a536988a015800a1fa9839015c00a60e8c7a318805661f8d4e4a98375015d822002983a10598762e880225f98bfa3008bea36989d228880560c598022e395ae31c8c6201a97562a58aa20838f1a1a6406b05083c643640572fe8bea0088da628897e661d89d231c8b8e31892be60b820e600987a2a58a665d54023002983a31c8b8e318802261a9802015982201aa44e91484163568d6261f98762a898826228fc22e88a725e2406b002983a01c805701580a207ba38a60b4057002983a84c800a60e806a99d988a008986a31c8b8e3188556156986e62087163fc8056620980231c8c6261d8aa229c966501ac00a60e8c7a318806a608802261a800a60e807a0f78c7a31c8b922e38b9a913a4521058d6261f98766228ba23f0955a11d80da6164023002983a84c800a60e802201ccc7a318806b1558375015e16288a89fe2a7402301e8b8e2e682f60a1400b2e38b9a002986a00880561ae9821015d82e01f981601a807261f8d26008800a61a8302015820204489c2039985a1188d7e0278bc643790f288991ca10c8db615f9221039c022080800a61a830208a8c7a30080e619fa23e0f287620ee40e731d8bfe9328695015c0560e79889021cd7e691407f015988a08a83ee01f982e021800a61a80220c083ee08a80e6028807261f84ea2faa39204489c2600814e17e85ea621985a1188ec68c5414f0698a161a5407f002986a008805662280a201a8b8e01fa18e270869201c987e34998621218bc643c814e472985a9008c1d039c1ee021c35e15b4057008808601581ea60b4057021822a13a806a01c987e349873210190ee8a4802201580e661d86be272987a081982d039c02231e8c722e48b9a01f814e61683e2036c0aa49640570218056008408708a84ea01a807261f8d261cc840643c91ca437a226021987603980da616414f01c987e008807e43c91ca08a83ee2e39862053899627089fe0388ef661e414f355856d036c07261f8d7e11880da605809e6918432618857e9a68695036c02201f800a0369869039c02201f800a61a80aa0f68101038cd261188d7e36d408708a84ea01a807261f8d261cc840643ba29243a90ae0088ba20394073008822a13a8b8e282987601c8d3e02180e260884026228ba21cc840643ba29242c80e71af89c204482c609a40e30088b8e00288ae61a40db0f6a529021c0222e38a0a61d982e0fb800a61a822a008898e608980206d807213a820608081ea61e856e6058a660d7811e622814e87f8815015c20260b402331c8bfa3188bea5f98086038987a039981607281fe0088d4235298822a498762868a622739341008c0865f98056117985a36483e207f802261880da08ccf163c29349015c1fe038987a5f980e660581ca0258bfa31c8ae60158bc64bc92fa43b8b0a96041ff038987a5f980e660581ca025805607f89c208ca4462f14233021822a008986219e800a61a97e631d8bfe08c41ff08a8022618868607f4233117985a917900907fcdde02140e7008986210897e602180226188f2a616845e0158bc6437a2262c090f241790ee8a480e261e822a13a8c7631c8b962e48b8e2fe86963c58f0a62098862b88e1a34ca3723afa666888987629490fd038c02261880865f980563c780e207f8f2a616845e03940e35f99816025808600898623c7805608a84ea31c8bfa31882321a580da60b8bc643b906a0a4987603889c22de8b762bc8d862b29629038c05631e8c722fe8c020389dda0b18a520f28b720ee85f62bc42933c78c722fe89fa35283a22dd8d862bc4233008823261840db5f980226188ace1a5408700898625f9805661f8d261248bc643b90f241a91ca02181b603689c227580ce61e9802737898a60598820a4862235b8d7e75098590a4ceb2)) (q (ReplayFast.packedGroup 2 0x2e38b9a318987e0159876600a2d6622806a26398223998ba26208aa229c9546597846e1c2985a61987561b6406b01a800a60e804e8b5988a61f986a3f08022618849a600805661d8c723188d5a6208aa229c954d01ac00a60e804e01e8419013c06a0089862002983a5f980da0b1804e) (ReplayFast.packedGroup 1 0x4f1588ac1008c58e902400b002983a013a50a002983a013807a008986231c8b96)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,55399466),(3,25282040991),(4,7316170302288301060),(8,10492577332614666),(9,14315832778760),(15,25682068111),(17,14311925769224),(19,31859231276),(23,8255076329497),(28,11084274406020),(33,10351427526348303),(35,31856088719),(36,7507628108890246),(47,14871640497319),(56,12674084645129765),(57,11440149518883332),(58,14175569224269),(59,7507624616862340),(60,14112633700895),(61,13837352907399),(62,7507624616864913),(65,7047339142091398),(68,26883465353),(69,3681984076846471689),(74,2198916660053385486479),(78,27702433451),(81,3392347022556472452),(82,1804118820294498826),(85,122067),(96,1968079205578614054537),(97,3501489495608205956),(102,16383072362129),(103,54353567),(106,14179607584911),(107,211743),(108,14179607584389),(120,22859012653),(121,1984368424414622225),(133,1967268544432590345),(137,49640493),(139,8812407777757850),(141,16797136160921),(145,31590016667),(146,12252776573075),(149,61164077),(152,8707133160381090),(153,14871641283751),(156,27563743892),(159,7755220623109253),(160,25131253814),(168,41759374),(169,8670227166728839),(171,27295046827),(173,16314218419850),(175,8670227174593159),(178,16241463478316),(179,19257708261908),(180,21640823327),(184,8669813247656601),(196,12665898739848),(198,14868144796308),(200,1021823814835202903576708),(201,2310084147881922356378),(204,7262089777528337),(207,25543124622),(208,11016496292491),(210,6838640511356036),(215,64346835),(218,49365140),(222,7259953953513999),(224,3876957338484241),(225,6351137682297994766),(226,10068167992557082),(227,19662099983374),(228,3091958432413905595406),(229,16240656540205),(235,31991873695),(236,25543392910),(243,8425382369387182),(245,3429222239252329096),(253,125675),(254,10387101273607214),(255,20075359784997),(259,6614031797250167814),(260,30646815381),(261,51730597),(262,59853444),(263,30646815364),(266,32274502374),(267,10351222040580135),(268,10351220965264902),(269,20217633197577),(270,10351222040579590),(272,24473325190),(273,30917876903),(274,30915776134),(275,30917873286),(276,15829952974470),(298,8494579525980845),(300,64326293),(301,31586864777),(302,10492233332577802),(303,52260007),(304,5372203513187933706),(305,6627536028387473),(308,13081845784235),(309,12805221734026),(310,16105367754923),(311,16103756617354),(312,16105367230090),(313,16105367754378),(319,7331291516149805),(327,3699591022661129),(350,31724757156),(372,2787442124183145030158),(391,62738063),(407,8315621627681297),(409,65633463),(410,95927),(412,5390250208644323344),(427,32124522121),(428,16654183782027),(429,15903245291158),(432,32932193941),(433,10492233063878159),(436,25012299413),(437,32529542323),(438,32528492178),(439,32529540754),(440,16655125669522),(461,548607702689322720577556),(466,8671736452701342),(467,4257884090161717293),(470,13147069030543),(474,64847545),(478,32530851479),(479,969752721797568008708),(481,13081444705446),(482,13081841052814),(493,24467533881),(494,24467505721),(495,3418182885061137),(505,39907897),(506,45173397),(508,27971640991),(509,16311526971047),(513,9434640316897796),(518,28641167508),(519,5858627669931890732),(520,14537822081400337),(527,1750638641698058769),(528,33738286738),(532,7755020111804075),(533,33610372250),(534,16448427742887),(536,13081982624938),(537,3970569540789164203),(541,4439156316495236758),(546,6552823029590573),(553,164639),(554,219935),(556,65655527),(560,6556823548625471),(567,6556823548624430),(570,33200629415),(571,2092913038010362900),(572,4257884090161717805),(573,25146769038),(574,8316454741499949),(582,25012299410),(583,16312200422059),(585,17001682408639),(588,8283473964521114),(594,45636648),(595,3699788616700867217),(596,63272623),(597,7297136859622022),(600,11406618723912196),(601,16655798596275),(602,11406619798702596),(606,55939717),(607,7471884842333237),(608,7572182309449),(611,28368513673),(612,15695473642116),(613,15696547383940),(614,20493313791503),(617,16593123120273),(618,16589229743761),(620,16933632422535),(622,2198916836731160961162),(623,15833585258121),(625,32400841414),(630,16105367754375),(631,2032750367912719618694),(636,16524007018121),(640,19662509981206),(645,8495405637407428),(647,15970888681608),(650,195359),(651,8812479994763946),(656,16592989691593),(659,16451657373322),(661,24202298039885),(662,6836921314907270),(667,8597867883039),(669,1154455513346898949663),(672,32274470565),(673,4258020138482423308),(675,16309915047562),(678,31730014916),(681,2182737366376267289),(683,1035021001272032513551),(684,5766898775895075376),(686,6239131256561290),(687,12425591528131598),(688,88108),(689,16593130984618),(692,7261129063866511),(694,8810551273931418),(695,32131618447),(715,4258094769580038669),(721,31998188233),(725,16383071298190),(737,520199608588819305872921),(738,19661164658193),(745,6486178019953173),(746,6677218756628),(747,1750392831999753745),(754,15146924716692),(755,16797136956052),(756,16797136160916),(759,54357679),(761,739186787666307326478),(774,11970670339856969),(779,31998180494),(780,9856648229432337),(786,10104592410645006),(788,600638190020214928398),(790,4903334301642531342),(791,7732475925962986522),(813,24202299085329),(814,16516053762094),(816,24202299093072),(819,10102389892739120),(821,25166390008878),(823,53526604),(824,8597930790430773),(831,32676104392),(834,41755271),(839,11407790846519817),(842,1750639123141246489),(845,8536936703509),(866,16042699105430),(878,10873943130142),(879,12674635349135400),(880,213845),(887,63034056),(888,14871644696217),(889,8531211577296034),(895,16659698002580),(897,2310192869246719329442),(900,17273598859435),(901,27291900075),(905,6561611630827821099),(908,8811239545853579),(915,8071335862427821),(918,4331810380754030764),(919,8531072653024930),(921,62212740),(926,896327513966534466572),(927,4257883677039548940),(930,32128201383),(932,16592452820682),(935,8319278154880165),(936,8811787151040162),(937,63270575),(952,6489025786398395913),(970,31319215759),(974,33080827551),(975,48053905),(976,6731987746365065),(982,17212950832818),(984,13765545857088),(988,600638190227451559449),(989,16241463476269),(992,125652),(994,64342227),(995,3970782161138690180),(997,8669813247652501),(999,25549167783),(1005,16245362620564),(1009,8600954436118540),(1024,21237891614),(1040,2127673134846066193),(1041,17280321822925),(1042,1749582148462719508),(1043,220001),(1045,3948149370017293),(1048,16797136956100),(1049,16524545479340),(1050,207625),(1051,29569659540),(1052,19662509993503),(1053,150285),(1057,207631),(1062,20493046666767),(1063,16309646347919),(1064,7259957199126031),(1065,26875039809),(1066,1913118077396995599),(1069,3948149373163021),(1070,2198555448270330287631),(1071,215833),(1072,64087730),(1073,1749476389053805076),(1077,16589230792334),(1078,28491950096),(1080,201509),(1081,17279518606498),(1085,16593392081550),(1090,215863),(1091,4402140564703705141),(1092,13763260256900),(1095,217903),(1099,8495816743920270),(1102,211767),(1103,25140739734),(1104,31730014922),(1105,8322989976095),(1106,211771),(1107,213819),(1109,222011),(1110,19662099984910),(1111,4349719019989599394),(1112,217935),(1113,208751),(1117,32125832847),(1119,201541),(1121,3393193098367496245),(1122,208709),(1123,17208107956885),(1124,32537422484),(1125,23381421615641),(1126,8597930794108981),(1127,211791),(1129,17005177570466),(1130,1737170469836129591343),(1133,3811435706829984263705),(1136,8318657665536657),(1137,199535),(1138,208745),(1139,20217631100425),(1140,8174891275718697),(1141,32805065364),(1142,12527377609257),(1145,7084724688596113),(1146,3753197108367465481),(1147,8423450695245967),(1148,12806296000167),(1149,7984500744212),(1150,17212270015633),(1151,13834129844359),(1154,203625),(1156,8670227165942407),(1161,15147331818117),(1162,15212555105970),(1164,15695473642133),(1166,276136600307031751799606276),(1167,16448428265094),(1168,7754883076814996),(1169,4457805617201508002),(1170,32528492181),(1171,16593392079502),(1173,11758256690334734),(1176,5588619149530911263),(1177,6836922120737924),(1178,64309892),(1179,101029),(1180,8175442374234153),(1181,33617698463),(1182,144145),(1187,195),(1189,16588959996561),(1191,15833180768905),(1197,8812545619080335),(1213,8597930789382197),(1216,12806297311397),(1217,3717098077903404559),(1218,13081982624927),(1220,7261129466519695),(1223,12117487992877),(1227,12736898866825),(1234,4295746193206367394),(1237,7472847441398336),(1244,16593127055053),(1245,25413634697),(1246,16659690120864),(1247,3970569403350210731),(1259,8493269952574097),(1263,12527377612857),(1264,19664387989023),(1268,12527377347096),(1269,6414009820802072),(1281,28494066265),(1282,28494049876),(1287,6203462870114831),(1288,7472843683301952),(1293,14589766986270),(1294,14589767248414),(1295,7261954095783558),(1304,50164403),(1319,3716533751274545679),(1329,14592988473910),(1330,29577009812),(1331,16317309628629),(1332,22279223282185),(1335,1736990112672211292710),(1337,8175442374248489),(1338,32528492167),(1340,1750498178957590033),(1342,32275026660),(1356,7262026288369704),(1370,122920),(1373,7257889295340096),(1374,8707133297992334),(1375,11757088458445326),(1376,65629855),(1377,27971127435),(1379,25140739737),(1381,33212975304),(1382,28630398085),(1383,5588619561984085017),(1384,14389256466569),(1385,1145039672863351646028962),(1388,4367592540483716258),(1389,3753480931387678761),(1390,4185192351450550822),(1391,1700312869599257578517),(1392,27556656276),(1393,32936921749),(1394,14592193390640),(1395,55634496),(1396,12797954261562),(1397,1626381703966952278029),(1399,29569922069),(1402,17212950041265),(1404,89134),(1407,3717094776948662799),(1408,1921853942472090087977),(1420,6132957785691273),(1424,11016497345166),(1427,52),(1428,51726893),(1429,2253823700566001347110),(1438,27556658836),(1439,16933632445590),(1440,33615628488),(1441,3357086085000224287),(1442,27428165686),(1457,8668024526163097),(1464,12806297312423),(1489,62964288),(1490,12942928595008),(1530,13558175830662),(1531,2180107296821870860808),(1532,14311925762056),(1584,5638851964182024),(1590,16448965138058),(1600,65889938),(1602,4401293662086260232),(1608,16245767606917),(1610,729819441663666314783),(1611,48054431),(1615,32932193938),(1616,4185192351471292457),(1620,8597655107217461),(1624,16312200418959),(1625,4185825808144715817),(1627,55937177),(1628,4185614698131509797),(1631,30915776143),(1632,4186670920545378345),(1637,49888921),(1639,2143142813759340562441),(1641,32529540747),(1645,3718012876016095296),(1646,4349789522949660816),(1649,600638189952170999322),(1660,10351428197436934),(1663,2143575159334322085929),(1664,2310277371435572538382),(1665,64584891),(1666,64583327),(1667,7047339143139972),(1669,8635318493599909),(1674,31317904021),(1675,1130788732783394451124271),(1679,4401999412722935820),(1685,4186037186293948975),(1686,8173788531552782),(1691,62484127),(1692,3429221895386463285),(1696,14112767423633),(1701,6274934884555307),(1705,13764335571590),(1723,14524822417062),(1769,1163735195252845768155273),(1780,1736990112672209195556),(1784,8212276013514897),(1792,8495816879988909),(1799,6486041952284717),(1803,12885121757109291),(1813,48053902),(1816,10281065629633037),(1829,3393193098364350517),(1835,31854512772),(1840,16449637537418),(1860,8385585190298159),(1865,188203),(1866,32126883471),(1872,30916562575),(1874,4258729888145512973),(1881,8175442373722153),(1882,4367980190405057186),(1897,13081975489073),(1904,25009673893),(1907,2217325329197302061584),(1913,30659676804),(1914,3176525657860753940),(1920,31326309001),(1926,25274689681),(1930,16243074618532),(1935,26881365641),(1944,1811173830022269007913),(1949,7046782928591424),(1972,4401999271676662320),(1978,4403688678676025392),(2002,4258306302629927437),(2022,16041222711973),(2023,49102487),(2041,17281662946454),(2070,8596278272615957),(2084,3447377582754179727),(2120,10280714513697284),(2121,5766898775895334417),(2122,17280321821380),(2123,24744125599),(2124,45173385),(2125,16999254146714),(2126,33193800340),(2127,14458119876249),(2128,5588619768545176086),(2129,38401764895),(2130,31854774916),(2131,16998448837256),(2132,3377775690813640562191),(2134,812775711681219406856),(2135,2182033468607962120),(2136,28507736741),(2137,896327513761860304401),(2139,62487739),(2140,3393297412919731332),(2141,181077),(2142,729819441732654226975),(2143,13353362459780),(2144,4349224717299053713),(2145,25550220467),(2146,8847113526539938),(2148,21516594318),(2149,16247379040923),(2150,8493750586253966),(2151,16995225774216),(2152,8811239533256331),(2153,8597649458778632),(2154,65658039),(2155,17209452222091),(2156,4258024827678390317),(2157,8493544830476942),(2158,32805065412),(2160,13012050987653),(2161,33080047279),(2162,6733227524708517),(2163,65923812),(2164,125671),(2165,33746417824),(2166,2310277371435035669518),(2167,3176315377472005680),(2168,203557),(2169,45173380),(2170,199467),(2171,9436912354597380),(2172,16313948932740),(2173,61167781),(2174,7508316913742486),(2176,64349421),(2177,9471478259026436),(2179,207629),(2183,16247379040907),(2184,4367979984651125922),(2185,199463),(2186,28506688165),(2187,27432946341),(2188,59857061),(2189,19661701529102),(2190,19662106279438),(2191,24473325193),(2193,64342195),(2194,14317315236494),(2195,2021310365301481487),(2196,4512023838819179691),(2198,64344776),(2199,203559),(2200,14593267132472),(2201,20567091776),(2202,7297276175522952),(2203,16512033276432),(2205,1921456566119264700936),(2206,30783661714),(2207,32123213479),(2208,16524545479372),(2210,3500820990655270020),(2211,8493544826543240),(2213,33736451730),(2214,153381),(2215,64609467),(2216,32396373679),(2217,25550747314),(2218,6203463698489870),(2219,2236207379969595496098),(2220,32261366416),(2221,8597929985130549),(2222,32946890917),(2223,14664681468548),(2224,16103756617349),(2225,32931145365),(2226,33199580821),(2227,16866927020693),(2228,28494080651),(2229,64309897),(2230,8596684682844709),(2231,12942928594989),(2232,6486037373407781),(2233,8316453904472613),(2235,4401717383694146085),(2236,31870799048),(2237,6626916073285685),(2238,8812202961770643),(2239,16593130184879),(2240,3393263331018360975),(2241,62494398),(2242,11759150178277902),(2243,271296174662301883736263684),(2244,31733160643),(2246,8493685633802402),(2247,8108099709263522),(2248,64875241),(2249,28630400660),(2250,3500961728144154244),(2251,8389991567293602),(2252,64346803),(2253,29577279136),(2254,27832972975),(2256,16592586760337),(2257,32805857988),(2258,15147331832453),(2259,43321389),(2260,16933634019990),(2261,16385888058530),(2262,13696692466830),(2263,16379843008138),(2264,33616919735),(2266,62216357),(2267,3212767088511310378),(2269,12806281805875),(2270,24607545515),(2271,2180937797416389270180),(2272,16448965138603),(2273,33213237383),(2275,3392910653373043239),(2276,20438914697),(2278,28630398100),(2279,28628824721),(2280,27563996308),(2281,15696547383945),(2282,10915477798539807),(2283,3212766661833941013),(2285,10492233734966797),(2287,25143891615),(2288,2021521471400058893),(2289,14389802781321),(2290,10280714513697293),(2291,14321487269511),(2293,16039736072329),(2294,16655798593191),(2295,2254688603487899512873),(2296,64841362),(2298,1108825958292836601350),(2299,53516352),(2302,20218434833935),(2303,7261128526208650),(2305,14183077026321),(2307,7259959083209865),(2308,10351222039006729),(2309,32123735686),(2311,31318429318),(2312,30915776137),(2313,6561189349643294764),(2314,24473325199),(2315,32125836455),(2317,30917873289),(2320,64072345),(2323,30646815369),(2326,31320530087),(2327,16037322251431),(2329,15897598187146),(2330,11496591528580),(2331,65895084),(2332,1182864974000693092902050),(2333,17205151221402),(2334,33737501875),(2335,16105367754383),(2338,3212344186721561108),(2339,8668436978551967),(2340,29046966420),(2342,4348837407603625092),(2344,2253822641588261644825),(2346,27563999386),(2347,4258307129145063480),(2348,8812685068696738),(2349,61164164),(2352,65880212),(2353,61723336),(2355,29577265291),(2356,2180108711771348426797),(2357,7507624615810182),(2358,11978433175173),(2359,29577009824),(2360,12805221734031),(2362,16796194261652),(2363,64349349),(2364,13766347526788),(2365,8458418553920064),(2367,19661701529113),(2368,8493755160682129),(2370,61164169),(2371,16589229990542),(2372,8388202044153489),(2373,32677944012),(2374,64317093),(2375,17273598334602),(2376,62487735),(2377,2180901626364667392041),(2378,10464725373572),(2379,14937676148402),(2380,14590714915474),(2381,8600753133669012),(2382,25279158947),(2383,16311525660298),(2384,1700312862383578308137),(2385,24594399290),(2386,32529540757),(2387,31854774933),(2388,59853461),(2390,17212950043345),(2392,7614279932783750),(2393,3392558803611570697),(2394,8636763337743018),(2395,6128686419703327),(2396,65894548),(2398,8495676748289169),(2401,32400841389),(2402,43330093),(2404,3753903960814033468),(2405,32932195507),(2407,14584800133173),(2408,12942928595588),(2409,6130614857912871),(2410,28485937760),(2411,28637738137),(2412,8495682661212305),(2413,7613663604445316),(2414,4349224923863546554),(2415,8319551959833225),(2416,65629871),(2418,8493544830476936),(2420,16247378252965),(2421,16245362620576),(2422,2253823204534321961513),(2423,8813030408809630),(2424,30917873295),(2425,62486191),(2426,8493546444507281),(2427,17212935335591),(2429,19662508932622),(2432,33603810979),(2434,4404009124594541730),(2435,12186873528364),(2436,8671258779164310),(2438,14661986628232),(2439,14179604701327),(2441,13150433142418),(2442,31870783665),(2443,25543126158),(2444,3357164575662302228),(2446,17274131786894),(2447,5378642594998538279),(2449,16040811896969),(2451,16040144767620),(2452,30922333351),(2453,13150430245527),(2454,970258182476773200905),(2455,11440149518095364),(2456,28368791186),(2458,24202297252425),(2460,2143575159334315774473),(2461,64309909),(2462,27563743904),(2463,59853357),(2464,64309805),(2465,32932979365),(2466,62212653),(2467,31859237541),(2469,53538892),(2471,48573065),(2472,12733407892100),(2474,43323949)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27953,get4 s27953 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27953 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a38d114dfc8b64df51b730d91b5523c5be854412b3208129520c0c699c494f0ef894d507e2aa50781c66304f4f3d3854951fcc063e995a52abcab61728aad4c5d1624c543930e49315511cfa297754332448989502c16a31454072d9a21d0e2cc260e24fb33eca6114fdd02e5e842633a58b5a8a782623cb531728c93153a8c9123a6819244c498b2628ea14f1e08e7db85be6fd496f25b8a994ecc8d267153a727a81094e8c6f2754531b8269e461c1a0454c5cafa55f530f2e39ba50cfe61e0cf530b19895654bcc64e4ed52c757e96a610995514afd2be40f902e5e752bf5e4902a5e652af2a692a73928ac124bd28e8ca46531f2865124ac92a24b525b14d9a69494cb225e6522383a9e661189f011e4c6b61e451bf2a68a9e25c95b11adcc121ada6513dbcf6e5f551bb3a5924d46bd02e4e1492b24f892a757492f755892e76351a302881a51b6c33e1b651873eb890e9235183403916f3f5a47d455d02a5f54c8f323900542edbde42e9f4544dc90285b5133404900e303a6391e2da0a2408c0e1e24c4b58b902e58d43b70ed9d1915acc4a76244f315a84f1449c3960b24c4b24f9d590e2c1763128389194c652250455f1578ac1443c9d63b045534438551445ca3205da1da2f89a01443d03e40b94b9154c55252d50ff1ae972d43bc45679950eb2d6a501205c81692c50b300684e542bc1d275550972438816560509340b96b51aed09240b86b9424d7ca40e973541ed07a5c3508f7e7913d41ed78640b978d418c61665f4533418853279a853a6aa453314c85366d650636dc9e8614ba0f9417c46265d487704e88511dbc7721db8875416c07a3994e7f39f805d414c51267347ab1ea87ce1e893a51ead5061ea93a93fcd5be71b4fc372c9e461c0a0453d9cf666f685ae7ad4f877229ff61c29fc13d9c5821629bbd39fc7e61f387ca4ec41973a583c20654bc72f19f7a39f850279441970658b5a2ba912e320a3593bdc7e61ed405f1f993c601796493bbcc6e21c4ee71cc9fd533fccee33f4edb6a5a36d3b3db7a1c29b253b1c9d23b04dd73548dd53b0c09a35fa30d149df961699bcd13ccac286c8ec23b184f21499e053b1de221439df13b0e1b28b9853293448fb23e8ac1327cc9e3b09b021499b413b0c53a1489fed327dfda6cc852a8224c1b3278c193afcebe11b846a6374ebf631849e6b24eb76339aba11e9b112a1c21a74a8f2d23ec8fa3ad8ebe13d8a853afceb67e485226bd4eb7149852a13e9ae139bc5967a74e5f1c89d0d141c1e275143970e58505386c52a7cf4de71bc8dcd375dc8271e852a68d4dcf7d69afa14a9fb9368c4fa6de4d5335484f61449c8d354da3a13e9a49104c41233ba54923ccd52870841d1d3c8f21d348df6859061141c8de141853657545076a485066b54d7b6ac84f67824d7735d8d7a72287027f04d7b1c686ea7214d77784a3ae7134d6f1bc9841354ccea33b99a61384d338269cb21cc9e451e3cc022ff878d1a4cd321a49c9d34cc6ea1bb9c5d2eac95e2c78ba9336c63607781c647a473f1cf9d7932eccba56e9d1532eccba766845a7404cbb118847673b43b7650846211e99250ebcfae0ae87960eb861e0ed46c33348cba1ca86c23314cbb32e8cd33368d3275d8cd21c3871673aa6767614d331ba86f21b986ee76e9cf299d9c3d336dd8a75c91861be86fe70ea6767684cd375c9d761c49c35218c8628a5886d331ccc67629cf21c69c3d331ccc673b872670e4cc71c3871270a472b4438cc61ca871673b4cc7768870e7434cbb32e92f664f801e49a4cbb020a54a33b8419326cce633ca32d323cc7e3ff8af131dcc7612284967874c777fa84827934c2345591b9307d02e5414c170cb9599237c3967889f561409b15236e63273b870676844db1378e16136834e32248c323088de30588da239944d305d6865104bc739f851214d9df92e4cb922f19fd61ba9e252f1c71e1bc9e0d2e8dafe1bc9b192e4dff678487067f04b7f24093092b5c6120288ad607c81a52dcceb69094b6334b806625841a704b81a512ecdf216c84b92d0cf02401477f014877d2cfc3e6730a4712b3ca5a0da4a972a58ace5794b030789a7e75185027414acf583902a5854acb7529a752a5ccba40b903e5874a934a3a31e3ab456335685621044a0b50294063058c22503498b3f48fd6397a32d22bcce29529199221d9ee3f999e5189c3e20f98625205cfd23f58de68cb46bf755a1de754426b09a9979129c4a6140a60e5d246bb40797311a4c71a78c467730a8c165f24623301901117ec01e04245f71a18ac1168c1ba65e426b09a9f05154d02a52b454b30f8dfd10bd0225ae44233d98f6e5ac440740b9445100c08292d43db16b85be7c343a3159839f8b78ac10b1c56a86c8ac10a4d9a211ea00109ac49277842332e6a66108ac60a938407f166807d07fc5522b0414f053848612097f5053d7e2127984d021c46e02140db1528ac101fcd8210b406b37c80223b38d72015d11a4598e71) (ReplayFast.packedGroup 6 0x15e8d4e2078f067ff82c68019be26c180fe0f18a6a3b587b27f687e21fb97150b1c57a0b1a0023cd8e9639b88fa20795f26c18ad66f7817206e8f7a6688fba8b5a00d2b5c61e2b59eba11e99a10b1c8fa3c19ffe15e8d4e0b18e0e6c1928e39b8e9646981c23749bdd3ded7be5c9902e5eb45735d6975e40797610c1d26a42c85710b7c3060b78c110b1c3de0f982c5043c02a006810d3bcca726b1493f24f845611b9e6924fdde21219f05039c0e6054893e15e4eeb19a9d2924fca8624f89f935cd03e5d14b735d1973e2cfd01a5d04a8735394f924fceea3bca0f9078c3ca07848771fa83751ecd3e24fe902e4ff463b4b2902e4b0456b214a251119d26686440e705480e615e88fa03f8b662dc40ff0f78cb23cd8a9a2a78d4e31f8c8228f837612c80fd03be5be3cd40e7054928e3a38e863a6857a0f78f7a57c863a2b0a57a0398f3696c881e191846601ea422081836a99d856a03b95ce7c4846e840456b043802a00ba1721394467207846608483c64e5446707e9d2a19a87fe125856a1ec40ff4a38e8e3a191a62cf8815039cf7a054857a3a695f218e8ac295e81b63a383de3538d7221d89c232ba1622a180fe9088ed6565893e1ec84666b19f0a0399efd2a1c1520f78e964a38e8635391a63c18e9a2a1821a68291c306ca4b518ec63e18e87b13dec1522dcce9a2dc95f13b5d28e0f7881621d8cae4a388023e087529824ebb00a84dd21dce964a38e8e3a6887539bd592562487752890e62058b9621da251374c1aa6829d29361cd866f385826f04d871628e6d35ccd863538dd934dc8563e0485f2178f561b84b732dc864656a4b73562864a1ec43fb01ea469054c3fa054a0068028eba27ecd3611ccdde5f3902e5f643fb15e8f2605483fa353a5524a3847295c968111ccd4e0f78dc6439a1aa1ff43fb7f68f263538f2e801928e0fe8dda3649eba94299a211c881f56a87b354895aa54b901e54a43fb35383de37189fa439900686a8fa20fea00e99d881a3de43fb3ef8fe65d395721ec96c1056cd820fe41534af8b72207400705480060564c9f0cba4a92dcced6549481f20792be2948dd23b58d3624f8c9e821a08e8228b723468dea35c921648691c64828e721918db2377d03a5364dd315e8d4e20792be32c8ed637495b237788b231f91c14afc81e3c9857a92d926e0208fb52d8ccb231fa5d1207c57a2078b623c98ed64af95275498d361918a9645b87fd4afced634d95be24f92be8f1a4ad2d8c81e5798f2623e8ed654995ba34d83c619182122d89da5579c81e3c98ed656c55bb549939720384954c2c052037516f242a5212d8c60a2a54ad3954a571207c57a942881e15e8d4e37488b2100a571207cf2e2078b6a15e8d4e376a55295c88b1207ced656c857a35388fa3b583de3cb916e2db89c227e881e2b4958a46b930a40e93952b4cad2071481f63599e667a95ba6768b6237a8a7234b881d2b4d28e0749a6a2b48815565db3282280e681f516f35383de2d48dda5658cfa36388164018c8e8a7860a45b55d763599e629c99d9071c1c663581be63f48fb15c88f956fcd3624f92be6cca08a29aa08156ed7ee63541c707181d268955b355a938e1988d375d19739127c49e11a9f05221c88667b991a34d99b14e3d3924e0901e4e355af3e8900556ad57e558902e55c55a787aa63d566e1ce401559346b939640e938946bd02246b558b4cf933a4079331126cfe634d449712699e2125a085126c49e12699c155fd02240e9565149c526163858a706556f6f484821159979557ca5a04041eb83581ea76c552755b955e40b9525443d1663354ed73ba8ed6841417b075910d025c0960728179201c80641da3c9201c0622015203332a3b5438c1be893410b02881092a4c2f66a9461b1868a9110ce1ea00840e327ea22d000c4861608d2635f80e2480920688990e210c80028484b7b3c78a0e2de53677739365556cd5a156a44d019c0660768a668818159258c0669978961039c06614a8a720398b61042c1f2042555304494270c082f60da542327294212dec20a2de54232998d2205253df3468a7299653ab508971144cc9123a69131341ccea9544acf0f9a47e3418acd323ce96323532b13a86994c1d2ba4f780d24ea52cf4b3930605a81764ca52cf4b3945e05c942524cc2ae24c41e30789db1553c51a73c525b76c925a73c554714a9a650c4e13287980820c44f4f79c9b621409f952f3cc3e3d38bcd545c68686d40d754592ee0359321545c0ce0329515523e18a523547f2d4947e8d4554376d85b274e553b908821954dd02295155035f494ff25496e9502c64e50254b740894b54c2d30a4e254f766881ba6f743fb0fe8431536d03640897d1530c68697254bb203861e1e553174c590d1523e2ae21b543b05c9be950dcc968594f4350e94352dccd1a2dc43af24383ad3b2ceca5234ee311e8ee1305c3c23054b6329c8b6107ac1ea3d054af156a369529cd267184a432d48a41528ce8e3a18d13)) (q (ReplayFast.packedGroup 6 0x2c596f9078c5c6078a0861169e691b1cf62177d0a640e90225dc45336ec845e6f0449b67798d607098fd05ec74683f9c12173a0d1032cc2e67a40bf14c80e602f8f0a3c380ca1ab861e49b817a83a802683b9b567038152837417b287817a126857283889d6676449b287817a2738571032c53203980be3c28f0e3ac849a13a853e1a180ca01e85de83aa0ee7e29f021b1926a83d46c735f8dee3468fba3f98e26485921a87a920a1b18dae70389c244445df177926e05e45df3a585de39b417b298817a83945df3378b165c284df40e978105eca621b840cb3ac926e28780ca3a5817a83a802683b9f8a6d5a0de34889d22988122258417b276a0e28399b527bf99da346805205e40cb0328a69126c53203980be3a6849a38384de006a1e5126ce9a1a281b61058ac23c28f0e1268aae08085dd2abceb228780ca3a589da83a80267c09b5634880523b149db2739531032ca1e032857227389da83a49cf27289ce67849db009847a7c0453303980be06985e23838532365a42e112866a27649f790b844a00a866a636453303980be20789f63c38f0a48881a61788e962ab86860808ac28de836a14c81e22b3c2f62024aaf39b91a22a18aae0709c121189bb12abda9e1189b5927dcf0a26dc26a207488773c9d1a1189dad1fac7b278b86ee71647b31ba871a72641e307885c516ec5ce16d9f95122c48a79a995e1289e41122c5ba122848e67845e71f98e7e1f593ed16ee08612499c112fe0fe7e385be70441e311d846279041a36d89ae216f9a2504ac4461108ce6005841d02fc1a204a80e602f85e5032ca6a0788ef27c240bf1a1853e0f780be353928e8d580ca0bca459032d5f21fa83d902fcf22055868614f881e57c8e6e22189ae16e82f288f80be12f8ad62db80ca31087b227d89b50bce1aa0bc8c6a87549b702f84be2db8c42202a4ae47693d116ec9ae16ea42a00fa4ce31aa1a9221c3da217c5761fac03e26d45e706880e617981291b8ca666d745e787d868a3c8820e177c7ea0da41a30688129126e0e66d485127e141e329a95d611ea0fa29c9b59068c0e619f81e206885e612641e3254867e77041a3254916e039867e2b0868220785de44c81e287da132105a1e665b801e020a5724018fa21b8a2ba06845df17c849b40387ea95c41a329a8886068847a83ea102731849a81541a37c29f1271c849a7b5412b039812a06981a20ed85dd1e0c1ba65747471d1849267a98fe17399d51d1de726ec85ce79746b7028807655743b71a183b614da35e86a82f231aa4cd14dd1f21108446133a29e339a3850bcc9ae0559a6e86a8fae1e083ca95c82f21ad43b70ed853509acaae09a453720795f239b85366f09ac617181ba746997a0c0880a8e4a35d14dc536118a0fe1729c110edc81e1d1803e0da83b61d1803e04b9632028807694a91362b3474785b9181177c12a0688ac23c8868a083925910ec442111802a91941eb85b8e1240341a30698eb215f85de17685d619f8ac214c81ea35f881e1189e6e79c9bb27978dea0278e7248ba25e10e873a1d19e2e068900e00e885d07ac1ea7c24c9b45b85e6326844d2abcaae118847a6574c8f428942d30bd99226698fd2b5d99267a85be63f4aaf79a99e21179f0529ae0e2676847a7bf49b75509d1915dc9b615d9f0e16a9f9526ddf8283685b27be44bf12f84463ea8c8d26bc15694890122fc80bd171df06778848e7b845bb90a9a6e2ae457717185ba7a7440f26b89b62db41a3254a51e403412b04a86861a081a6068a1061039c1657ca37a172a45a7c241a3069812a1a18ac21a08f1e3ac8daa06881ea15d8a6a8de881e57c8cde4b1842640796a115dc686103cac207d925904acf1e3ac81a60f9812a15f85de17685d619f8ac215da10683b9b5e7059f0a070811e2ad809e1038cd515dd28e0688c2e8d58e6e3728ad504ac12a069453779c85ca6ec41eb6b1853677841a715d9e29068de6614d9b5504acf1e04aa0ee6d781a270581c239b41a36d78f1e83ba1063ca9f0a39b95f207585c607a99e504ac3e63c7928e36a81a62ab81a200580a202e8dd23728dc68d590e600f812a40183722fc9de62864dd33c78e6e04b8dd29318ad626ea47e3198c8285b803e0dc4aaf4a38eb229a8e6e20795f22a184263378b162cd85723728dc649390e686a969d2a1dac60709bc129aca6229a9e026d89a9e6359a266b18dea2ab41a73c78daa83c9f0257c8a86171a0ce00f9da9068c3e64a381a604b81a23748dca3718a424574dd344da4c691f4dab916a41e00aa35d298e59229a8a626d44aaf1178aad0f6c3da7c39e9e16f9bc10f6cdaa0f685b27064dab7e585ca6f34ad790185722cd8b0e5de4a8783c85ca70342c71838989054c11e06e93dd03fca7225840e7039815203f82c51fbc45e66842c780189fa3b7a0022a18579052d4f66c140ff0548e9a039a006054857a0b181b603fa0023cda5b22d9a22e7fe88fa2078d1a2b59b066f78a72047814a36aa69503fc8fa) (ReplayFast.packedGroup 6 0x37d8d5a394415b0908919043ccb2490409f0818371010c09e02f80422a0809e02f8042153845a039c01a72b404315d80be02783b638083e60108e46392842a4a3810e469900631f8fd2943881e03280e60b98f128889e020569e6229985728fb8cde2c284dd10ad28e087ce020f991a68d5a29e658410f02f8042391809e0ed8e020f9928e469900631f8fd24a3881e0328f12888815a2ba85c5010c0be02783b638083e6116812e10a881e010815603280e63508f12469821e4018fd2439a22236382de043445b2a3895294f442b2b080be0ed881e39b80ca19582e63c49bde0709ffd0edc0be02783da35683b50f6d28e38083e6469a3568a7891d0edc5760f680be0278e02151842a1a0a37a0ed881d10acf1641943db02f809e151869a1a283da207410700a81050f6c09e02f808e36142e76c19ac61159a9d0a4d84a623851a603420b0a49eba0a482090b0c5da4e3409f0278575082c49e65e409f02f809e35682c24a383de205820a0b9809e0bce36a02f42e738f91a6401a29e824a5710b0c0be52b809d09ad6fa2be971d082ca9e18a95f1078de6a6d685027e3419b7979f821409b4d056dffe43b9f01032c93e7aea38e800409f027856603240e71fb956e7ae40cb0e7809f02780e6032885e2a540cb20780be3c5809e09a81e24cb888600f80c9039c0e60568dde27e8d72455415b0398b7227e40e7027881e02f8f1617c826a078932e032e572403409f0f695f202f809e55a80ca6f0981a6ec8532116846263f9bf6704a62a10a8a12362916e0b98809032c15a273815a19e8ac2032809e02f819a039820a13f8f4e2ad8ed20b040e7039902a40d903e5f540e7039867a2b082c22ad85e213f42c35ea902e5ee415b18c815a02f809e1a684ea032863235084a60bc89f215482c207084723b49b61154cd4227c8a0d11cc3da0708a866d89ae23608ab637c899a7498e750bcc8be18d82f21e7894245a81ae11c902a40fa2b245b89125ba96be8518551129d38e40a903e4e240cb18c80ca09a89b6056c1e209a88860c083ca24187f9032c09e18c80be350815a03280e67c39e726d889f211681c20b0a08e76d830235240cb02f809e05681b61a68d4218c84a63b480ca27c8a0e0b0c1b61ad98ae991876a3049daa029a6a20b987660e6801e0b040cb16880ca11781ba6a740cb02f85a236084a613a86320f699920328df244691661e08a622aa8e81298d71e05b891251947834099c2e05b891251c44a706d8d4218c84a627c8782283cb7a2838a7e298478306d8aee2d597221ad98ae05ba6461da946a304839a76a44a70f685a212987826a745a31689ac5129c4ea360845e66480ca37c8055056c09e0568cd679c9f961299b61335c0be027815a19e819a2b08b5613fa3d61784b573b48ce9066cd420668b56396415b4cd9332409933d027c3da02f8f163c686820279bc26f39c1a6ec9c0e7048d8237c8d26118815a3ac8e7248b957e4828db1056d52236a92ed027c68202f8f1a3c58eb20f68d8636b8dca0569f0e83f9e720278d2655fa3e9056ceb20f68cd67c09f8a0278159335ceb22ad8cd655590d6493954a2c8953d335cab640e8b36335922e482a25e36fa3fa7c14dcb4be902e4bf4daf3ac83da54892ee36a9f027e2809e83c815b37c815936acb2a2c5951a43d951d361c0be3c581e209a8682221830244c83c9352ca0e5684ceb2ad9721332cf4693b452714990b9125c4968009fda12899a121dc60621d4af33ba9175126caf2126417b122876205e4c2f3398cea3ae84492dde44e339a421071ce2e3328e35052c1c60524b6316095f128bd00628b91a52cfce9a57c4af32bc9b5606e9c0d2bcc1d60729a252abc0a64844a9f36191a90a4c29211b846a67847ef55b87ee7854a6b0269309298caf22dd4a3b88ca1e633aa2c127dcc6a41149db31aa129178c20e17849cf09a89b70808885258cc6e865487736589f502fc0be15d474748aa3351add60282045e3746993a1179cf1176c5da40c901a4e245db89b938515dc9fa35c8576455973d15dd0362cf43b71ff81e10bcc2f25379ee10bcc2f2117a56679042f3657845a67040e77c39e7211799e902fc57603983b602f86b61d18f0e2d982f21118faa2d89005175c76212243b702f8cb215d81a603985d617883b61758a9e3c882ae365866a111457703985da15d853e02f8cb21ad8e16974457717686b603980be32c93721d18f0e2d995f20f6857606a803e327474749b8a991adc0e602f8cb219f84162a88c8221d45db06983e602f8cb28c480e617685e21d18b5e2a78c8228f8e160ab83720dd868626d86b60ba878a0f2474703980be06985da17887460edcf0e2d983b61a247470698cb22a78c8238583720dd868626d82ea04445e30f98cb28c48f1e3c28a9e2a68c7e28e8e063529681176c1a602f80e61a085e217687463c88b5e207826a55481e11d1ccb23c7a3062a746e328da3cd171ce6e1718b362c38f7a5ec90225c745c717796f6))) (q (q (ReplayFast.packedGroup 6 0x3a935e2ce9779250d7aa4d98b2a5df493f7a4852a6ad49337d29ae9241deca807851e80b456f15ba2ee78943434a38d0a0d0a4d51e6c9064a489061e6901e4a6491f32b906d18cc6322b049071e6903a40b92b11e6d28a4aa90224a843e33eb83e20fa890e0ae879923fcfda98047eb1f3887e12545e317887e90e7c3e60f7a53a0e744534a3845200a80b611948f74a383e68a248df8da88f922dc8be19988c1229c93a01048877839e261c29c4d061c3c206148673f6833a8a9887223f8865061cc1606148770ef958d127cd0a024442b127842912dcb4a12d486b5b3a56e5194863445971d181d48267fa2765fc412b1818129217d45a0b49715183c60e70e48171c19ced1fbda5e69a851669447bb1c69e25105c41623747137bd9ff6115846a11b9e5a674a50a82f46e701e9271178dc9617887121b99c511edc16a57f47b37ba8fba7b4478334b80fd08dcc3e49ba34a49a82351dfc6fe7f0470f1c3a3a11dbc2d2512470f39289611b8e5aa59d8f6e5f046db24c84e51b3d19a1b48ce10d3c34e862834a012886a1b3948d1adcb5e25b43070c1a37d0b7c9ee0b746af489a5291a6c4262399ee51a5cbda53c467b09e897a19e468f1db91d119ed1fe85f46232ca862117fd1a6681434f0d3803a17f4657111844233d94e9194c64a75b463303ca67914ddcea1bb9ced14cce4a4a58532545926e14d45fb00b85f9188cb3a52245d339a85d1186e66a85d8c19185d2e240792e5183c71e70a460755d99b5180cbf23e88dfd17fc4ca21845f340793f117ad72a4079725149cb2a14942e718382e5000c4ee00045331a185310f3c7c60f345e31c387b1176d16e8d742631a18261175e31246f45c711e8ec10c9cfe20c945bb2258651168cebe3ad457311e877d15be2da35e406b163806915acc0e9959009154cb1e4c844b728d84b5153c90e665453774a856d140c95214045332d99c01149cc960508e79140d1fa31f90e913fcb362ca96f1137c91284d8f3912fcf0e27d44b73a584a6249a29d129ce9618889c510ac80210a8bc5127c8021ee8bc5126d8ee639870263e403700d8b89125c8ca3dc443b3f3843a3fd448b23fa33911cc8f61b6445b22d8ac1041ca3229d40372298ab100cc32e00c803627740330cb89de041801600c80a2119444f4a782dd10eca2a93f442b4ef87b5107e05a761873273a43fb64d90ae69943db573a2610f3cf9a56740475fc991e1c080450bcc97651f429f8088a726c6421f0979cd1081c1ce07698bd07bc1d6686419b634905266340bf235a15d027d90663c846263b404302f8042027819a17a820607b86ae908a23e36786963c69a6e17a81aa2ae81322b84207010809e06685ea3ca80be081829e3c0a42a087881d0a7c206010809e06685ea3ca861e90a956a087c5d626b420706694ae02f419b010809e02f82060a7997e12d8ce633e905a087819a0e8421f1878e5608785650a7c04202786020e880be4168207010809e18780b6081a41e90a89ae1d884962074207010809e187916e010809e18583e29788ce633e8989066d09e3918af210a417b3eba5ed052d28e205409f01080be027817a05280aa06686ae556a23e907868a151881e57c820612f89ae12387624f1419b052817a0278042908a23e3658d9e57c8526055a35e8e4a13e78f414b05e809e02f814a0668f1a126829d052c14a0a7c09e39b41e3339849d066c19a0b041a340b9359066c696052417b01083e205e85ee4a3819a02a8c99066c17a02780be15d8f1a1268e6d05ec0420f8809e39b857e05280aa4a385762cf8ea6055844e3398d9a205900617f8c7e32183a204f83fa01e804a93c829e310a561032d3664e0409f01080be032857602786863c586822b082f257c881e05e8c2e0f6417b07881a208183ce14084926f38ad616ea23e1d8819904ac26a5c4409f15d80ca01080be10784723cc8b66027812a0e8a37a10e412b356812a3988dfa86a409f10780ca01080be0f8928e15d84723cc8e4638f91a64018c6a321845a0e8853657c881e0278179116c04202f857639180ca4a383e238f91a62b49005107c5764a380420f880be3a9848a116881617f83a2107801601e844e8a3849f33c8e61116cce6356844e0e8802a116448b15d80be01083e2032928e3918e3e20591a617f90062b483a111ccd923c49539081c20679c43cf12f93c6128848e2b58b763d382076ec85be77f40cb01080be36580ca3c08efe086a422181905a0e840cb0108d9602f80ca17b83ce11284720818b4e1b8447336585ee11280c290b8fae3a2900a31a8c7e3218ae60838371081c0be01085ee1a3855a1ab8df655aa28212240cb010887602f8df60e88d5a08180ca3658eae908a269081c87608183a109ac26a2c78afe5bd420b4079701032cd960f88eaa186404302f804215d8f020828efa032881d082c20a41680bd082c0be01085763c08efa082881d06cc1b210643b72e58fd20b990090b1d28e0f982c50b9cffe15a4207) (ReplayFast.packedGroup 6 0x1e888d221e8576254961218f8036275a17a46b916a5eb81ae3a5a5f68a7815e55e418f15d822620494fe59387a2234873a1e6887a08996160ce8ab618f80364e2818e15d85c6402814a2e38cae8e78bf2533937e10545c71b88f821ffa099063c99e585863e21e964e00d938a08987a2234818e85e97b1063d7d6377964e1e68e962d6a29e2498c063198a462bb818e17197c62a99412255a139171c79a1718601267d61618f887a59380364e288d232f83c664a89d64ec94125ec916a31581ae456815e5f58dde46d8e96267912d0c7c35a0c7483720482251fdc5f60884683930900510ad6522a843a70898a850d0cf5e9108f410c9cd1a35f847a36d41bb33691ea06e9b0d065e0127b285aa7d541870c984d905fcdce80e85126c6413b1e681860cba39e32b80ee0f08d0a065836e0d08bf60ae83a605f813a2158836089879a06183c232b832e0db83420e98d0a8e7817e2da868104ecb6a1e685c604e8a4a10a82261a0c5f66a98211183e2fe57c442b32b845a1838417105842905fc79a06183c232b832e0db83420e982ba2fd8d0a171a39e03b8196283a24a105868205f813a292842a183d4ce27b417f215813e20d8a9503bc32e0f08d0a1e68b6632c95c203b85c605f8a3e04f8856212a5b903bc3c22d987f608880ee0cb83c2570879a1838b661fd822201da1b6064a2d24a98a2a2a3931d1fdc5f61fd8f0244d82251fdc5f61a089a629f83c20cb95c29628b01003ca9e00344eb13a87f523cc4ea23c486713a8865078c4ea07843070c18ac1105c4ea10544ab12a8ac11c3c70e2b04adb8c08ac114cc5322b0431313a831128ec4ea28e4ad75458ac12b4d4c22b042630988ac12a3c4ea2a34abb13a9a29104c4ea10444db13a84d908ac4ea08a46871a18ac12adc4ea91b4aab99e8ac12a7c4ea8ef4a9713a8e112a1e5862b04a838248ac129fc4ea3854a7797a8ac109cc2722b04a635328ac1131c4c62b04a5b3938ac128be56a2b04a2b13aa149289c4ea9534a139378ac1216c4ea2164a0f8668ac11acc6b22b04a0313aa1c927ec4ea4c0455b1568ac1155c5562b0453f14f8ac1133c4ce2b045431508ac11a2c4ea1a244d713a84d527cce3e2b0467f19f8ac127bc4ea39844e313a84e1277ce462b0440b1028ac1132c4ca2b049d72258ab1233c3c242340372338035253c8ca3338a01237e4161e548bb1648215023c08e77d9e0a1bc9df921be22656947f728e88dd061d28e061449f4a3849d19ed28e19e42f34a382f11f9d28e28b44674a384651f5d28e50c42634a382611ead28e98247a74a390951cad28e49146874a39d690c8d28e0c8460f4a3894d17fd28e45745cf4a3a22103ed28e03e41834a38181172d28e8c645c74a3a4d5024d28e02445c34a38a5916dd28e46945734a390e5159d28e85f404b4a38049151ccd21caa2c633144231249ced078c1e28bc434f10894c65b0434b1e987da5a440a74a380a6338919a4928cee34086ce069879a21385fd0b5c7aa1e987ca1f593c9029d28e1e686ce338919a08f924a3f782d60a18cae02c833a2158bf68d18d0233d8cee3028c0208ba1f2398a5160d28566213813a0d3924e2d480a63be8a250d2ccae151868621b83720e683c90b5c2d633840b34a38c0202c834a86880490b5c2d61ca4537228889654b420308085361c68e5d14ddda21cc9ced083c20e2e98535083dc3670e86ea70a42031839c4507dc7e639f952907ac1ea61198aa1c1989507ac1ea35b985507ac6ea1c798a5047df5e77e870271f40973b68d7670786ea1bb89cd023c08e7df86ea7da408f1c787067d740531a18ac20148bc63c69e4a047808d014da9a02586862b08052794853a790883222e40977918096792820e73b409707a808f6eb81f673b40533c6808e7929bae73b811e0259e5601485ce79185ca77786861a098463858ac26a68202790853a7948a8e1fd802a214844a32c81e1080ce1620c84d638481362b6411f1a18ac277e805216f9e563c08bc5014c05273b40971a18ac21a08f028e09e526a6853a07a9e4220c9e45014c6862b081b63ac82026a6995a047805215c80963c28f0289f9e4e7949dde2758d1a17140973ac9e562ad8096443908915cda9a0479dfa2f18f163c09e4e7958ab62778ec907ac68615c81ea73b457316d85c277e41eb6a6811e080995a1a18ac206d81ea0258ab67958f0a3c09e4e2f189d689f857277741eb080995a1a18ac2420908a482916607a9dfa2f18f163c089ed07ac8be1a0868607a86863c28f0289f9e4e7948ee277745c317085ce777a27e79549ef7938eca79549df48d908602549cf71284f668c49c71d3899a13e85122e849b75519d5526bc70a768499b3869ad9262c9d215c497725d874d250c942262a04e1c2a0c5262c9421c886ee81e497725d86f280e9b7a13d9fb925ddfce6c984f67d9496f2ff918d250dcda72986f272f40eb9678f6d032c0ea25080ca2c18b165e440cb03280eb03a896e2c48b1a4d8496f)) (q (ReplayFast.packedGroup 6 0x1c08ee5154c6461544a2b30f8f81107c41e9229c45275d2028f249ab65699161cc99d1269d64e0f28201253c23207a4817768881675c42a709d85c20a983211fccf4688046837fc9f4216c9eb5032c956032462f41d800518ac62a7199e821c89e4918ac62a735871e72e462b1c6873282c40cb032857627789f2064c79a3a685b620a8ea691e9005032c57627789f2013964e0328efe25381922679951064c62e15d80ca3bf894e06489f2277879a16d8681064c5763bf819207f855e1fc862918bc62e0f1862e15d80ca3bf89de27c8192103c79a16d900605587ea103857118bc0ca253862e8678576930a55918ac62a1fe462f25385760328efe27789f2013879a593862e16d9006930a1ce0c09951267c79a16d959918bc94e15d80ca3bf89de27c804e1e6964e19685b64018802873995118ac62a18b494f157804e15d80ca2538ea61ff494f0d68f12759881d249c0762a482f692640cb0328576249855e3a68f31249cefa27c855e20dc8d2896450309e880d032d64e01380ca06885020d69cfd140c04e032964e14081a101ac12201a45030d68501208c7621fe47f307e83c9198dfa28b39fb5191c64679e870a78c46471cc870281745537279c5e1c19ccd068c1a27a09e361c29c65068c1a281b8702735450375f870677444ff27782c31e68149068c7061cc9ca1064c576277879a1f540cb1578af6191819206884fe0b08956140977a0328b0e27c88d25d645031258af61fc42c306884fe06482c24d844ff06884fe064864615485022ce88224a9902e19848232c58b362bd855e03289265d4450315481a206486462bd855e188850206482c34a982c1188c6224a988224d48b124d148232cc8b0a4db46234d78b0a4d045532bd87f206884fe00d819219185522088b4618892d5154c1a213f80364a988c9140c92603241a31578af6191857624984fe00d81922bd81a21408b222c194761fc9765140c19213f81a20e2934e2be819e4da41a32ca8b1e06844ff06484fe2539e762ca855113fc64606485764a989f22bd855e5c4932623484fd064c83614081922559711064c8361408af615780360649486255d2a615d450315d86462bd855e27c88d21578af620d895600d819251d8afa14085b9255c94e09a850215d494f15d86462bd855e249c9f2234c79a3cc85ce3f495ad20dc6462bd855e06488362bf88d2249894e1408269253c9aa17a492700d890b40e9001234cb1e2c98afe2bd88d200d947a9449499234cb1e2c98af693da5125bf48371578af606485764a9883651688cb40b949120dc5764a980365c6901e5c5482b16da1c5208c8222ce8b3651e48234b48b324b747eb0b883c9064c19289246635ee8b164e446473a6857518fd4d64ba803608883c250645c7157821916ed49600d971d125d48600d97110e2d2da00d93310dee19e200418f6429955041df7682d85126cf403700d903a12581060de964e063962250587ea19195710a2db866eb87026fa418f06382aa0de8812089803640e8496041832a232964e21e962215d838a39b828a502438b40e879a0f180fa17d93ae14c86ba5dd97a20e28baa5ef824e93091f9125c65a063428b1f287d255c410740b80370a2810640880365af8ea6377428b04194da0419022585964e0de88ca041902218f887a0ca87d2502938a17d828a19195650a2d64e0de810640887d21e6887a125894e504828a0f185ba03e95c9041c37a041940e171887a12580365ae85763a98835041c82217180365ae837a0ca88ca1e6887a0aa866203e97c224288d218f97d616e8f823f3892620a8576584881217d93ae8059ff65db87627b385b280f8e9614c97ae0419795249c79a00d96ba0aa866203e97c218f97d6328837a3f38f8216e890a2e088220ca881232f887a454914a317925e3fd857617d85326c68a5e5e5462b1d88629242c8d220dc83658448d31e680365ae82aa19880fa208837a23285ba3e0890a76f46634e188d21989561234c87a0de88ca0ca85c64e1940a58480365ae8c5205b8bde5eb4823171837a0ca88ca21e882258488d20f1940a4e148d320896120de85c621e940e12588371919561208c0365ae865b3a9857518fc8360de45c759387ca55845bb3d7a4421b8418f00d818e00d902e122d03a5b0441740e96ed0dec4160de902e40e96ee105c036105903a40b866a5b0441700d866a063c42e5af4037105818e40e803611695d1105c036116964e0a688d21ce837e21e86a20ca907243290ce453910a209a1423f28f929778575063c036116818e0ded6ea40896e5063d64e29b964e45197d500dc57600d815f254822500dc87a063903a59387a240b803657c863e85e97bd00dc5762ad803621e818e40e88d25938e964018c0644b815e97d81ae45a85ba2ac863e538403721e818e40e964e234841627593b245a917231381ae413a5f639b903e00d882232d82260de97b612296190dec952057837a46e95f5105c65a39b418f06382265939022) (ReplayFast.packedGroup 6 0x614814e8f0406b018801a03281320218062000801a15d89de03281fe013879a05287aa917835a7389d02694806a74240871578002013801a0d69ce5018c576013855e0188f12207808656d81ce03285760188efa07f801a0d69d1257c408715d806200689f21578efa3c481ed018c04e0008062006835a740407f16da29d018cda6006804e157807e02182f60184087203807f369804e1578057539881d008d4e62b391d1000c0220138056369855e0008063474881d008c0aa00680ca00882da0bf8062110a41611287721d88d9e7f9a361018c0aa00680220bf82da01885761e680c21ff877210f9fe63d68685008c79a15d89de02a8822052400308380aa00680760bda46a02a801a0bd8076083805615d8eb207f964e09284860218706040802235f807e6ca9ada37c800242a89c26839a1d01fcd7e1218d2652990e243790f288991ca2008db61ce89c201f9a0e6fc40237b79e960089abd021c05609280aa006820e018857627792a63ac81fe1e687aa0219eae6b49f3a008c12200894a5021c4860bd807634980860ffa3ca6db9afa48c89c2000408735f90de43ca226472808636d89c22009a0e1ce807e709424b018805634981fe157964e04082b61c19f5a6c6a03e0929ecd0adcd267ac9fd26bf9f3e092c46221b90de8f2420f040881e02a8056369801a15d804e1578f322d68b6a055880e1ff82f60bf868d040c06215d89de1e687a9031dd321c19d4d02ac55e0138056018964e2e4848620740238a68021018c81e15d87f200692a6571835e0158da603281fe013855e12184620189ebe53991d27a49aba04582f601d81221fe82be249810266081b6508406304c820e8b8405700680ca013855e01580c601880aa0d781320838c76672847e66a420f874a42104cc11609940ab593813202a8706812989e09982fe20340ab62da0368f784820999a120be880d018c056031857603281fe157964e02a80621c19fb680d820e8458efe847858e252420f01580c602a964e01887066dd855e80d81fe7ed85762778eb21e681da8f087aa847406302a8056031857627781fe157879a81d9b227f29f6234e8062048a122437a1ea00887aa81c41331ba871e81d40ab01580c600685764a981fe157964e57180aa04c86ea6c8a0667f29f6208381220ff8efe437843281c41337faa09e6cf9f760ff812204c90de82aa1ea3bf802282e420f81a9b2281981327f240ab01580c602a8019045cbba3e040ab0d7857627780ca1e6811602a84421d88149045cbf209940ab15d89de3df80aa02d85764a995c60328cf63d284461d8a55a15d92a603281fe15785c60459a5618f835a5074117287a0266c4a01a04599a9031c57627789f2032879a3be8d921a18d921e684461ca90c23d29005015c056031881e07385763be8af600689f2013855e593845611f820e07b9655083caf620d41cf15d8efa2bd801a27789f2013855e59381ce2e481ef234a2f21ff880e0558d8e0bf8de1073e32256640c7015801a15d92a607f855e59380c67f29b127d487061baa0367fa95c68068d3e2998806157804e07340c7015801a15d92a6013855e59380c67b69aca1c186ea7cd9eee5719f1e04c81cf9a791d1031c056006857627792a63ac81fe593845603181da04c81ce160866e44a9122878a1ea27541cf7d8870619841330768a6618b83fd001e20e00140c711581fe6bc858207b405715d81fe15781320159b120319ac904cc57603281fe1578f123be81ce0839ea204c9f29083c45620741cf7b09f4e80a85b257c405715d8eb207f855e073a0267b19f523bf812280c85b23608df201584b9073c57607f81ce031c45603181ef0328949073c57603281fe7c99ea63bf9f3204cc58e57c40c7160859a7ea8efe7ec40672728d22019404b41e90da2ca8b065e9401b00682c215d89de03281fe013855e874a1ce3e0a3260ef958259388023bd8d7604784462d88ff1006c57600682c28808f46277a1ce956401b15d82c23e089de873845a3d792a6032855e387887a0838352215801a01280c604c803607382d221793ee5b495ee5d38c9610e41cf00d964e5cf93ea5b3886a1f78c360a3a15904cc0462428dba51b404b0f2a2023d1821a2b79005011d46652d94b1006c04e15d82c23e089de873820e0d488568808f46874835e157879a593996e0f1824a006897a26c804a04c8a4611380460e2861600d82d24ce404707b81ba01181cb07381c2633401b15d820e0b08f82277a1ce0d4885687492a627c879a8af801a17f82b506ec1ca06e41ef12681df47a81de07b420f0b085763e089de873845a4a980ca1e6a39a083867a15aa1f9083c04e593880e083440f0e286222c78afe4d142c3013964e654841e0b083be20342c3013964e10785761e690c21a189de27c87aa15799524a980ca22185520b0876628f830a0f181561038d8a3cc4a3f593880e654455324588c215448871e6857627789f216d87aa8a74647221864672187067244647)))) (q (q (q (ReplayFast.packedGroup 6 0x9e891d13bc4ee1c886ee7f544ef72486f272144d71d389762e884fa379899912ec4ba6cb86ee6d244bb1c8870a6c744b380e9c8e1c29fcd11ad6529a0964e12784b235484fa3b39b6a6de882e01b87226d9874e161a6aa63883fe6b3846a03782566dc43ff1d583fd12ce68212796525939af63739a361c287226b6874e20ba6aa09583fe1d58129127d64e13d852a12744af1cc9de9128c51a13b873268d449f7ee849e720835a141449f5949fa61c8870a7de9f669aa999a09583fe7eb873a1d58d1e7aa917a35f847a889a41107ec1fa1d642c70b19005120cf8212c996d11dc36210743f31a282164ca418720c883a2118185014c2161a283f201443e70f987161bc9fc50f9c77e7f643df0f783e613c43b35288f2508ec08e4f040b302c823a44f40b33f6890244f80b20ec44730b49471085c12619f80423a68215112c9220104437040889210ad4725d382d25d043d31db96c10eecc6631a88b20c9434b31f8e9215c432715c8ac616d90050c7c8822279281085e5e6066d64e057c896120415305487ca1f487a254341530d2952a1eb9505050cc0e0c7a14d049c15e19f410711d84a265240ff0ee8472006405b2f181061d3849e016819a4dd80fe6b7850e6cc40ff144853a7db405b12780fe1d38bc601681261449e9a99f8ce675081526f241276b09ade593a682962a67e8d39b4a6908ce633b8016007870a347844a7509b1e45e85ee68886de87a9b462048125016c49e03f805a2518d1a2f183d235f809a08584c210d873a0509ade1438dee16a84ae6cc9b365938a0212e9b1d050c49e03f847a27481423b7832503fc74e2f1842a144853a7dc80fe7db442b1d38bc66ce9ade03f850e10a44c344191ca43e917e27494d23888325127c74e2f19f7a6d0850a8229376066849e9a1a0c512ec6a61aa9239127c50a82280fe828964e3d7a58a99fa34e72f89423398cee005801e34786de0ff917a204873a889a1ea10d9ef21129d4217b9c06049a0c1050c9d2481920e45f906a534814229a449b33b9191120c8a222242f71789c950a4c4820a4852214b983d0bac63a4ae42db2ab856504fc2aa0b6a2bd048ce0e3c9411b2e38b9a94c40ff5948555002d26e00240f75a587c64fc400b03fa6aa03f80f62708b962e68c620bd964e8b58002036800a29886de04682ea048813d0bdcc6231e80f60dd40ff2fa8bfa288825603f42eb5fe98121c2980904fd82a62e870a628411b62c98261c2989903fc3de2fa8bfa2888a1a3538c6231e80f60dd800203685763c18dc64d240f72fe8bea020a5b62e68b8e020828627083de31e8c722e58c620bd82ea962a2d6399841a0dc80f63398d16036845a046813e95280fe1269aee418878d03fd8b260480fe62e449b5938b8e573834e1e89831048c1221e044831208291121c35a4c7448360185165ff447f6a19a521c19a6102ac0aa205446796996bd115c7b650a817252540f703d85c1072c1ca42892e510ae08a1449b31039ca7e0398429113c0820da44431d0873d10fe58a9a092f5103ca7e214840d10ec43a6dd8fbe6cf443b3ee8fc510cce0235689ed103ca7e2a58e3213543ff8d3a67e007a279039c0e62a343e31d290110edc12e2a3415b0daa58a056438f19a8ef50e1cfa249286010d7c32e6a042f328c8afe2358176023838e0e18be22af42db2908b8e30ea3523ec8fa60bc85ce28542c324d804103acb9e03a42bf40e95350aee5a20e842b70f0849d092c3e21e9420f23c80d9081c75e8b241ff0f193ad07dcfa20ed41ef05d931645641df31a8eed076c79a0cb96428b48465072c1b60728c8d073c11206a92ce03598e9072d0a252741bb3d18f7d035c0d64c141336a19dd20769d6d009c1ba009813207298f506ec1ba07741c722b86ce1b29199017c0ca017415b05687ee148954d056c7ee756852e739412737c8126130413304c8cda00940df4739106472910241a8d7e0268d22274851e36d865e037414f7b2a02e24181422624133336820504ac4fa24f89326b99af222e98c9040d6d25b382d251340cb17981f5030c1c6001c00648740ab46699520d680c202a80c246699520d69d0d030d19a654835a1c786ea76140ab1bc9ce9023c1ae47790d24588a562f59255021c6923f0401b0ae8159000c57613f8002518801901ae03e7d685b27b340677ab859a7ef404f1dd96e1006c00200680ca013855e01580631dd8655006c5763be8f1200089de4a989f203281fe013855e1e6964e16d8156052807e401a33231a8c7e3d5990215c8e92952937a25986d61dea3da173801e362862a69b899257c881e2f48c460f1840e04a864a1f28681000c57627789f21e6806216d80023be8d9215c9005000c04e07f80ca15d8002021806a27789f2006964e267808e57c858e78e9e561bc9e8d006c04e15d8002021801a27792a61e68efe1ea95c60d69a5273f9d020199cf901ac06a0218062000801a15d8eb207f804e1e68b96002898e5f897fe1a181d23658d92) (ReplayFast.packedGroup 6 0x16785967c68ffe7ce41eb03980aa064812e01595f23e082ae15081ea715817a0618232624981e165985d08ccf8202a80da0008542593918e11d850d07ac19204b82ae02a80da59388020a8a5de25b8551064d8da17687fd015c0aa03980da000854208c80de06e8c6a01581ea00e98da3c985da06441eb8f8a626402405702a80e608c80de06e8c6a0368002150804a3c998da00e891a8f8900a1dd8055037c13603741bb0ab86da3228fd21ac40e73a980e5061d5ce00d8f41039c7fe039411b3e0a322203a25a1ff996e0aa89e659f40e702a8002150a2fe02a80da01240ab08980aa089883203984d229f8226212884634d40e704680e69a0879a089883219a9a0685b885a3ea8fa23838d123518022207411b08980e613d8575039c22602ac1ea036811a02a856232c80e615f96522a88c722ae81861838575046c0aa147884657040ab20e837a59380aa14781b902ac37a07a80da10c851e0d9851604680aa061c0da21285760858185145c51e20c81ea0de85164dda14e68145170d981ea0368aba10c884a20c85150dec1ea036a58a0de451715d9a068bf85150dec1ea036a6aa147883219a837a681451f07a80da21288321479a062ff836206141eb19a87fe116857625481e9068c79a052857503ec0fa068451f2548575144d64e24588c24c686d234c43b31e683b113fc15258994ee1f09649099cbee2fe826513ec3f215e412304888f9135ca3a52b8059130c5f615d408759387fa9658085031c0c6738445f0279b7e1179b8112ed9721c09c76124990d091ccc247791e24678dc212c8246260a30a576817651544b35b2945e4f98d2a57844af5ca971a5d089825c144a34bc82e9127ce4205243ff49f88924a640ab9a0964e3dd80aa0ff409b9a0964e12e80aa9a0964e1d3809a375448f12387221c79c4d123c7ba724424709193e111cc4725d041bb06e848e71186ee761448f1bc872270d43ff0ff848e14a89b669886f26a1448f7609dd61bc9d9d11fe42265f8211001c00683143ff75b93a2755439712884ad021c8c202143571179f3507ad64e212883a29f995207a918d0c5c47e0759932649870665142c70e58dd601b820d041d966123810509fc64e7d09ff216f9bd9091d07a4659719090cad62b48caa501a40d063ccb25708c820cea181053cf5e910834103ec18e0759b2e69387026ac40af0aa8b8e09e8cae65b8c3e03e8de209f831602b93a504ad46e4079465037c24613940076d29f7e001a0a5026c72214e406f1ce96529aa87520ff806e037812a1449f4a24f9f52662847a026412b6ae85a26c49b0a633809b02684c267c40df14a812901bd652053849e3af851e6bd9b726da98e26b3858601b80dd083cdd6593820e12c849e3b3420f375820e14484fa090420f373870a26641970838975053db1680799ae065814d090dafe6c6870a68e420f271805a13586f214a817d06edd7226b9c3902ac83a083400737b8005012c04a000845a0d580aa0b2824235181ba87382c60ab8d35090c242159804902ac242012835a59385c602a424301283660d5845a1b4a54a08c8f560008576970a1aa32282ae178406b08f882e8f89009012c5ee59385aa15d9952000845a064850a3a9804a01aa1aa3c282ca13f86ba1b8406b012964e16a857665481923a9845a0008c6a3f59902185803a13980660b285f626940672f38341012d64e16a857665481923a995f23eb845a14285ee00085e631a8c7e3f59902185802e00e824290784e61e58ffe019806a17d8f1e26989ba18a89f62f3804917bd64e16a857665485ee3da845a14281923a995f21798fd6640881e00b803a1f6a41e1399ef67df871216c8f0a83245e715d8ea6116800286a8f0a3c18e860b2a25291f8362283813304c8e6d064c45a00086d62468cee3408f563d4803a06485e517bcb9e59385aa15d99521a780021e6887a11685f25d395ce5b48fce17b946e0ca862e31a8c7e3f48fd664086d6173801e3a9970299395f22a888e28fb88263088c1918bd6d251b832a5d38fce5938576654869e21e8622970a1aa57c88b63a588265c9915205d88aa88d46231b58f5297745ef116964e16a8576654800218585ed17cc45a59385aa15d995200d850617c86173f499021b5802e3a99a6e905918517cd64e16a8036141845a15d995200085ef49d95821b5891a3408f5200e85e71399006178cf0a0b245ab16a85c7351a1ce8c895ea15d45ab351800211685763e2a1ce3e0a32232b90063a6a2520b2400734b8a720018e29163d64e157c55e6544567593855f0d680a914ecdce05f849e3684067019858e1609f390d0c34200d95cd14bd3ee17c93e9148d3ea00d9399147cb2e6d984fa6b941c36ac81c26ee451b1c7871a69381c26e242030d88201081c20686745172ff8185063c18e64299be1cc9911143e1ae0b2450b253964d12ec94212e852a13bc4ee3e144bb12e9a3d141d00240e94b513fccae89444f71e68832681814a2fc849a3e044f3)) (q (ReplayFast.packedGroup 6 0x71f9cb66909cbe6e1858a4154097016964e0ba84a24f693ce4ed94021a881726f5406f593907a1258c920918036232406b016804a015a68201a825601b80960d682c6200406f01a806e012965265b8256016a6820158f760bb820e0b189fa11a834205f406f012806a1e683be665806e020836602c822501bc04a095805a9a08056375820e01b8a01025c05a0158f7501ac05a012809a2ad805a012a682015964e2ae8196012806a104405b0128556089866a1ff80960128556027805a0f18311016c04a1558256015838e016409f9a38049025c04a0fc8555012c04a59387fe3eb880e025a69e0c080aa930900a1d4841d025c04a02580d61ff8576203854e05385f639b964e027811a3c28f1e9488752031835a03e40c7012809603587fe15d809e3c2a5221d48f1e046865a20380d2153814e17d8e6e57c964e0c580c67cb85b2846409f01287fe196880e034854e053881e0278106120804a203881e1ff854e053865a034809e0418f8230f879a02b849a87380e5041da120d59e89039c04a02580d61ff865a15d880e034809e153881e17d8fae593a1aa4028e961d4803e018845e6fb87026ed40d30aa8fae099817a7f98c6a32182fe0c2836d027c04a02580d61ff866a15d880e153814e20785f619695f2015879a034847a118809e65aa4da06a8f820e9813d034c04a1ff880e153814e207964e034849266184823e084ba32b8bcd034c04a02580d61ff8576203854e05385f639b881e3eb879a77b98366a2994a3e080d207580ae65b86061b189e21fa409f11e846202785ae65340d702580020159125031c056031964d025c226012806719a87fd018d2ce072902e1158389012c0960648576025806601580020b2845a049804a20780d604180e6195806223aa52212f9009039c0e616340d703980d69108096015800201982ca012812611683a6142879a04485fa06e8f2204287e68e989d9042c096039804a116850a000964e3398cee35a898626f86de04299520a8811d06ec09601980e6116850a01580020b2812601280d604485fa91083a632c964e3a38f0e4aba5ba648929e02889960a88cee1b79952047c2fa3788152144411332c845a000879a3108b5e12a92ae3c889f6382897227a856a16d8c11035c0960398002019804a116850a32c879a03581122d784aa4ab8f2238289725fa8a0616d8aad035c056025800201982ca017881e012812604181ba04780d62d78f2227d958290b40d72078e6e03485de035411f02580e60128002207a52659399ca67489aa8698fe607a974d019c0e6593855e07d80e6025845a1428576000828a3eb8ea608080663f49902952802e0ac89a6012881e4de811e9488f2201881060b785f9047cfae3ff88dd019c09615d845a07d828a0808ea63eb8002015a1aa4028e9601881aa0b28f0a3c3881e04780e639b881e59389a618a8066070851a0b6e0be1189ef5080c0e65938366080428b1888c6a0a241f7025804a025845a15d80e6000964e08c81f6654a12e093835a05488d907dc32e00681f60ef83620a29c5669b890e3eb94b90a2c79a1b5891a33b8cf63408f5617fa2f907dc01a1e683ae0ea86d62468cee33d8d0217fa61d07ad64e025881e1f2845a039824e0d683ae23640e70258192039410704181e9064c00201584c20b240e703981921208a2a0c6419303980960128002116848215d8f8208c8b8e30f8cae1268bce180a1ce977856a1e440e7025804a000805e03985768748f8220782321ad811206e81ea07d8445039c19235795c6025805e012879a0a28576052a1d23e083f6207a24657c8bb22ef85b60b6844607a86ae03942db243930e06e428b025804a000823215d4193025805e01280020648576874881e07a81ba07d844608cc2168bf41f7196997e71541bb0f281b907ad96607a905e65641eb124999d06edd9a1089935064c096012a1d23e0881e064a436196a421064c11230ea492047c35a32e40e7015964e047828a16b8ff1025c0e6015964e4499c1e06e80968cc819106ec0560398485064c56e12383961c889cd039c22603980562f1964e19a8151039c5765938f022ada1aa207815201440db1e2917644d40ab1e6880e3e0830e0c08b8e4648cae489a39a3d182d9028c0a250f4087426858a19c405702a845a15d80aa00080562e3854232b80da0398086064850e3f481ba0d6854a20341bb0218056039819204d8cae140836d021c0e602a854200080da0128f2663681360158cae2e381ba02a854200080da0128f2674a805632b8b8e03982ae07d82e60ec81ea357996e08c8dfe2fda52e98b808508cc0aa15080da0d6964e1af80e602a95f20d682ae0008542036804a3c9805632b8b8e0b99d2a5939a721679b9a6e586ea6e341eb02a80da163405702a80da5938f82015855e1ff81ea039819204b802a3e0805657c8fae71581860de82321d8a416404423308c9bc616685927098ffe708437b3e080aa036854259386460d69d6d08cc5a6) (ReplayFast.packedGroup 6 0x5114037000836a0dc8c623e5403300083de3cb8f261738b6d009c82a138400f000800d007d2525dc401b00084f9004c00201040073628571000c57601280069a28001001c04a01680561e68006004832e0068f2635383ba100836d006c006004832e137992e0078d0a48f805a00682223c1804e49c881d007c006004801a64b805a5938e6e0138025006c06a00180120cb84de64b845a012805a9428f363c98e96006a2d6007401b006891a86481f2987401f012806a0018012007805a9428f368f180321e6992e01e832e1378f263a3845257c845a015964e013881e054808a68b8fba00d403332ba32604e827a86e803100dc34e950897d007c00601a801264b832e137845a012805a32c8a8659e80ee02086d20078f8207690c200da50a0288e9e0ec4037001801264b804e03b803639b404f001801264b87fd00dc05a593802705483f9007c01203b8e6e001967a32c992e01686b609e88023bd80320fe401301a800600d801232b801e4dc86b60098062073800601280561e682323a68d4e01387e5018c01232b806a0079372001805a1e68ad2063a1b60608241009ccae116879a09e80ae9308602977401f004806a116804a016801e256996e0098f363c9860e08c8af639a8e96018897a49aa1b9018c036018886a021406300da3ee32584b212b8982082402701a8006012a50a013806e2fc90063c187f60098e6d007c01232b8006012801e353804e22c8062376406f004804a32b806288b800601388b235380368fb879a8d18cca0fd900617f8f0609a8ac9018c04a30e9f99007c0060168f363c982323a5801e39b91ee01899ba50789fe6e7401f01a805a3c98e9639a860e00d80120018eb201281b696ca22e0079dca358a1ce068806e771408716e852251996fa2e196cd01bc05a0159d3e75880861609b9e74892b60cda3fd007c04a88b803612b8fe6771401301a8036001845a012805a3e081860048ce63598d4e207860e08c865239ba5b214ca3ee007806e11fa10e11b9f2101be3ee43f93aa4d5895e082401f0a7a039004c06a00d90fe0618f82001804a0fb80561e6964e21e8012942801e3c183ba01387e601b88b286aa3ee28283263bd8c825778735013c04a100a4c1007c05a1fd8131004c06a0688f82116805a012879a3c982321ea89161d4804e20786e610640070128012353879a06880060f183be39b814e00d8026055806e15c8ffa36382e2007406f012a50a401a1aa1ff8095009c04a942805a3c18e9a3a581aa009401f0128d4e942805a1e68572873a4b6364806e00784fe21096c5025cbf2050406f6749ff60749b49001c06a012801235381a20d6845a016964e00195f21968e9a24487fa3bd8f2e00d80d243f95ce14b8f829284007012801235381a294283620d6805a1e6857e0018602025a1ce87483f640185fe3c1806e39b83c24708219025c3620d68006012926e2f4403700d8505022c05a01580737bd9ff61609f7d01bc04a01681b61d68025001c57e012801235381a2942835a01680565938f8200181b60f2875a71580261fe8ef63c1827e43f95ce928852d001cf82012801235381a20168e6e0f0818600181fa3cb8e9606c4007012a50a01a8eb20168056086a28e038880e0178005004c35a01a845a016804a5938f363c98af639a860e08c8e960048b9e3e0808a28280720258e6e96c8b660f0a22a1b1806e061861a257821e14840970d681b602583c901cc05a012879a07e814a1028072207861e2039271025cf82116805a015964e71588023bd809602684ee7d096e23d9409b05c864e06f843a5c940973e0805a6f69c0a19395cd022c05a0f183be39b91ee018814e6f9864a20740130168f2601a8e963a382321838e6a3cd83620d4835a116804a02590fe2e386020358c8a03980122f2856a022401301a805a3cd8f2639a860e08c8e96025845a004835a0d88e8e43f80d656081021808af614b80aa0f24013012835a0d8805a3cd806a3c98e6a18382323a5809643f83522e38e8e0358c8a039860240280b21168eb2015964e031852e3bd9a2e03483c256281fa0e6808a206809a0278b6e09682522518d22294896a462907e03e81720589286059801103eda22701a1ee6f2408b2e3808a2ec8a7a30489e23e340e72f48a7a93a40d7012879a3f4857293ba535034c0c60d8835a180804a0f2a5de2d98fd293ba4e9031c3620d6860201283be2f2a4429778d6687340b301a805a3cd8f2639a860e08c8e9602590fe0d8804a08d880d02ae5b22d984ae8fb8ca604a832a34a8861025c03614183be203803614183c239b864e0ef845a016964e02a809640e902e5ef94165bb81721f388c66f681fa7f7409700d85060f08e6e19383be016804a015887a02c8d6294681a209288be07e8ef684980966f69fc27d0916a16b81728dd913a0f396a902cc64e00d85060ef835a01687b2475940e5eb81e617740ab0168f821ae87b25f0409f01680567dc9fe21629bf9026c05a0159c8a))) (q (q (ReplayFast.packedGroup 6 0x109fde00b801215d964e226879a254890257c850601797d65af801e17297b205d93c26f690ce4c490be0f180860b39411007c01215d964e226879a00b805a25495f206381da07380427f78902141805e5f5887e2258eb2031801e5e680be4a99b020309fed007c0c622688960078e6e0f1826250481ee5ec405f0ce889a225903a03c97a20bc97be1728262065405b004964e21f889a10596e9012c012593887e2268049010c012593887e2268042012c66a0af96ed010c57600b80125938896202830a0bb83c60ef8e6e012919232b8a62010404b15d802e004964e225879a3e0805a0538b5e4a9804a88a80f9016c506004887e2268576016903a19d83d25e894f25bb8952588405b21f889a3ac97d65e697c603a801e172816d00bc05a593805e00b806d017c08a199402f016801215d964e21f889a225818e1d4805e75486fa1bd86fe70c9ce675b84028b580a604d802e016860a19aa47d017c05a1d4801259381da20380760178482027407715d8012593889617d805a21f889a044802f0af802e5bb406f19a8139017c0aa1d49cf61c99c41016c1ce063805a1ff9d55016c05a49b801215d964e21f88963ac81ce17d855a04487fe6999d9e76490b674d405b016964d00ac5761ea8f25005c15a593802a00d807a005807605f813a04f8142132823e3188cae0a182fa8f882a500dc016072880d00cc9de00c401700d880e00540370058136022807a09b82760bf803600a860a18488f602e90162ff8de21ff403704d807a09b827600a88f602e805e01b833a00d82061da81a501bc146341a47d00bc1b2050401704d802a005807a00b884e048405f06883b603e402f08a8105005c01624a8136593802e02d84fe0f580c900bc13600a812e005817e01e85c2017402b04c81ba0284017005817e024892a0f640170fe8e6e04d807a005802e342806e062802a0428132037809900ac3fa39b813606280b600a801624a817e01ea61a0c881165739ef67fd87128268592535406f24a813602d878601b8e6e13f83f901bc13602d8786069802e005817e24b806e2309d8e1109d1d04dc2125078e6d025c1d67fd40272a1801b009801a004833a0494027009801a32180963558e3a16d8b41025c026085801a3218c7a31b89623c3900e103809635987e5009d65203e817e594801a3558e3a0288c8631e8c6e13681363a68025049c31e0ff401b59481262d98a8a00641275948126058821606b8f02055822d06bc09629f9141058c0fa074822d049c0123f68199002cb8e002a229048c13e59341130fc853d039dd96825803e6ff40c717780c65c0901e5c140c717796f9029c9f2048406f02987fa015c056039806e510968e0b4969101bc0e601580c658b806e2268011031c0e6015902e01bc3d25af405701580a603193d64ee82d601b40c7015811232b80c61f8806e312813a2258a11015c11232b9626015813a0708a11044c11203980a6031812606b81b60588ca21f8828e01b807a0938fea23b41b742496ad06bc48a5af416340b93cd049c40651240e700480a63bd80e6044d6965a3901e5a440e70f085760639d56423819a17d40a706b827a09d83c60318f821ff964e0d3815206d9b4a029926e399a0a6044a0c629c9689029c1521ff9e5a049816202980e649291e61958cfe0b641b7962a5d906bc3c601e40cf10b968d031d512307950902fc37e06d80be585816a5e696ea504857609c8aaa0bb8a8609e81aa3e0a5aa70240bf033961605a80bd007c01e226887e5ba90360ce80c5007ca52226887e06b87d20779772007941240d893a540828e2f9816a58541df226903a06bd7d6505977632587ce20f40c703197c65f5977203a81da54082be30696165af91b205a81ae88e41970df82d20f2977603181de5f2416f06d97b224e950205b81aa6f940870938086226807a06583c6079939e50482d250541e7093819601e825e5f194aa0b497c9021c89632b8a62226887e5bb889632b8a62226887e021832e514807a0b496e9022cc6a3218089077c61a1cb8ba9043d7d603c94bd000c00204341230008121076c00211241d700083e5074c0020a441cf00082c1072c00250941c700081c5070c00210f41bf000835d06ec00211341b300081dd069c0021d1415b0008159068c00213a41970009e19064c00229d418f00088a5061c00223f40a700080a5060c002219417f000839d05ec0020ad41670008305058c0021b3414f000870d051c0022b64143000a33504fc002334413b00086c104cc0020ae41270009199047c00223e411b0008b7d044c002975410b000a171041c0022a040fb000857903bc0028e840e700084c5038c00229640d7000a475034c0020bd40c7000a5ad02cc00292a40ab000a2f5024c00202440a300083a1027c0028ad409b0008145025c002069408b0008371021c0020dd407b000836901bc002762406b0008871018da5a6e6405b00087fe15140570008545013c002327404b0008fb5010cfd2) (ReplayFast.packedGroup 5 0x33ba18603f997e461400b44d878a0469a0a2338e96987a3e1001c00215d81be2a18006240811a01b9a09001c00215d92a603e832e03b8082047817e32c804e0ab80e22a884aa092814a2658bc20028bb61b4839a215800600a400300480020038199000c012021801e57c804615d8056000804201285ea066809a05d804619a805a08e9691012c05201240570048086015805d021c186049405f007809a0118e6e57c864205a801206a9b920b484360cc972619a80420238b8a5a44057007809a0118e6e57c864205a85763a585ca0318c261498042009c02628d8b4a56189b900cc0e200c4047011801e01d9741011c056011808600385763f68346035890205289de19a80da017881e00680123fb80ce7c59ef224887c25cf405f207857625495f219a84260338465015c81e15d895257c866a02180ce239805639b816a2e2805e4348f9244785d28a7405f2e290ce442a3aa49881ce5cf4057021866a006857600b8056022805e05f8051017c05e5c7408b15d895257c8176207866a00684264f090ce442a3aa5cf818e0739bda90a9eb5021c01e5d0406f0cfa3e1019cfda01a87aa133807d006c06600687fe153880d006c01e00696ce01b96d5006c01e006879e02183ca14b809a15d808a01e824e01d974241290c622f88b68a89695021c01e021809b04a9471021c01e0068e6e00485761e6964e01d808600d974e3a98fae02b808a89995f24018f8205a8e9606a9ba9024cea6021d64e00780765d394725a591465b54077007964e004888e5b3806f40796d100dc1022238429006c01e15d87fe004802e19a8f3e006964e00d901e22396d100dd74e11c8035006c7fe004866a006405f40897ad000cb66000405b233857600b817e01485ea25495f20ce901e30a84725a5947202c8f9a0a688e605d804201680c607f93f20239159016c9a20e4405300b82623a5a3422d685ca12d81e23cb404b00b8e968d091fa2d68f2e3508349010e3ee010979a4089795010d03a4fd401b5d096ce223964d000c02e000801a02880fa06495862a3402f08585f6593804205487fe00b8256135404319a815e004402f59381521ff80120148535006c01a06440030008b6615d400349b80022a68a26255401f0168576004964e225801e17d8e6e085802e22681da073881e57c804a1ff805e40e96c21098042141810e41086965e8405f57c81da07397d65af84663e680424108505010c0da2409ee5007c05a012818e07681ce)) (q (ReplayFast.packedGroup 4 0x15d800200b8e6e011800f1ef881d002c5763a5800644d801a04e964d001c04630a903a4078576000821657c802e39b801a10a809a05a80063a58026010943653c82825b5400700b8e6e08581aa5ca80622c58f1e6e84003001800215d8952024400700085763a689520048ea22448f3a49d819e1898fa231f8fd61f5819a00c8575000c01600780060268002011800e00884fe002865620795f2006801215d82d210a96923fa869a1c4884e28ba245008c0060078021002c01e001800a008c66a003c01a004964e00d8139002c81e007800602695f200684fe002891601d8f9e1a69695002c79a0078006026800201185763f6833a18c806a13384ca002807e0198e962938d35002c01e13f964e20780060068012339844600287123fa842a005400b3588d4600880d1001c01e57c8576001800a003802a33b8cf63438d023f48fa243085fe401801a84b832e59380763e096d65d396965ca817a4ad86a21eb943a39b402b006800e84b8576000800a00795f2207802a39b864a59384fe02583f6880816500ac3c2005400f15d801a0cb800a003890e001801e57c964e01d96e224686d296586d65d3969600e81c693a8d021eb84e65738071003c3ea0528ce6) (ReplayFast.packedGroup 3 0x15d8e96003800a44d8075002c04615d800200b8e6e207800e40b800608595f2026801613f8009005c00e19a8075002c00a5a4400f001801e5d3400b0f88f9241040070068006002918669b861e715400b011903a00685760008216001800a00b8e6e407972a2c5801614b95f205c879a18d969603d8296003804232c80220318b5e03988be052849e3398cee175402330c927a316400f011903a15d8002001800a00b8e6e407972a2c58016003852d005d03a0ef84f21ae807a093a26647d400b011901e40e800615d8e9669b9696000800a0ef852e005804243d803e1294017))))) (ReplayFast.packedGroup 2 0xe01d8046003902e004809a15d800200b8e6e001800a5c98b1608595f205c866a5a488e62e28bae0e0808e1ae8e6a0108b8e32ba29e18c8386060401315d800200b8e6e0118006003902e00297262c580123fb801a005866a44d88763c08f0e3bda0ad005c076003400b))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z462:=zu 9 0 [8,11,25] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z473:=zu 9 0 [11,1,25] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z700:=zu 13 1 [12,15,29] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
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
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1598:=zl 30 0 [28,26,22,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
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
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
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
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  intro h16 h64 h70 h78 h84 h90 h96 h112 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27953 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R u127 (zu 62 1 [58,54,30] (by decide)) 127),(zp false [23,29,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z907,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),Z907,Z907⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,⟨bk107.1.2.2.1.1,(zp false [6,27,51] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨(R Z188 u84 84),(zb 18 4 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),(R Z188 u84 84)⟩,⟨Z1101,(R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u84 84) u90 90) u126 126),Z1101,Z1101⟩,⟨(R u127 Z1614 127),(zp false [3,6,39] [] 0 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z396,(zb 51 0 (by decide)),Z396,Z396⟩,⟨Z1186,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1186,Z1186⟩,⟨Z1877,(zp false [3,39,53] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.2.1.1.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z608,(zp true [7,21,37] [] 0 0 (by decide)),Z608,Z608⟩,⟨Z1315,(R (R (zp true [31,35,59] [] 0 0 (by decide)) u96 96) u124 124),Z1315,Z1315⟩,⟨Z2052,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),Z2052,Z2052⟩,⟨Z2870,(zp false [18,29,39] [] 0 0 (by decide)),Z2870,Z2870⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 0 0 (by decide)),(zp false [24,27,29] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R Z983 u84 84),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1499,(zp false [17,24] [40] 1 0 (by decide)),Z1499,Z1499⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z263,(zb 26 4 (by decide)),Z263,Z263⟩,⟨Z1123,(R (R (zp true [19,35,59] [] 0 0 (by decide)) u84 84) u124 124),Z1123,Z1123⟩,⟨(R Z1646 u16 16),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.2.2.1.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 57 2 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1204,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),Z1204,Z1204⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2772,(zp false [17,27,29] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,35,37] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1365,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u112 112) u126 126),Z1365,Z1365⟩,⟨Z2075,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2075,Z2075⟩,⟨bk49.2.2.2.1.1,(zp false [20,23,27] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 6 2 (by decide)),(zp false [27,29,39] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1001,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1001,Z1001⟩,⟨Z1521,(zp false [20,53] [40] 1 0 (by decide)),Z1521,Z1521⟩,⟨bk109.1.2.1.1.2,(zp false [9,20,53] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z329,(zb 33 2 (by decide)),Z329,Z329⟩,⟨Z1149,(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),Z1149,Z1149⟩,⟨Z1775,(zp false [3,18,51] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1237,(R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u124 124) u126 126),Z1237,Z1237⟩,⟨Z1975,(R (R (zp false [5,15,54] [] 0 0 (by decide)) u16 16) u70 70),Z1975,Z1975⟩,⟨(R Z2813 u63 63),(zp false [17,39,57] [] 0 0 (by decide)),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1403,(R (zp true [37,38,59] [] 0 0 (by decide)) u124 124),Z1403,Z1403⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [6,9,18] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [20,29,30] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 11 5 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1068,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u84 84) u90 90),Z1068,Z1068⟩,⟨Z1573,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u70 70),Z1573,Z1573⟩,⟨(R Z2457 u16 16),(zp false [9,27,57] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z357,(zb 42 2 (by decide)),Z357,Z357⟩,⟨Z1165,(R (zp true [22,25,37] [] 0 0 (by decide)) u90 90),Z1165,Z1165⟩,⟨Z1837,(zp false [3,27,29] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2654,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z2654,Z2654⟩⟩,⟨⟨Z559,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z559,Z559⟩,⟨Z1292,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1292,Z1292⟩,⟨Z2020,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),Z2020,Z2020⟩,⟨Z2844,(zp false [18,23,39] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R u78 Z805 78),(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1422,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1422,Z1422⟩,⟨Z2201,(zp false [6,18,29] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3067,(zp false [23,24,27] [] 0 0 (by decide)),Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127) u128 128),(zp false [23,30,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R (R Z931 u84 84) u90 90),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1466,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),Z1466,Z1466⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [6,29,51] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨(R Z192 u84 84),(zb 20 2 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),(R Z192 u84 84)⟩,⟨Z1105,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u84 84) u126 126),Z1105,Z1105⟩,⟨(R u127 Z1618 127),(zp false [3,9,24] [] 0 0 (by decide)),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u113 Z2521 113),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z400 u70 70),(zb 51 5 (by decide)),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1190,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1190,Z1190⟩,⟨Z1883,(zp false [3,51,57] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,23,27] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z612,(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),Z612,Z612⟩,⟨Z1319,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u112 112),Z1319,Z1319⟩,⟨Z2057,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),Z2057,Z2057⟩,⟨Z2878,(zp false [18,29,57] [] 0 0 (by decide)),Z2878,Z2878⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 0 4 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z988,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z988,Z988⟩,⟨Z1506,(zp false [17,54] [40] 1 0 (by decide)),Z1506,Z1506⟩,⟨bk45.2.1.1.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩⟩,⟨⟨(R Z271 u14 14),(zb 28 4 (by decide)),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1130,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u84 84) u126 126),Z1130,Z1130⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,17,23] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z462,(m.conC 8 (by decide)),Z462,Z462⟩,⟨Z1212,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),Z1212,Z1212⟩,⟨Z1943,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u70 70),Z1943,Z1943⟩,⟨(R Z2781 u126 126),(zp false [17,27,53] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u78 Z700 78),(zp true [7,35,55] [] 0 0 (by decide)),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1387,(zp true [35,37,38] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨Z2081,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),Z2081,Z2081⟩,⟨bk113.2.2.2.2.1.2,(zp false [20,23,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨Z88,(zb 7 2 (by decide)),(zp false [27,29,57] [] 0 0 (by decide)),Z88⟩,⟨Z1005,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1005,Z1005⟩,⟨Z1528,(zp false [23,57] [40] 1 0 (by decide)),Z1528,Z1528⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,23,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z334,(zb 35 1 (by decide)),Z334,Z334⟩,⟨Z1153,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1153,Z1153⟩,⟨Z1780,(zp false [3,20,29] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.2.1.1,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (zp true [31,59] [16] 1 0 (by decide)) u96 96) u124 124),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R Z1251 u96 96),(R (R (zp true [26,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z1990,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),Z1990,Z1990⟩,⟨Z2819,(zp false [18,20,23] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z750,(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),Z750,Z750⟩,⟨Z1410,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z1410,Z1410⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2999,(zp false [20,29,53] [] 0 0 (by decide)),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z160,(zb 14 3 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),Z160⟩,⟨Z1082,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u84 84) u90 90),Z1082,Z1082⟩,⟨Z1578,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),Z1578,Z1578⟩,⟨bk49.1.1.1.1.1,(zp false [9,33,57] [] 0 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨Z365,(zb 44 4 (by decide)),Z365,Z365⟩,⟨Z1173,(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),Z1173,Z1173⟩,⟨Z1853,(zp false [3,27,57] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R (R Z2676 u84 84) u124 124),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [7,14,35] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1301 u90 90),(R (R (zp true [28,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2029,(R (zp false [5,18,57] [] 0 0 (by decide)) u70 70),Z2029,Z2029⟩,⟨(R u64 Z2848 64),(zp false [18,24,27] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1426,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u112 112) u126 126),Z1426,Z1426⟩,⟨Z2206,(zp false [6,20,51] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R u127 bk109.2.2.2.2.2.2 127),(zp false [23,24,54] [] 0 0 (by decide)),(R u127 bk109.2.2.2.2.2.2 127),(R u127 bk109.2.2.2.2.2.2 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R u64 (zu 63 0 [61,59,31] (by decide)) 64),(zp false [23,33,57] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z936,(zp true [14,22,28] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1477,(zp false [9,20] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.2.1.1,(zp false [6,30,57] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 23 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1109,(R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u84 84) u96 96) u112 112),Z1109,Z1109⟩,⟨(R u64 Z1629 64),(zp false [3,9,57] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R Z405 u70 70),(zb 53 5 (by decide)),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1194,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1194,Z1194⟩,⟨Z1887,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),Z1887,Z1887⟩,⟨Z2750,(zp false [17,23,53] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z616,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),Z616,Z616⟩,⟨Z1323,(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),Z1323,Z1323⟩,⟨Z2062,(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),Z2062,Z2062⟩,⟨(R Z2887 u128 128),(zp false [18,33,57] [] 0 0 (by decide)),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 11 (by decide)),(zp false [24,33,39] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z993,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z993,Z993⟩,⟨Z1513,(zp false [20,23] [40] 1 0 (by decide)),Z1513,Z1513⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,17,33] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z303,(zb 30 0 (by decide)),Z303,Z303⟩,⟨Z1139,(R (R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u112 112) u124 124),Z1139,Z1139⟩,⟨Z1754,(zp false [3,17,39] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z480 u14 14),(zb 61 1 (by decide)),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1218,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u124 124),Z1218,Z1218⟩,⟨Z1955,(R (R (zp false [5,15,24] [] 0 0 (by decide)) u16 16) u70 70),Z1955,Z1955⟩,⟨(R Z2785 u126 126),(zp false [17,29,33] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z713 78),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1391,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z1391,Z1391⟩,⟨Z2088,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),Z2088,Z2088⟩,⟨Z2958,(zp false [20,24,51] [] 0 0 (by decide)),Z2958,Z2958⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 8 0 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1009,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1009,Z1009⟩,⟨Z1537,(zp false [24,53] [40] 1 0 (by decide)),Z1537,Z1537⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨Z347,(zb 38 2 (by decide)),Z347,Z347⟩,⟨Z1157,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1157,Z1157⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,23,29] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2626,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [47,59] [16] 1 0 (by decide)) u112 112) u124 124),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1255,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Z1255,Z1255⟩,⟨(R Z1994 u70 70),(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u127 Z2828 127),(zp false [18,20,39] [] 0 0 (by decide)),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z764,(R (R (zp true [11,19,25] [] 0 0 (by decide)) u84 84) u90 90),Z764,Z764⟩,⟨Z1414,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1414,Z1414⟩,⟨Z2175,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,⟨(R u127 bk107.2.2.2.1.1 127),(zp false [20,33,51] [] 0 0 (by decide)),(R u127 bk107.2.2.2.1.1 127),(R u127 bk107.2.2.2.1.1 127)⟩⟩⟩,⟨⟨⟨Z165,(zb 17 1 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),Z165⟩,⟨Z1093,(R (R (zp true [19,22,59] [] 0 0 (by decide)) u84 84) u124 124),Z1093,Z1093⟩,⟨Z1586,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z1586,Z1586⟩,⟨(R u49 Z2505 49),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z377 u16 16),(zb 47 1 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1178,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z1178,Z1178⟩,⟨Z1864,(zp false [3,29,51] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨(R (R Z2680 u84 84) u124 124),(zp false [17,18,29] [] 0 0 (by decide)),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z597,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),Z597,Z597⟩,⟨Z1306,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1306,Z1306⟩,⟨(R Z2043 u111 111),(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2852,(zp false [18,27,29] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1430,(zp false [3,17] [40] 1 0 (by decide)),Z1430,Z1430⟩,⟨bk43.1.2.1.2.2.1,(zp false [6,23,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [23,27,33] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R u64 (zu 63 0 [59,55,47] (by decide)) 64),(zp false [23,51,54] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z959,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z959,Z959⟩,⟨Z1494,(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),Z1494,Z1494⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 24 2 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1113,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1113,Z1113⟩,⟨Z1636,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z1636,Z1636⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(m.conC 3 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1200,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u90 90) u124 124),Z1200,Z1200⟩,⟨bk45.1.1.2.2.1,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2759,(zp false [17,24,30] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1327,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u96 96) u124 124),Z1327,Z1327⟩,⟨Z2066,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),Z2066,Z2066⟩,⟨(R Z2891 u128 128),(zp false [18,51,54] [] 0 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 5 0 (by decide)),(zp false [24,51,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z997,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z997,Z997⟩,⟨Z1517,(zp false [20,30] [40] 1 0 (by decide)),Z1517,Z1517⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,18,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z310,(zb 31 4 (by decide)),Z310,Z310⟩,⟨(R Z1145 u70 70),(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u84 84) u124 124) u126 126),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1769,(zp false [3,18,24] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u78 Z492 78),(zp true [21,37] [16] 1 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1225,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),Z1225,Z1225⟩,⟨Z1962,(R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u70 70),Z1962,Z1962⟩,⟨(R Z2809 u63 63),(zp false [17,29,54] [] 0 0 (by decide)),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1395,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1395,Z1395⟩,⟨(R Z2099 u112 112),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2971,(zp false [20,27,33] [] 0 0 (by decide)),Z2971,Z2971⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 9 4 (by decide)),(zp false [27,39,57] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1063,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1063,Z1063⟩,⟨(R Z1545 u14 14),(zp false [33,57] [40] 1 0 (by decide)),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [9,27,30] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z352,(zb 41 0 (by decide)),Z352,Z352⟩,⟨Z1161,(zp true [21,37,55] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,24,29] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2650,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z2650,Z2650⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [59,61] [16] 1 0 (by decide)) u124 124) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1275,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1275,Z1275⟩,⟨Z2002,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),Z2002,Z2002⟩,⟨Z2840,(zp false [18,23,24] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R Z774 u111 111),(R (R (zp true [11,19,59] [] 0 0 (by decide)) u84 84) u124 124),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1418,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1418,Z1418⟩,⟨Z2195,(zp false [6,17,29] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨bk107.2.2.1.2.2.1,(zp false [20,51,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨Z174,(zb 17 5 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),Z174⟩,⟨Z1097,(R (R (zp true [19,25,37] [] 0 0 (by decide)) u84 84) u90 90),Z1097,Z1097⟩,⟨(R Z1598 u63 63),(zp false [3,6,18] [] 0 0 (by decide)),(R Z1598 u63 63),(R Z1598 u63 63)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z386,(m.conC 10 (by decide)),Z386,Z386⟩,⟨Z1182,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1182,Z1182⟩,⟨Z1873,(zp false [3,30,39] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk49.2.2.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z604,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),Z604,Z604⟩,⟨Z1311,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1311,Z1311⟩,⟨(R Z2048 u111 111),(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u64 Z2858 64),(zp false [18,27,53] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z894,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z894,Z894⟩,⟨Z1434,(zp false [3,39] [46] 0 0 (by decide)),Z1434,Z1434⟩,⟨bk107.2.1.1.1.1,(zp false [6,24,54] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3176,(zp false [23,27,54] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (R u127 (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) 127) u128 128),(zp false [23,29,53] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z908,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z908,Z908⟩,⟨(R (R (R Z1463 u84 84) u90 90) u124 124),(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),(R (R (R Z1463 u84 84) u90 90) u124 124),(R (R (R Z1463 u84 84) u90 90) u124 124)⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,27,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z189,(zb 18 5 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z189⟩,⟨Z1102,(R (R (zp true [19,26,31] [] 0 0 (by decide)) u84 84) u96 96),Z1102,Z1102⟩,⟨Z1615,(zp false [3,6,51] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z397,(zb 51 1 (by decide)),Z397,Z397⟩,⟨Z1187,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1187,Z1187⟩,⟨Z1878,(zp false [3,39,54] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨bk113.2.2.2.1.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z609,(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),Z609,Z609⟩,⟨Z1316,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),Z1316,Z1316⟩,⟨Z2053,(R (zp false [5,23,29] [] 0 0 (by decide)) u70 70),Z2053,Z2053⟩,⟨Z2872,(zp false [18,29,51] [] 0 0 (by decide)),Z2872,Z2872⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 0 (by decide)),(zp false [24,27,30] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R Z984 u84 84),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1500,(zp false [17,27] [40] 1 0 (by decide)),Z1500,Z1500⟩,⟨(R (R Z2294 u112 112) u124 124),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨(R Z268 u14 14),(zb 27 1 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1125,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1125,Z1125⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 57 3 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1206,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u96 96) u112 112),Z1206,Z1206⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2773,(zp false [17,27,30] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,35,38] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1371,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u96 96) u124 124),Z1371,Z1371⟩,⟨Z2076,(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),Z2076,Z2076⟩,⟨bk113.2.2.2.1.2.2,(zp false [20,23,29] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 6 4 (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1002,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Z1002,Z1002⟩,⟨Z1523,(zp false [20,54] [40] 1 0 (by decide)),Z1523,Z1523⟩,⟨bk109.2.1.2.1.1,(zp false [9,23,24] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z331,(zb 33 4 (by decide)),Z331,Z331⟩,⟨Z1150,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1150,Z1150⟩,⟨Z1776,(zp false [3,18,57] [] 0 0 (by decide)),Z1776,Z1776⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [31,38] [16] 0 0 (by decide)) u96 96),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1243,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1243,Z1243⟩,⟨Z1980,(R (R (zp false [5,15,57] [] 0 0 (by decide)) u16 16) u70 70),Z1980,Z1980⟩,⟨(R u127 Z2815 127),(zp false [17,51,53] [] 0 0 (by decide)),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1407,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1407,Z1407⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [6,9,27] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [20,29,33] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z141,(zb 14 0 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),Z141⟩,⟨Z1070,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u84 84) u96 96),Z1070,Z1070⟩,⟨Z1574,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),Z1574,Z1574⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,29,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z359,(zb 42 3 (by decide)),Z359,Z359⟩,⟨Z1166,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1166,Z1166⟩,⟨Z1844,(zp false [3,27,39] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨Z2660,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z2660,Z2660⟩⟩,⟨⟨Z565,(zp true [7,11,55] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1293,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),Z1293,Z1293⟩,⟨Z2021,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),Z2021,Z2021⟩,⟨(R u64 Z2845 64),(zp false [18,23,51] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u78 Z814 78),(R (R (zp true [11,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1423,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1423,Z1423⟩,⟨Z2202,(zp false [6,18,57] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R u64 Z3070 64),(zp false [23,24,29] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u127 (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) 127),(zp false [23,30,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R Z932 u84 84),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1467,(zp false [6,20] [40] 1 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨(R Z193 u84 84),(zb 20 4 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),(R Z193 u84 84)⟩,⟨Z1106,(R (R (zp true [19,31,35] [] 0 0 (by decide)) u84 84) u96 96),Z1106,Z1106⟩,⟨(R Z1619 u96 96),(zp false [3,9,27] [] 0 0 (by decide)),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2522,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩⟩,⟨⟨(R Z401 u70 70),(zb 53 0 (by decide)),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1191,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1191,Z1191⟩,⟨Z1884,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u70 70),Z1884,Z1884⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,23,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z613,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),Z613,Z613⟩,⟨Z1320,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u124 124),Z1320,Z1320⟩,⟨Z2058,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),Z2058,Z2058⟩,⟨Z2879,(zp false [18,30,53] [] 0 0 (by decide)),Z2879,Z2879⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 4 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z990,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z990,Z990⟩,⟨Z1507,(zp false [17,57] [40] 1 0 (by decide)),Z1507,Z1507⟩,⟨bk45.1.2.1.2.2.2,(zp false [9,17,27] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨(R Z272 u14 14),(zb 28 5 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1132,(R (R (zp true [19,38,47] [] 0 0 (by decide)) u84 84) u112 112),Z1132,Z1132⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,17,24] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.1,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z463,(m.conC 0 (by decide)),Z463,Z463⟩,⟨Z1213,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z1213,Z1213⟩,⟨Z1949,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u70 70),Z1949,Z1949⟩,⟨(R Z2782 u126 126),(zp false [17,27,54] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z703 78),(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1388,(zp true [35,37,41] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨Z2082,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),Z2082,Z2082⟩,⟨bk113.2.2.2.2.2.2,(zp false [20,23,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 7 3 (by decide)),(zp false [27,30,39] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1006,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1006,Z1006⟩,⟨Z1530,(zp false [24,27] [40] 1 0 (by decide)),Z1530,Z1530⟩,⟨bk45.2.2.1.1.1,(zp false [9,24,27] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z335,(zb 35 2 (by decide)),Z335,Z335⟩,⟨Z1154,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1154,Z1154⟩,⟨Z1781,(zp false [3,20,39] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [31,59] [32] 0 1 (by decide)) u96 96) u124 124),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R Z1252 u84 84) u96 96),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R (R Z1252 u84 84) u96 96),(R (R Z1252 u84 84) u96 96)⟩,⟨(R Z1991 u70 70),(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u127 Z2821 127),(zp false [18,20,24] [] 0 0 (by decide)),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z752,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z752,Z752⟩,⟨Z1411,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1411,Z1411⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.2.1.1,(zp false [20,29,54] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z161,(zb 14 4 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),Z161⟩,⟨Z1089,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u84 84) u96 96),Z1089,Z1089⟩,⟨Z1580,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z1580,Z1580⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,39,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z366,(zb 44 5 (by decide)),Z366,Z366⟩,⟨Z1175,(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),Z1175,Z1175⟩,⟨Z1856,(zp false [3,29,30] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R Z2677 u84 84),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z592,(zp true [7,14,37] [] 0 0 (by decide)),Z592,Z592⟩,⟨(R Z1302 u90 90),(R (R (zp true [28,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2032,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),Z2032,Z2032⟩,⟨(R u64 Z2849 64),(zp false [18,24,29] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1427,(R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u124 124) u126 126),Z1427,Z1427⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,23,24] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u127 bk109.2.2.2.2.2.1 127),(zp false [23,24,57] [] 0 0 (by decide)),(R u127 bk109.2.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.2.1 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R u64 (zu 63 0 [61,55,47] (by decide)) 64),(zp false [23,39,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z941,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),Z941,Z941⟩,⟨Z1489,(zp false [9,33] [40] 1 0 (by decide)),Z1489,Z1489⟩,⟨bk43.2.1.2.2.2.1,(zp false [6,54,57] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 23 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1110,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u84 84) u96 96),Z1110,Z1110⟩,⟨Z1630,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1630,Z1630⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z406,(zb 54 0 (by decide)),Z406,Z406⟩,⟨Z1196,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u96 96),Z1196,Z1196⟩,⟨Z1888,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),Z1888,Z1888⟩,⟨Z2756,(zp false [17,23,57] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨Z617,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),Z617,Z617⟩,⟨Z1324,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u96 96) u124 124),Z1324,Z1324⟩,⟨Z2063,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z2063,Z2063⟩,⟨(R Z2888 u128 128),(zp false [18,39,51] [] 0 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 3 0 (by decide)),(zp false [24,33,51] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z994,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z994,Z994⟩,⟨Z1514,(zp false [20,24] [40] 1 0 (by decide)),Z1514,Z1514⟩,⟨bk109.1.2.2.2.1,(zp false [9,17,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z306,(m.conC 5 (by decide)),Z306,Z306⟩,⟨(R Z1142 u70 70),(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112) u126 126),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1755,(zp false [3,17,51] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.2.1,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z484 u14 14),(m.conC 7 (by decide)),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1222,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z1222,Z1222⟩,⟨Z1956,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u70 70),Z1956,Z1956⟩,⟨(R Z2786 u126 126),(zp false [17,29,39] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 Z716 78),(zp true [7,37,55] [] 0 0 (by decide)),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1392,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z1392,Z1392⟩,⟨Z2091,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),Z2091,Z2091⟩,⟨Z2959,(zp false [20,24,53] [] 0 0 (by decide)),Z2959,Z2959⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 9 0 (by decide)),(zp false [27,33,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1042,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1042,Z1042⟩,⟨(R Z1540 u14 14),(zp false [24,57] [40] 1 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk45.2.1.2.1.2.1,(zp false [9,24,53] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨Z349,(zb 38 3 (by decide)),Z349,Z349⟩,⟨Z1158,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1158,Z1158⟩,⟨Z1807,(zp false [3,23,39] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨Z2628,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [47,59] [32] 0 1 (by decide)) u112 112) u124 124),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1257,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1257,Z1257⟩,⟨(R Z1995 u70 70),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u127 Z2831 127),(zp false [18,20,51] [] 0 0 (by decide)),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z767,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z767,Z767⟩,⟨Z1415,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1415,Z1415⟩,⟨Z2176,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,⟨bk107.2.2.1.2.2.2,(zp false [20,33,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨Z166,(zb 17 2 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),Z166⟩,⟨Z1094,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u84 84) u126 126),Z1094,Z1094⟩,⟨Z1589,(zp false [3,6,9] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.1.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z378 u16 16),(zb 47 2 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1179,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1179,Z1179⟩,⟨Z1866,(zp false [3,29,53] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2681,(zp false [17,18,39] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z599,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),Z599,Z599⟩,⟨Z1308,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1308,Z1308⟩,⟨(R Z2044 u111 111),(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2853,(zp false [18,27,30] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1431,(zp false [3,20] [40] 1 0 (by decide)),Z1431,Z1431⟩,⟨(R u43 Z2225 43),(zp false [6,23,57] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3169 64),(zp false [23,27,39] [] 0 0 (by decide)),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R u64 (zu 63 0 [59,55,31] (by decide)) 64),(zp false [23,51,57] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z960,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z960,Z960⟩,⟨Z1496,(zp false [17,18] [40] 1 0 (by decide)),Z1496,Z1496⟩,⟨bk43.2.2.1.1.1,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 25 5 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1114,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1114,Z1114⟩,⟨(R u64 Z1638 64),(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z429,(zb 54 4 (by decide)),Z429,Z429⟩,⟨Z1201,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),Z1201,Z1201⟩,⟨bk109.1.1.2.1.1,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2760,(zp false [17,24,39] [] 0 0 (by decide)),Z2760,Z2760⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [7,31,55] [] 0 0 (by decide)) u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1333,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),Z1333,Z1333⟩,⟨Z2067,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),Z2067,Z2067⟩,⟨(R Z2892 u128 128),(zp false [18,51,57] [] 0 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 5 2 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z998,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z998,Z998⟩,⟨Z1518,(zp false [20,33] [40] 1 0 (by decide)),Z1518,Z1518⟩,⟨bk109.1.2.2.1.1,(zp false [9,18,51] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z320,(m.conC 11 (by decide)),Z320,Z320⟩,⟨(R Z1146 u70 70),(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1771,(zp false [3,18,27] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨(R u78 Z496 78),(zp true [22,37] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1227,(R (R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u112 112) u124 124),Z1227,Z1227⟩,⟨Z1964,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u70 70),Z1964,Z1964⟩,⟨Z2810,(zp false [17,29,57] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1397,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1397,Z1397⟩,⟨(R Z2100 u112 112),(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2972,(zp false [20,27,51] [] 0 0 (by decide)),Z2972,Z2972⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 11 0 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1064,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1064,Z1064⟩,⟨(R u78 Z1553 78),(zp false [51,57] [40] 1 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,27,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z353,(zb 41 1 (by decide)),Z353,Z353⟩,⟨Z1162,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1162,Z1162⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2651,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z2651,Z2651⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1276,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z1276,Z1276⟩,⟨Z2006,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),Z2006,Z2006⟩,⟨Z2841,(zp false [18,23,27] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R Z775 u111 111),(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1419,(R (zp true [38,55,59] [] 0 0 (by decide)) u124 124),Z1419,Z1419⟩,⟨Z2196,(zp false [6,17,51] [] 0 0 (by decide)),Z2196,Z2196⟩,⟨(R u64 Z3053 64),(zp false [20,51,57] [] 0 0 (by decide)),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨Z176,(zb 18 0 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),Z176⟩,⟨Z1098,(R (R (zp true [19,25,41] [] 0 0 (by decide)) u84 84) u90 90),Z1098,Z1098⟩,⟨Z1610,(zp false [3,6,23] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z387,(zb 47 5 (by decide)),Z387,Z387⟩,⟨Z1183,(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),Z1183,Z1183⟩,⟨Z1874,(zp false [3,33,39] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨bk113.2.2.1.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z605,(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),Z605,Z605⟩,⟨Z1312,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1312,Z1312⟩,⟨Z2049,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z2049,Z2049⟩,⟨Z2859,(zp false [18,27,57] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨Z904,(zp true [11,35,41] [] 0 0 (by decide)),Z904,Z904⟩,⟨Z1439,(zp false [3,51] [40] 1 0 (by decide)),Z1439,Z1439⟩,⟨bk107.1.2.2.2.1.1,(zp false [6,27,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3183,(zp false [23,27,57] [] 0 0 (by decide)),Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R u127 (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) 127) u128 128),(zp false [23,29,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z928,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z928,Z928⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,27,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 20 0 (by decide)),(zp false [33,39,57] [] 0 0 (by decide)),(R Z190 u84 84)⟩,⟨Z1103,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),Z1103,Z1103⟩,⟨(R u127 Z1616 127),(zp false [3,9,17] [] 0 0 (by decide)),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z398,(zb 51 2 (by decide)),Z398,Z398⟩,⟨Z1188,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1188,Z1188⟩,⟨Z1879,(zp false [3,39,57] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,20,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z610,(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),Z610,Z610⟩,⟨Z1317,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z1317,Z1317⟩,⟨Z2054,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),Z2054,Z2054⟩,⟨Z2873,(zp false [18,29,53] [] 0 0 (by decide)),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 1 (by decide)),(zp false [24,27,51] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R Z985 u84 84),(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1501,(zp false [17,29] [40] 1 0 (by decide)),Z1501,Z1501⟩,⟨bk45.1.2.2.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨(R Z269 u14 14),(zb 28 0 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1126,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u112 112),Z1126,Z1126⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [3,17,18] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z455,(zb 57 4 (by decide)),Z455,Z455⟩,⟨Z1207,(R (R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u96 96) u124 124),Z1207,Z1207⟩,⟨bk109.1.2.1.1.1,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2776,(zp false [17,27,39] [] 0 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,35,41] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1383,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u126 126),Z1383,Z1383⟩,⟨Z2078,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),Z2078,Z2078⟩,⟨bk113.2.2.2.2.1.1,(zp false [20,23,33] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 6 5 (by decide)),(zp false [27,29,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1003,(zp true [14,37,55] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1524,(zp false [20,57] [40] 1 0 (by decide)),Z1524,Z1524⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [9,23,27] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z332,(zb 33 5 (by decide)),Z332,Z332⟩,⟨Z1151,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1151,Z1151⟩,⟨Z1778,(zp false [3,20,23] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.2.2.1,(R (zp false [15,27,29] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z512,(R (R (zp true [31,47] [16] 1 0 (by decide)) u96 96) u112 112),Z512,Z512⟩,⟨(R (R Z1248 u84 84) u96 96),(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z1981,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z1981,Z1981⟩,⟨Z2816,(zp false [17,51,57] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1408,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1408,Z1408⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [6,9,57] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [20,29,39] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨Z158,(zb 14 1 (by decide)),(zp false [27,54,57] [] 0 0 (by decide)),Z158⟩,⟨Z1076,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u84 84) u112 112),Z1076,Z1076⟩,⟨Z1575,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z1575,Z1575⟩,⟨bk49.1.1.1.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z360,(zb 44 0 (by decide)),Z360,Z360⟩,⟨Z1167,(zp true [22,26,28] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1849,(zp false [3,27,51] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2666,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z2666,Z2666⟩⟩,⟨⟨Z579,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),Z579,Z579⟩,⟨Z1296,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1296,Z1296⟩,⟨Z2022,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),Z2022,Z2022⟩,⟨Z2846,(zp false [18,23,53] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1424,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1424,Z1424⟩,⟨Z2203,(zp false [6,20,27] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z3105,(zp false [23,24,51] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u64 (zu 63 0 [61,59,55] (by decide)) 64),(zp false [23,33,51] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R (R Z933 u84 84) u90 90),(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1468,(zp false [6,29] [40] 1 0 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z194,(zb 20 5 (by decide)),(zp false [39,54,57] [] 0 0 (by decide)),Z194⟩,⟨Z1107,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u84 84) u96 96),Z1107,Z1107⟩,⟨Z1626,(zp false [3,9,29] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R Z402 u70 70),(zb 53 2 (by decide)),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1192,(R (zp true [22,55,59] [] 0 0 (by decide)) u124 124),Z1192,Z1192⟩,⟨Z1885,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),Z1885,Z1885⟩,⟨Z2731,(zp false [17,23,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z614,(R (R (zp true [7,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z614,Z614⟩,⟨Z1321,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),Z1321,Z1321⟩,⟨Z2059,(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),Z2059,Z2059⟩,⟨Z2882,(zp false [18,30,57] [] 0 0 (by decide)),Z2882,Z2882⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 0 5 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z991,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z991,Z991⟩,⟨Z1509,(zp false [18,20] [40] 1 0 (by decide)),Z1509,Z1509⟩,⟨bk45.1.2.1.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨(R Z273 u14 14),(zb 29 0 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1134,(R (R (zp true [19,41,59] [] 0 0 (by decide)) u84 84) u124 124),Z1134,Z1134⟩,⟨Z1731,(zp false [3,17,27] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z473,(m.conC 1 (by decide)),Z473,Z473⟩,⟨Z1215,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z1215,Z1215⟩,⟨Z1950,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u70 70),Z1950,Z1950⟩,⟨Z2783,(zp false [17,27,57] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z709 78),(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1389,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1389,Z1389⟩,⟨Z2085,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),Z2085,Z2085⟩,⟨Z2942,(zp false [20,23,57] [] 0 0 (by decide)),Z2942,Z2942⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 7 4 (by decide)),(zp false [27,30,57] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1007,(zp true [14,38,55] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1532,(zp false [24,33] [40] 1 0 (by decide)),Z1532,Z1532⟩,⟨bk45.2.2.1.1.2.2,(zp false [9,24,29] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩⟩,⟨⟨Z336,(zb 37 0 (by decide)),Z336,Z336⟩,⟨Z1155,(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),Z1155,Z1155⟩,⟨Z1782,(zp false [3,20,53] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R Z1253 u84 84) u96 96),(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R Z1992 u70 70),(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u127 Z2822 127),(zp false [18,20,27] [] 0 0 (by decide)),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z756,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z756,Z756⟩,⟨Z1412,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1412,Z1412⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk43.2.2.2.1.2.1,(zp false [20,30,51] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z162,(zb 14 5 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),Z162⟩,⟨Z1090,(R (zp true [19,22,37] [] 0 0 (by decide)) u84 84),Z1090,Z1090⟩,⟨Z1583,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z1583,Z1583⟩,⟨bk49.1.1.2.1.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z369,(m.conC 4 (by decide)),Z369,Z369⟩,⟨Z1176,(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),Z1176,Z1176⟩,⟨Z1858,(zp false [3,29,33] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R (R Z2678 u84 84) u124 124),(zp false [17,18,23] [] 0 0 (by decide)),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z594,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z594,Z594⟩,⟨(R Z1304 u90 90),(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2035,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z2035,Z2035⟩,⟨Z2850,(zp false [18,24,51] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,28,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1428,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1428,Z1428⟩,⟨bk43.2.1.1.1.1,(zp false [6,23,27] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u127 bk109.2.2.2.2.1 127),(zp false [23,27,29] [] 0 0 (by decide)),(R u127 bk109.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.1 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R u64 (zu 63 0 [61,55,31] (by decide)) 64),(zp false [23,39,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z957,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z957,Z957⟩,⟨Z1490,(zp false [9,53] [40] 1 0 (by decide)),Z1490,Z1490⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 23 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1111,(R (R (R (zp true [19,31,59] [] 0 0 (by decide)) u84 84) u96 96) u124 124),Z1111,Z1111⟩,⟨(R u64 Z1632 64),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk49.1.2.2.2.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zb 54 1 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1197,(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),Z1197,Z1197⟩,⟨Z1889,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),Z1889,Z1889⟩,⟨Z2757,(zp false [17,24,27] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1325,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),Z1325,Z1325⟩,⟨Z2064,(R (zp false [5,24,54] [] 0 0 (by decide)) u70 70),Z2064,Z2064⟩,⟨Z2889,(zp false [18,39,54] [] 0 0 (by decide)),Z2889,Z2889⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 3 4 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z995,(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),Z995,Z995⟩,⟨Z1515,(zp false [20,27] [40] 1 0 (by decide)),Z1515,Z1515⟩,⟨bk109.2.1.1.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z308,(zb 31 0 (by decide)),Z308,Z308⟩,⟨Z1143,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u84 84) u124 124),Z1143,Z1143⟩,⟨Z1756,(zp false [3,17,57] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2574,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z2574,Z2574⟩⟩,⟨⟨(R Z485 u14 14),(m.conC 6 (by decide)),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1223,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u90 90) u112 112),Z1223,Z1223⟩,⟨Z1959,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u70 70),Z1959,Z1959⟩,⟨Z2787,(zp false [17,29,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1393,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),Z1393,Z1393⟩,⟨Z2094,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z2094,Z2094⟩,⟨Z2962,(zp false [20,24,57] [] 0 0 (by decide)),Z2962,Z2962⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 9 2 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1044,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1044,Z1044⟩,⟨Z1541,(zp false [27,57] [40] 1 0 (by decide)),Z1541,Z1541⟩,⟨bk109.2.1.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z350,(zb 38 5 (by decide)),Z350,Z350⟩,⟨Z1159,(zp true [21,35,37] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2648,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [47,61] [16] 1 0 (by decide)) u112 112) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1258,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z1258,Z1258⟩,⟨Z1996,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z1996,Z1996⟩,⟨(R u127 Z2833 127),(zp false [18,20,53] [] 0 0 (by decide)),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R Z772 u111 111),(R (R (zp true [11,19,31] [] 0 0 (by decide)) u84 84) u96 96),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1416,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z1416,Z1416⟩,⟨Z2177,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩,⟨(R u127 bk107.2.2.2.2.2.2 127),(zp false [20,39,51] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.2 127),(R u127 bk107.2.2.2.2.2.2 127)⟩⟩⟩,⟨⟨⟨Z167,(zb 17 3 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z167⟩,⟨Z1095,(R (R (zp true [19,25,28] [] 0 0 (by decide)) u84 84) u90 90),Z1095,Z1095⟩,⟨(R Z1594 u63 63),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z384,(zb 47 3 (by decide)),Z384,Z384⟩,⟨Z1180,(R (zp true [22,31,55] [] 0 0 (by decide)) u96 96),Z1180,Z1180⟩,⟨Z1867,(zp false [3,29,54] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z602,(R (zp true [7,19,22] [] 0 0 (by decide)) u84 84),Z602,Z602⟩,⟨Z1309,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1309,Z1309⟩,⟨(R Z2046 u111 111),(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u64 Z2855 64),(zp false [18,27,39] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1432,(zp false [3,39] [40] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,24,27] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u64 Z3171 64),(zp false [23,27,51] [] 0 0 (by decide)),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),(zp false [23,53,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z962,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z962,Z962⟩,⟨Z1497,(zp false [17,20] [40] 1 0 (by decide)),Z1497,Z1497⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 26 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1115,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1115,Z1115⟩,⟨(R u64 Z1640 64),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 54 5 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1202,(R (zp true [25,28,37] [] 0 0 (by decide)) u90 90),Z1202,Z1202⟩,⟨bk109.1.1.2.2.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2763,(zp false [17,24,54] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [7,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1360,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u96 96) u112 112),Z1360,Z1360⟩,⟨Z2069,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),Z2069,Z2069⟩,⟨Z2893,(zp false [18,54,57] [] 0 0 (by decide)),Z2893,Z2893⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 5 4 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z999,(zp true [14,35,55] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1519,(zp false [20,39] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z323,(zb 33 0 (by decide)),Z323,Z323⟩,⟨(R Z1147 u70 70),(R (zp true [21,22,31] [] 0 0 (by decide)) u96 96),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1772,(zp false [3,18,29] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.2.1.2.1.1,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [25,37] [32] 0 1 (by decide)) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1230,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u112 112) u126 126),Z1230,Z1230⟩,⟨Z1970,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u70 70),Z1970,Z1970⟩,⟨(R Z2811 u63 63),(zp false [17,30,57] [] 0 0 (by decide)),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1398,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1398,Z1398⟩,⟨(R Z2101 u112 112),(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [20,27,53] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 11 1 (by decide)),(zp false [27,51,54] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1065,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1065,Z1065⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(zp false [53,57] [40] 1 0 (by decide)),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,27,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z354,(zb 41 5 (by decide)),Z354,Z354⟩,⟨Z1163,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1163,Z1163⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,24,51] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2652,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),Z2652,Z2652⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1278,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1278,Z1278⟩,⟨Z2017,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),Z2017,Z2017⟩,⟨(R u64 Z2842 64),(zp false [18,23,29] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z776 u111 111),(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1420,(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),Z1420,Z1420⟩,⟨Z2197,(zp false [6,17,57] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨(R u64 Z3063 64),(zp false [20,53,57] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨Z178,(zb 18 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),Z178⟩,⟨Z1099,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u84 84) u90 90),Z1099,Z1099⟩,⟨(R u127 Z1611 127),(zp false [3,6,24] [] 0 0 (by decide)),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z388,(zb 48 0 (by decide)),Z388,Z388⟩,⟨Z1184,(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),Z1184,Z1184⟩,⟨Z1875,(zp false [3,33,51] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,20,27] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z606,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u84 84) u112 112),Z606,Z606⟩,⟨Z1313,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u96 96) u112 112),Z1313,Z1313⟩,⟨Z2050,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z2050,Z2050⟩,⟨Z2867,(zp false [18,29,30] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨Z905,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z905,Z905⟩,⟨(R (R (R Z1460 u84 84) u90 90) u96 96),(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R (R Z1460 u84 84) u90 90) u96 96)⟩,⟨bk107.1.2.2.1.2.1,(zp false [6,27,33] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u127 Z3250 127),(zp false [23,29,33] [] 0 0 (by decide)),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (R u127 (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) 127) u128 128),(zp false [23,29,57] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R (R Z930 u84 84) u90 90),(R (R (zp true [11,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R (R (R (R Z1465 u84 84) u90 90) u96 96) u124 124),(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),(R (R (R (R Z1465 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1465 u84 84) u90 90) u96 96) u124 124)⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,29,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨(R Z191 u84 84),(zb 20 1 (by decide)),(zp false [33,51,57] [] 0 0 (by decide)),(R Z191 u84 84)⟩,⟨Z1104,(R (R (zp true [19,26,59] [] 0 0 (by decide)) u84 84) u124 124),Z1104,Z1104⟩,⟨(R u127 Z1617 127),(zp false [3,9,18] [] 0 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z399,(zb 51 4 (by decide)),Z399,Z399⟩,⟨Z1189,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),Z1189,Z1189⟩,⟨Z1882,(zp false [3,51,53] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z611,(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),Z611,Z611⟩,⟨Z1318,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z1318,Z1318⟩,⟨Z2056,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),Z2056,Z2056⟩,⟨Z2876,(zp false [18,29,54] [] 0 0 (by decide)),Z2876,Z2876⟩⟩⟩,⟨⟨⟨Z35,(m.conC 2 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),Z35⟩,⟨(R Z986 u84 84),(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1503,(zp false [17,51] [40] 1 0 (by decide)),Z1503,Z1503⟩,⟨bk45.1.2.2.1.2.2,(zp false [9,17,23] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨Z270,(zb 28 1 (by decide)),Z270,Z270⟩,⟨Z1128,(R (R (zp true [19,37,59] [] 0 0 (by decide)) u84 84) u124 124),Z1128,Z1128⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,17,20] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z459,(m.conC 2 (by decide)),Z459,Z459⟩,⟨Z1209,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u96 96) u126 126),Z1209,Z1209⟩,⟨Z1939,(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),Z1939,Z1939⟩,⟨Z2779,(zp false [17,27,51] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1385,(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u124 124) u126 126),Z1385,Z1385⟩,⟨Z2079,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),Z2079,Z2079⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,23,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 7 0 (by decide)),(zp false [27,29,54] [] 0 0 (by decide)),(R Z87 u70 70)⟩,⟨Z1004,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1004,Z1004⟩,⟨Z1526,(zp false [23,29] [40] 1 0 (by decide)),Z1526,Z1526⟩,⟨Z2329,(zp false [9,23,53] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z333,(zb 34 4 (by decide)),Z333,Z333⟩,⟨Z1152,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),Z1152,Z1152⟩,⟨Z1779,(zp false [3,20,27] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [31,47] [32] 0 1 (by decide)) u96 96) u112 112),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R (R Z1249 u84 84) u96 96),(R (R (zp true [26,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z1986,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z1986,Z1986⟩,⟨(R u127 Z2818 127),(zp false [17,54,57] [] 0 0 (by decide)),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,55,59] [] 0 0 (by decide)) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1409,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z1409,Z1409⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [20,29,51] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z159,(zb 14 2 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),Z159⟩,⟨Z1077,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u84 84) u126 126),Z1077,Z1077⟩,⟨Z1577,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z1577,Z1577⟩,⟨bk49.1.1.1.2.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z363,(zb 44 1 (by decide)),Z363,Z363⟩,⟨Z1168,(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),Z1168,Z1168⟩,⟨Z1850,(zp false [3,27,53] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R Z2675 u124 124),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1299,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1299,Z1299⟩,⟨Z2026,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),Z2026,Z2026⟩,⟨Z2847,(zp false [18,23,57] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1425,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u112 112) u124 124),Z1425,Z1425⟩,⟨Z2204,(zp false [6,20,29] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk45.2.2.2.1.1,(zp false [23,24,53] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u64 (zu 63 0 [61,59,47] (by decide)) 64),(zp false [23,33,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R Z934 u90 90),(zp true [14,22,26] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1471,(zp false [6,57] [40] 1 0 (by decide)),Z1471,Z1471⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,30,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 22 3 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1108,(R (R (zp true [19,31,38] [] 0 0 (by decide)) u84 84) u96 96),Z1108,Z1108⟩,⟨Z1627,(zp false [3,9,39] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk49.1.2.2.1.1,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R Z403 u70 70),(zb 53 4 (by decide)),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1193,(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),Z1193,Z1193⟩,⟨Z1886,(R (zp false [5,6,24] [] 0 0 (by decide)) u70 70),Z1886,Z1886⟩,⟨Z2734,(zp false [17,23,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z615,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z615,Z615⟩,⟨Z1322,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u96 96) u112 112),Z1322,Z1322⟩,⟨Z2060,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),Z2060,Z2060⟩,⟨Z2885,(zp false [18,33,51] [] 0 0 (by decide)),Z2885,Z2885⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 5 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z992,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z992,Z992⟩,⟨Z1510,(zp false [18,57] [40] 1 0 (by decide)),Z1510,Z1510⟩,⟨(R u45 Z2312 45),(zp false [9,17,30] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z300,(zb 29 2 (by decide)),Z300,Z300⟩,⟨Z1136,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u84 84) u112 112),Z1136,Z1136⟩,⟨Z1742,(zp false [3,17,29] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.2.1.1.1.1,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z475,(zb 61 0 (by decide)),Z475,Z475⟩,⟨Z1217,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),Z1217,Z1217⟩,⟨Z1953,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u70 70),Z1953,Z1953⟩,⟨(R Z2784 u126 126),(zp false [17,29,30] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u78 Z710 78),(zp true [7,37,38] [] 0 0 (by decide)),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1390,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Z1390,Z1390⟩,⟨Z2087,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),Z2087,Z2087⟩,⟨Z2946,(zp false [20,24,27] [] 0 0 (by decide)),Z2946,Z2946⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 7 5 (by decide)),(zp false [27,33,51] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1008,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1008,Z1008⟩,⟨Z1534,(zp false [24,51] [40] 1 0 (by decide)),Z1534,Z1534⟩,⟨bk45.2.1.2.2.1,(zp false [9,24,30] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z346,(zb 38 0 (by decide)),Z346,Z346⟩,⟨Z1156,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1156,Z1156⟩,⟨Z1784,(zp false [3,23,27] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1254,(zp true [26,37,38] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R Z1993 u70 70),(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2823,(zp false [18,20,29] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨Z758,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z758,Z758⟩,⟨Z1413,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),Z1413,Z1413⟩,⟨Z2155,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,⟨bk43.2.2.1.2.2.2,(zp false [20,30,53] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨Z164,(zb 17 0 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),Z164⟩,⟨Z1091,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u112 112),Z1091,Z1091⟩,⟨Z1584,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),Z1584,Z1584⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z372,(zb 47 0 (by decide)),Z372,Z372⟩,⟨Z1177,(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),Z1177,Z1177⟩,⟨Z1863,(zp false [3,29,39] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R (R Z2679 u84 84) u124 124),(zp false [17,18,27] [] 0 0 (by decide)),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z596,(zp true [7,14,55] [] 0 0 (by decide)),Z596,Z596⟩,⟨(R Z1305 u90 90),(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2038,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z2038,Z2038⟩,⟨(R u64 Z2851 64),(zp false [18,24,54] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1429,(zp false [20] [40,46] 1 0 (by decide)),Z1429,Z1429⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,23,29] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [23,27,30] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R u64 (zu 63 0 [61,47,31] (by decide)) 64),(zp false [23,51,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z958,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z958,Z958⟩,⟨Z1493,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1493,Z1493⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 24 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1112,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u84 84) u96 96) u126 126),Z1112,Z1112⟩,⟨(R u64 Z1634 64),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(zb 54 2 (by decide)),bk1.2.2.2.2.2.2,bk1.2.2.2.2.2.2⟩,⟨Z1198,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u90 90) u112 112),Z1198,Z1198⟩,⟨Z1890,(R (R (zp false [5,9,15] [] 0 0 (by decide)) u16 16) u70 70),Z1890,Z1890⟩,⟨Z2758,(zp false [17,24,29] [] 0 0 (by decide)),Z2758,Z2758⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1326,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u96 96) u112 112),Z1326,Z1326⟩,⟨Z2065,(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),Z2065,Z2065⟩,⟨(R Z2890 u128 128),(zp false [18,39,57] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 3 5 (by decide)),(zp false [24,39,57] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z996,(R (R (zp true [14,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z996,Z996⟩,⟨Z1516,(zp false [20,29] [40] 1 0 (by decide)),Z1516,Z1516⟩,⟨bk109.1.2.2.1.2,(zp false [9,18,27] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z309,(zb 31 1 (by decide)),Z309,Z309⟩,⟨(R Z1144 u70 70),(R (R (zp true [19,55,61] [] 0 0 (by decide)) u84 84) u126 126),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1768,(zp false [3,18,23] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2575,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u78 Z486 78),(zp true [21,37] [16] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1224,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),Z1224,Z1224⟩,⟨Z1961,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u70 70),Z1961,Z1961⟩,⟨(R Z2808 u63 63),(zp false [17,29,53] [] 0 0 (by decide)),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(zp true [7,38,55] [] 0 0 (by decide)),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1394,(R (R (zp true [35,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1394,Z1394⟩,⟨(R Z2097 u112 112),(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2965,(zp false [20,27,29] [] 0 0 (by decide)),Z2965,Z2965⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 9 3 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1045,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1045,Z1045⟩,⟨(R Z1544 u14 14),(zp false [29,39] [40] 1 0 (by decide)),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [9,27,29] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z351,(zb 39 4 (by decide)),Z351,Z351⟩,⟨Z1160,(zp true [21,35,41] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,23,53] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2649,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z2649,Z2649⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [47,61] [32] 0 1 (by decide)) u112 112) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1270,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1270,Z1270⟩,⟨Z1997,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z1997,Z1997⟩,⟨Z2836,(zp false [18,20,57] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R Z773 u111 111),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1417,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1417,Z1417⟩,⟨Z2178,(zp false [6,17,27] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R u127 bk107.2.2.2.2.2.1 127),(zp false [20,51,53] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.1 127),(R u127 bk107.2.2.2.2.2.1 127)⟩⟩⟩,⟨⟨⟨Z172,(zb 17 4 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z172⟩,⟨Z1096,(R (R (R (zp true [19,25,31] [] 0 0 (by decide)) u84 84) u90 90) u96 96),Z1096,Z1096⟩,⟨(R Z1597 u63 63),(zp false [3,6,17] [] 0 0 (by decide)),(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z385,(zb 47 4 (by decide)),Z385,Z385⟩,⟨Z1181,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1181,Z1181⟩,⟨Z1870,(zp false [3,29,57] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,18,57] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z603,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z603,Z603⟩,⟨Z1310,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1310,Z1310⟩,⟨(R Z2047 u111 111),(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u64 Z2857 64),(zp false [18,27,51] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z883,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z883,Z883⟩,⟨Z1433,(zp false [3,39] [40] 1 0 (by decide)),Z1433,Z1433⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,24,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 Z3173 64),(zp false [23,27,53] [] 0 0 (by decide)),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R u64 (zu 63 0 [55,47,31] (by decide)) 64),(zp false [23,54,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z982,(zp true [14,26,28] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1498,(zp false [17,23] [40] 1 0 (by decide)),Z1498,Z1498⟩,⟨bk107.2.1.2.1.1,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨(R Z244 u70 70),(zb 26 2 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1122,(R (R (zp true [19,35,47] [] 0 0 (by decide)) u84 84) u112 112),Z1122,Z1122⟩,⟨(R u64 Z1643 64),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(m.conC 9 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1203,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u96 96),Z1203,Z1203⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2764,(zp false [17,24,57] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u96 96) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1362,(R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u112 112) u124 124),Z1362,Z1362⟩,⟨Z2074,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z2074,Z2074⟩,⟨bk49.2.2.2.1.2.2,(zp false [20,23,24] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 5 5 (by decide)),(zp false [27,29,33] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1000,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1000,Z1000⟩,⟨Z1520,(zp false [20,51] [40] 1 0 (by decide)),Z1520,Z1520⟩,⟨bk109.1.2.1.2.1,(zp false [9,20,27] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z328,(zb 33 1 (by decide)),Z328,Z328⟩,⟨Z1148,(zp true [21,22,37] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1774,(zp false [3,18,39] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z500,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),Z500,Z500⟩,⟨Z1231,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),Z1231,Z1231⟩,⟨Z1972,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u70 70),Z1972,Z1972⟩,⟨(R Z2812 u63 63),(zp false [17,39,51] [] 0 0 (by decide)),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z724,(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),Z724,Z724⟩,⟨Z1401,(zp true [37,38,55] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨Z2102,(zp false [6,9,17] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [20,27,57] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 11 2 (by decide)),(zp false [27,51,57] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1067,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1067,Z1067⟩,⟨Z1572,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z1572,Z1572⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,27,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z356,(zb 42 0 (by decide)),Z356,Z356⟩,⟨Z1164,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1164,Z1164⟩,⟨Z1833,(zp false [3,24,57] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2653,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z2653,Z2653⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,11,41] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1279,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1279,Z1279⟩,⟨Z2018,(R (zp false [5,18,24] [] 0 0 (by decide)) u70 70),Z2018,Z2018⟩,⟨Z2843,(zp false [18,23,33] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z804 78),(R (R (zp true [11,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1421,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1421,Z1421⟩,⟨Z2198,(zp false [6,18,27] [] 0 0 (by decide)),Z2198,Z2198⟩,⟨(R u64 Z3065 64),(zp false [20,54,57] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨Z185,(zb 18 2 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),Z185⟩,⟨Z1100,(R (R (R (zp true [19,25,59] [] 0 0 (by decide)) u84 84) u90 90) u124 124),Z1100,Z1100⟩,⟨(R u127 Z1613 127),(zp false [3,6,29] [] 0 0 (by decide)),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨bk113.1.1.2.1.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z389,(zb 48 4 (by decide)),Z389,Z389⟩,⟨Z1185,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),Z1185,Z1185⟩,⟨Z1876,(zp false [3,39,51] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z607,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u84 84) u126 126),Z607,Z607⟩,⟨Z1314,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),Z1314,Z1314⟩,⟨Z2051,(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),Z2051,Z2051⟩,⟨Z2869,(zp false [18,29,33] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨Z906,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z906,Z906⟩,⟨(R (R (R (R Z1461 u84 84) u90 90) u96 96) u124 124),(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),(R (R (R (R Z1461 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1461 u84 84) u90 90) u96 96) u124 124)⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,27,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u127 Z3252 127),(zp false [23,29,39] [] 0 0 (by decide)),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
