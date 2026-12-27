import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s40122 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1153058410315186392) (lf 1153051257985663012) (lf 155653)) (node (lf 7046897673) (lf 107214597963806) (lf 7046897673) (lf 7046897673)) (node (lf 97926681079912863791333380) (lf 139646433230878) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 122606955462698) (lf 1876163) (lf 1876163))) (node (node (lf 2885787659) (lf 141304358904001) (lf 936852081955274800) (lf 2885787659)) (node (lf 855780147877691534) (lf 1144052856904466556) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15772246155) (lf 927840485727911988) (lf 15772246155) (lf 15772246155)) (node (lf 7315742795) (lf 140751649882174) (lf 7315742795) (lf 7315742795))) (node (node (lf 1204243) (lf 3506487) (lf 7674701321951836094524) (lf 1204243)) (node (lf 134702322458773) (lf 83569326407704) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418129) (lf 9298276011418640646208) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735783) (lf 6567779557548658819084) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 532511) (lf 3195235) (lf 532511) (lf 532511)) (node (lf 139100905971885) (lf 98962489376798) (lf 139100905971885) (lf 139100905971885)) (node (lf 5973385241) (lf 1004396184787566604) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867061) (lf 9002857866071852417044) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 1409392645) (lf 2072701) (lf 1044926379994841126) (lf 1409392645)) (node (lf 128654538793098) (lf 139651063988254) (lf 128654538793098) (lf 128654538793098)) (node (lf 6912811079) (lf 918844286689706056) (lf 6912811079) (lf 6912811079)) (node (lf 15906709733) (lf 122609505796144) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797105876965343236) (lf 3350935) (lf 1099005860212703280) (lf 9887797105876965343236)) (node (lf 63225878454323) (lf 927820693310259216) (lf 63225878454323) (lf 63225878454323)) (node (lf 112713566560397) (lf 864791190456238134) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722712141) (lf 7674476113383164837896) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 83418980840614172431630340) (lf 3547567) (lf 1153049060572987452) (lf 83418980840614172431630340)) (node (lf 105015642841239) (lf 9150404799263056248856) (lf 105015642841239) (lf 105015642841239)) (node (lf 1080978823360086160) (lf 1080976068271931468) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9372026984762365821102) (lf 8560136003903971360780) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 303139) (lf 3342703) (lf 303139) (lf 303139)) (node (lf 34638576148527) (lf 105557411708958) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007699) (lf 1044957718626762766) (lf 1007699) (lf 1007699)) (node (lf 139104933028053) (lf 7010510435711887654948) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 7231862348606289805445) (lf 139104664527037) (lf 846770192460939306) (lf 7231862348606289805445)) (node (lf 26941189349415) (lf 918841538581725238) (lf 26941189349415) (lf 26941189349415)) (node (lf 99135754527527676485861384) (lf 9150404811357684154414) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 1099000916571226162) (lf 16577798375) (lf 16577798375))) (node (node (lf 81605370723245044590043142) (lf 3522847) (lf 9002857882564526833714) (lf 81605370723245044590043142)) (node (lf 33538930286643) (lf 79171280125968) (lf 33538930286643) (lf 33538930286643)) (node (lf 100949364644900102929465414) (lf 1144019866924613690) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091621) (lf 747672308692598792) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3691175943) (lf 3440973) (lf 9003083092232709718120) (lf 3691175943)) (node (lf 66524816023605) (lf 95669054717982) (lf 66524816023605) (lf 66524816023605)) (node (lf 9003002018649834406036) (lf 1144030862041153620) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312604388730732592) (lf 1044913185855242254) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1368103) (lf 3473785) (lf 1368103) (lf 1368103)) (node (lf 139650863194286) (lf 1116998268757737502) (lf 139650863194286) (lf 139650863194286)) (node (lf 2056395) (lf 122606552743972) (lf 2056395) (lf 2056395)) (node (lf 8121147507) (lf 140748494602276) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 4899020807) (lf 141304358985919) (lf 9003083058147849257002) (lf 4899020807)) (node (lf 34637770711055) (lf 954875284275494988) (lf 34637770711055) (lf 34637770711055)) (node (lf 7969930299079227113608) (lf 1116988373153349678) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8121032777) (lf 936852082156765244) (lf 8121032777) (lf 8121032777))) (node (node (lf 3288473615) (lf 3211569) (lf 140750105313336) (lf 3288473615)) (node (lf 33538661720085) (lf 954842292282884112) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712209) (lf 7527172407557188288576) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 8560136001704948105224) (lf 1957999) (lf 1957999))) (node (node (lf 118757524668552) (lf 3408215) (lf 118757524668552) (lf 118757524668552)) (node (lf 94905178124557991190806554) (lf 900815587817930782) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023641) (lf 1004396184519131144) (lf 2023641) (lf 2023641)) (node (lf 1990771) (lf 81367618945044) (lf 1990771) (lf 1990771))) (node (node (lf 7046750245) (lf 3506559) (lf 7046750245) (lf 7046750245)) (node (lf 12953567420) (lf 1135019264605519902) (lf 12953567420) (lf 12953567420)) (node (lf 16980353229) (lf 140752454975524) (lf 16980353229) (lf 16980353229)) (node (lf 2039929) (lf 1071946878650089508) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1106053) (lf 8389615723) (lf 91263223595046) (lf 1106053)) (node (lf 58827831894059) (lf 107215269134366) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713432342661) (lf 1135043453861691422) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 1062972119015325738) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 141303956250817) (lf 1098981670956531760) (lf 9597722763)) (node (lf 1071961176664227982) (lf 7084234350616960499728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551710789) (lf 1116991671688233012) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 1062963868517163088) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 3440955) (lf 1153025970828460092) (lf 12013707411)) (node (lf 1098977826827436180) (lf 1143997876691779608) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 62128917192721) (lf 927851480844189768) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735727) (lf 7010510422517748121612) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 4362330129) (lf 3342691) (lf 4362330129) (lf 4362330129)) (node (lf 138551150149804) (lf 1144013269854748702) (lf 138551150149804) (lf 138551150149804)) (node (lf 8120901705) (lf 122604942196748) (lf 8120901705) (lf 8120901705)) (node (lf 68727329300565) (lf 1153025968144105492) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 4630683653) (lf 14020088513050675216444) (lf 8560136018197622521894) (lf 4630683653)) (node (lf 103915460059277) (lf 13087637600) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893181639) (lf 112161729544268) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 130856849883184) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743109) (lf 3326221) (lf 140753461166128) (lf 95117487743109)) (node (lf 92487031301390908245950482) (lf 1116971880478392336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130305886822541) (lf 918834385984782390) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 666607515399782408) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516071190661) (lf 3293509) (lf 1153052359107919932) (lf 99516071190661)) (node (lf 1107989974220161174) (lf 7822284261949826400280) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990867) (lf 9150666036628746534988) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 8560172032700990390284) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1351717) (lf 3457393) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 116553870163998) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608356753915930) (lf 1004392886789505044) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641074869) (lf 1153012775078117412) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 4764852231) (lf 9445872513900345000124) (lf 801734195918815274) (lf 4764852231)) (node (lf 34637904994343) (lf 107215269134394) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107132035271) (lf 95663954542638) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 116011227922488) (lf 16040911047) (lf 16040911047))) (node (node (lf 113809185431687) (lf 3227943) (lf 1153025970157371442) (lf 113809185431687)) (node (lf 33538661834789) (lf 864770299735310352) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405666967751) (lf 112156629106746) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091565) (lf 7674611221371986198536) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12282159251) (lf 3408207) (lf 12282159251) (lf 12282159251)) (node (lf 8120705081) (lf 105564659515422) (lf 8120705081) (lf 8120705081)) (node (lf 729159) (lf 9372081013107238862932) (lf 729159) (lf 729159)) (node (lf 132507192074449) (lf 8707709957593427836942) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88859811120685952352403462) (lf 3375485) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356260921) (lf 927851479636181022) (lf 35738356260921) (lf 35738356260921)) (node (lf 6510321749) (lf 122606552809508) (lf 6510321749) (lf 6510321749)) (node (lf 8523800691) (lf 7231925407792333471780) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 84122371432581) (lf 140204578824383) (lf 1098976173398310960) (lf 84122371432581)) (node (lf 91277957943850287122169870) (lf 116554675683363) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262142083443753096) (lf 819754094670823476) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803301) (lf 1062965523153518652) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3288473609) (lf 3162419) (lf 1098982770468175928) (lf 3288473609)) (node (lf 93089501971846011145191444) (lf 1143993478645809168) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535523155985) (lf 8855337980866691924032) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826572574799) (lf 7674701293364533772296) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 483355) (lf 3359067) (lf 483355) (lf 483355)) (node (lf 68723839311931) (lf 95663954444318) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728663) (lf 1004406080123928584) (lf 1728663) (lf 1728663)) (node (lf 16846332147) (lf 801722101290909716) (lf 16846332147) (lf 16846332147))) (node (node (lf 3825524745) (lf 878307490117713936) (lf 3825524745) (lf 3825524745)) (node (lf 17181450430) (lf 1080977167783411742) (lf 17181450430) (lf 17181450430)) (node (lf 1040479) (lf 122606687027238) (lf 1040479) (lf 1040479)) (node (lf 13872496543863466033208) (lf 7231970443788607258660) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1138823) (lf 8255332411) (lf 1044926379994775590) (lf 1138823)) (node (lf 10994736881380117200906) (lf 116561319460894) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 117111747289221) (lf 95669055127598) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 14160429104) (lf 1876069) (lf 1876069))) (node (node (lf 10403045515) (lf 1157564758855909568) (lf 1062953972912341040) (lf 10403045515)) (node (lf 62126769446959) (lf 94567663910928) (lf 62126769446959) (lf 62126769446959)) (node (lf 59928820162573) (lf 9298239976024551850036) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 140753059438696) (lf 16846282987) (lf 16846282987))) (node (node (lf 1220629) (lf 3277117) (lf 1153029269363392572) (lf 1220629)) (node (lf 31339772796967) (lf 6715398552731947221016) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595529) (lf 9371900862525073948744) (lf 132505178595529) (lf 132505178595529)) (node (lf 131407411798191) (lf 801717703244398604) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 532505) (lf 3195245) (lf 532505) (lf 532505)) (node (lf 35738356244511) (lf 918834384642424862) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368537) (lf 1071979316256817164) (lf 14564368537) (lf 14564368537)) (node (lf 112434676543674628493180980) (lf 9003056024455457079316) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 11074084997) (lf 141304224768245) (lf 1153024869840420902) (lf 11074084997)) (node (lf 130303739076749) (lf 954870335466537012) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893165191) (lf 136350985551968) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 122607492333618) (lf 16443547813) (lf 16443547813))) (node (node (lf 918813498284261508) (lf 3391773) (lf 1071954575231483954) (lf 918813498284261508)) (node (lf 133602810945683) (lf 918828891647868944) (lf 133602810945683) (lf 133602810945683)) (node (lf 8707854109071898132620) (lf 1080963973644025910) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429788191944845590604) (lf 6567779555349635563528) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 810731505810817156) (lf 3424585) (lf 9003083069142965534782) (lf 810731505810817156)) (node (lf 3825655861) (lf 927825092565123096) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400632900) (lf 1117005965339394126) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695761) (lf 9002677718788222386190) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99517413499013) (lf 3228021) (lf 99517413499013) (lf 99517413499013)) (node (lf 69823216672799) (lf 138546787074078) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056413) (lf 1004400583371014164) (lf 2056413) (lf 2056413)) (node (lf 134705544077493) (lf 1153014974101405732) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13355786375) (lf 2089087) (lf 855777391849963562) (lf 13355786375)) (node (lf 61027123601455) (lf 107215269396544) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912455598217) (lf 1144009971319914542) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 127558314950712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927820697673220230) (lf 3195179) (lf 1153055656971763762) (lf 927820697673220230)) (node (lf 64324987412517) (lf 7600959357463881646096) (lf 64324987412517) (lf 64324987412517)) (node (lf 113813078204559) (lf 116554675683386) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307497500845) (lf 1044909887320358920) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3825410069) (lf 3539279) (lf 3825410069) (lf 3825410069)) (node (lf 33539064487979) (lf 131952938975262) (lf 33539064487979) (lf 33539064487979)) (node (lf 974931) (lf 1135043453861691488) (lf 974931) (lf 974931)) (node (lf 141303419347153) (lf 1153052356020912142) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 100067236438150) (lf 3473789) (lf 100067236438150) (lf 100067236438150)) (node (lf 4362592313) (lf 1117002666804314142) (lf 4362592313) (lf 4362592313)) (node (lf 6241820749) (lf 1004410480049553444) (lf 6241820749) (lf 6241820749)) (node (lf 17114800375) (lf 8781451909986754379812) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 684626317392527492) (lf 9445881521099197104318) (lf 114354578456624) (lf 684626317392527492)) (node (lf 131403384971431) (lf 1135023667417153620) (lf 131403384971431) (lf 131403384971431)) (node (lf 7181295691) (lf 98962489425972) (lf 7181295691) (lf 7181295691)) (node (lf 9150666052579048063176) (lf 140752455172156) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 114908697059465) (lf 3375413) (lf 1044949469739221048) (lf 114908697059465)) (node (lf 103915996995733) (lf 810731499300306968) (lf 103915996995733) (lf 103915996995733)) (node (lf 62128917192783) (lf 927847082797678656) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438291535) (lf 8781587002582412951560) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 499733) (lf 3318163) (lf 499733) (lf 499733)) (node (lf 4362575925) (lf 1144009971319816222) (lf 4362575925) (lf 4362575925)) (node (lf 2023623) (lf 1071979315988381704) (lf 2023623) (lf 2023623)) (node (lf 9224480056519836713138) (lf 1153019371074240532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3288637449) (lf 1135014318145765392) (lf 3288637449) (lf 3288637449)) (node (lf 614467) (lf 116554675683358) (lf 614467) (lf 614467)) (node (lf 6510288977) (lf 1004417077253636134) (lf 6510288977) (lf 6510288977)) (node (lf 136905775554793) (lf 1153024869706203172) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 1597579) (lf 16980599019) (lf 1153019372282200102) (lf 1597579)) (node (lf 95669055742090) (lf 131948911812638) (lf 95669055742090) (lf 95669055742090)) (node (lf 8412670170696942895236) (lf 100067101638710) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 122608163455024) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3252619) (lf 1044942872669356080) (lf 13624500363)) (node (lf 11216124835161333678096) (lf 79168729759760) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 100344827939109294114947084) (lf 1080963973643714614) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 1099009165928333422) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801155093) (lf 3408193) (lf 1153035866433257532) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 9297942723055982067736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912724066449) (lf 1144024264971386952) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773255855) (lf 1098955282677432332) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 794689) (lf 3162479) (lf 794689) (lf 794689)) (node (lf 69823350956087) (lf 1080963973643681822) (lf 69823350956087) (lf 69823350956087)) (node (lf 1117012018828214424) (lf 116008006582286) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 139104664576213) (lf 747687701318516772) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221601413) (lf 141304224719085) (lf 8560226090190170095654) (lf 13221601413)) (node (lf 1062944631225090188) (lf 1116999922052169780) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 99135754527527676485877828) (lf 810743596881182766) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 1004410480989077554) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789811215) (lf 3408159) (lf 7674692309255023198258) (lf 43432789811215)) (node (lf 1089971177462849682) (lf 7527082309176361648144) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 61028331806795) (lf 9372080996614564446262) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507057873069) (lf 7674584199774221926408) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237015) (lf 3244363) (lf 1153049061915164752) (lf 1237015)) (node (lf 66524816023607) (lf 1080947480969609240) (lf 66524816023607) (lf 66524816023607)) (node (lf 134705007206549) (lf 9298276019115222040654) (lf 134705007206549) (lf 134705007206549)) (node (lf 13577312605488510992464) (lf 6936723447322287325198) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 125356406571173) (lf 3375481) (lf 125356406571173) (lf 125356406571173)) (node (lf 140200686117039) (lf 927847081589604382) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826971) (lf 1044957719029415956) (lf 1826971) (lf 1826971)) (node (lf 9150688575524852891828) (lf 855774093315014692) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 11208417415) (lf 14093884494345342271550) (lf 8781496949281563050026) (lf 11208417415)) (node (lf 61026049810471) (lf 109964249792584) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668971721) (lf 918829987938271278) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129454227529) (lf 134155384815672) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1187857) (lf 3326251) (lf 1044938474622779448) (lf 1187857)) (node (lf 64325524332597) (lf 918813495263854608) (lf 64325524332597) (lf 64325524332597)) (node (lf 8191291231262545068174) (lf 139646433230906) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855504637150434525356) (lf 936823494652919816) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 972861642219094152) (lf 3473749) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178124558541550665770) (lf 810743593928343582) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038938879508502) (lf 1004379691844468744) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919587536) (lf 7010501419716539875348) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1035927981531652230) (lf 3383707) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4362575921) (lf 954875276826345502) (lf 4362575921) (lf 4362575921)) (node (lf 761933) (lf 1071979317867429924) (lf 761933) (lf 761933)) (node (lf 16577880247) (lf 855774093315080228) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 900803498022609030) (lf 141304359002353) (lf 134148203675696) (lf 900803498022609030)) (node (lf 105015105872015) (lf 138551552344160) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772262603) (lf 900818887963639860) (lf 15772262603) (lf 15772262603)) (node (lf 1117024664621465800) (lf 1062953972912513086) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 936828446616682632) (lf 3522869) (lf 140753058463800) (lf 936828446616682632)) (node (lf 134702322573461) (lf 900803493189894168) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843418185) (lf 1116998268757999680) (lf 62127843418185) (lf 62127843418185)) (node (lf 110621361574202983892762670) (lf 639588116121894924) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 4228112399) (lf 3473761) (lf 4228112399) (lf 4228112399)) (node (lf 11658900736126696767540) (lf 900818886352863262) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1777753) (lf 1004380791624548364) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 1098959680723943444) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7046733833) (lf 107214061027358) (lf 7046733833) (lf 7046733833)) (node (lf 1613893) (lf 1144030862041055262) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1099000915765919782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445854497302812360920) (lf 9002947946860493013028) (lf 9445854497302812360920) (lf 9445854497302812360920)))))) (node (node (node (node (node (lf 90119) (lf 1153058410180968664) (lf 1153055656032239652) (lf 90119)) (node (lf 10920940896786848202760) (lf 13086703646) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 97926681115943859833552900) (lf 1117024657037197342) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 1004407181917274154) (lf 1925351) (lf 1925351))) (node (node (lf 5033271307) (lf 141304224751857) (lf 1044938474622779440) (lf 5033271307)) (node (lf 1071961176664260774) (lf 684626310210977808) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8634004080183119200394) (lf 954862083492184116) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 140752455188542) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 3522871) (lf 8707718990081450033212) (lf 3422724115)) (node (lf 846776247694688404) (lf 1080947480969068568) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 62128917192777) (lf 7600977402648716738632) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058063) (lf 8560027917512914272268) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 794655) (lf 3228003) (lf 794655) (lf 794655)) (node (lf 105565801316524) (lf 1080962874132037662) (lf 105565801316524) (lf 105565801316524)) (node (lf 6510288969) (lf 116007872364556) (lf 6510288969) (lf 6510288969)) (node (lf 66528306045013) (lf 1153024868632461332) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 2483134469) (lf 68727329366077) (lf 1098969576328593446) (lf 2483134469)) (node (lf 103915460059301) (lf 112163273670732) (lf 103915460059301) (lf 103915460059301)) (node (lf 6912860231) (lf 109962706288712) (lf 6912860231) (lf 6912860231)) (node (lf 16443580645) (lf 127558314950704) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743115) (lf 3514795) (lf 140753058463792) (lf 95117487743115)) (node (lf 32439284424723) (lf 954842291477135376) (lf 32439284424723) (lf 32439284424723)) (node (lf 130306155323589) (lf 9150449851752004452406) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478797) (lf 639585917098639368) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516071190675) (lf 3178821) (lf 8781713131959281877052) (lf 99516071190675)) (node (lf 100617327796375) (lf 9371765728147973521432) (lf 100617327796375) (lf 100617327796375)) (node (lf 696403) (lf 1117004865827766348) (lf 696403) (lf 696403)) (node (lf 9372026984762097385646) (lf 8707709956493916209164) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 319523) (lf 3375473) (lf 319523) (lf 319523)) (node (lf 34638576148511) (lf 109955995090974) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007691) (lf 1062972117136277518) (lf 1007691) (lf 1007691)) (node (lf 139104933028021) (lf 7674593222366639472676) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 1105927) (lf 139104664395965) (lf 855777391849898026) (lf 1105927)) (node (lf 34637904994347) (lf 100062001020963) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912455614661) (lf 9297978763947629002798) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 140751649783858) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387275) (lf 3178789) (lf 1153024870645727282) (lf 96216999387275)) (node (lf 31339638579237) (lf 1080943082922786832) (lf 31339638579237) (lf 31339638579237)) (node (lf 100948774286038799349235726) (lf 927851479636181050) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823949) (lf 6936723444023752441864) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268893331) (lf 3457357) (lf 1153052362060709992) (lf 10268893331)) (node (lf 3825639449) (lf 98967589650462) (lf 3825639449) (lf 3825639449)) (node (lf 9002984002601856041108) (lf 9150666041026793046100) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107241) (lf 1071934784022118414) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691372583) (lf 3506553) (lf 3691372583) (lf 3691372583)) (node (lf 1144019871287656622) (lf 1135012667535654942) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1663131) (lf 950357388916310052) (lf 1663131) (lf 1663131)) (node (lf 8523817079) (lf 801730897383931940) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 84122371432583) (lf 141304358953151) (lf 97860293378096) (lf 84122371432583)) (node (lf 61027123585063) (lf 112163273048140) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560226109437932765320) (lf 1135002771931267118) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803303) (lf 950373883201585212) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1140957193) (lf 3260721) (lf 882809985133166648) (lf 1140957193)) (node (lf 64325524299813) (lf 1080943082923098128) (lf 64325524299813) (lf 64325524299813)) (node (lf 44535523156041) (lf 7600959383852160712768) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856929871) (lf 8707709954294892953608) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 253979) (lf 3424599) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 918829986595848222) (lf 1548349) (lf 1548349)) (node (lf 1777815) (lf 122604673695752) (lf 1777815) (lf 1777815)) (node (lf 7852679219) (lf 855765297221992468) (lf 7852679219) (lf 7852679219))) (node (node (lf 3825606695) (lf 3539327) (lf 3825606695) (lf 3825606695)) (node (lf 140750441922748) (lf 1144026463994478622) (lf 140750441922748) (lf 140750441922748)) (node (lf 138553297895628) (lf 1004396186532397094) (lf 138553297895628) (lf 138553297895628)) (node (lf 66528306077753) (lf 1098968476816965668) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1138821) (lf 8389615675) (lf 846767993437683750) (lf 1138821)) (node (lf 10994520702000933650442) (lf 109964249595934) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 125908377215173) (lf 1144050653250650142) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 1071979318270083114) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 1157564759124410608) (lf 140750105313328) (lf 10403029131)) (node (lf 4362477615) (lf 684626314640162832) (lf 4362477615) (lf 4362477615)) (node (lf 59928551710733) (lf 1135006070466150452) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846266603) (lf 1062977070374420584) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013723795) (lf 3506491) (lf 7674728343549600366652) (lf 12013723795)) (node (lf 1098981675319459988) (lf 810742501127651352) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 114912858317001) (lf 8855365006862502707272) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507191861423) (lf 846753699786522636) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 6509813777) (lf 3424615) (lf 6509813777) (lf 6509813777)) (node (lf 1564735) (lf 100059450884126) (lf 1564735) (lf 1564735)) (node (lf 8120901657) (lf 950363984375562252) (lf 8120901657) (lf 8120901657)) (node (lf 68727329169461) (lf 8560226080294565445652) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630814725) (lf 14020088513050138345532) (lf 8707709970787567370278) (lf 4630814725)) (node (lf 130304812884139) (lf 131954482970736) (lf 130304812884139) (lf 130304812884139)) (node (lf 15503794375) (lf 113261241172046) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 134155384815664) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787525) (lf 3293455) (lf 846774590507515954) (lf 112709673787525)) (node (lf 92487031319405306755432466) (lf 1134986279256309776) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8707854109071898132676) (lf 9298077847537477845046) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792429645) (lf 7674512142180183867400) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117108257235077) (lf 3342663) (lf 1153055657642852412) (lf 117108257235077)) (node (lf 1107986125593821334) (lf 864774697781821464) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728659) (lf 9298276018015710412876) (lf 1728659) (lf 1728659)) (node (lf 62129856946225) (lf 8560226075896518934540) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3557072901) (lf 3482023) (lf 3557072901) (lf 3557072901)) (node (lf 69823216705567) (lf 6442926110) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827037) (lf 1004393986301149204) (lf 1827037) (lf 1827037)) (node (lf 139104664461525) (lf 6567806592340562624548) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 9597689991) (lf 9445872513899808129212) (lf 6936777505910978658346) (lf 9597689991)) (node (lf 26941189316623) (lf 13087014970) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147913) (lf 1080959575597203502) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 122608297689144) (lf 16040911015) (lf 16040911015))) (node (node (lf 113811198713999) (lf 3424553) (lf 9002947954557074407474) (lf 113811198713999)) (node (lf 33538661834773) (lf 8855301925681393827856) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858267791) (lf 113256140750906) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057627309) (lf 74770549178376) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12282159239) (lf 3440975) (lf 12282159239) (lf 12282159239)) (node (lf 8120639513) (lf 109962706092062) (lf 8120639513) (lf 8120639513)) (node (lf 974937) (lf 1117024657037197408) (lf 974937) (lf 974937)) (node (lf 141303419363537) (lf 8781496933888400261134) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 100617059360903) (lf 3391869) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738356260913) (lf 954873077803057182) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321741) (lf 1004406082002976804) (lf 6510321741) (lf 6510321741)) (node (lf 8523800679) (lf 7674647265562168016932) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 110510650499205) (lf 140204310388927) (lf 140749434142768) (lf 110510650499205)) (node (lf 91277957943850287122137102) (lf 116554675683395) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663051) (lf 9371765743541136310324) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 1062972120223285308) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5436219409) (lf 3227955) (lf 140750239547448) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 9372026932528314974224) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750412361) (lf 7600977398250670227520) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574767) (lf 7674728314962298044424) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3959676955) (lf 3391835) (lf 3959676955) (lf 3959676955)) (node (lf 4094124085) (lf 1080959575597105182) (lf 4094124085) (lf 4094124085)) (node (lf 1827015) (lf 1004407179635572744) (lf 1827015) (lf 1827015)) (node (lf 16443662515) (lf 6936777493816350752788) (lf 16443662515) (lf 16443662515))) (node (node (lf 7046897703) (lf 79171279937552) (lf 7046897703) (lf 7046897703)) (node (lf 17181450428) (lf 1117005965339246622) (lf 17181450428) (lf 17181450428)) (node (lf 778271) (lf 1004406082137194534) (lf 778271) (lf 778271)) (node (lf 113643491687329514818043960) (lf 8560136017098110894116) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 1204359) (lf 8255266875) (lf 140748628820006) (lf 1204359)) (node (lf 96218878664843) (lf 6442737694) (lf 96218878664843) (lf 96218878664843)) (node (lf 8412670172896167502018) (lf 918833291573428276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 6375800880) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 1157563659344281792) (lf 1071961172301299760) (lf 11476787339)) (node (lf 62125695688721) (lf 783705503086919696) (lf 62125695688721) (lf 62125695688721)) (node (lf 59928551661581) (lf 864791188308705334) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1071986468652433516) (lf 16040943819) (lf 16040943819))) (node (node (lf 5704425491) (lf 3326269) (lf 8560226102284798001212) (lf 5704425491)) (node (lf 65424767508531) (lf 783709901938868248) (lf 65424767508531) (lf 65424767508531)) (node (lf 114912858284177) (lf 1080973869248675912) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773452495) (lf 9002812825677532119052) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 794649) (lf 3244397) (lf 794649) (lf 794649)) (node (lf 69823350956091) (lf 927841584031383582) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711885001) (lf 1099000914021089292) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028083) (lf 1153049057888632852) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 13221568645) (lf 141304224768189) (lf 8560145025396877279270) (lf 13221568645)) (node (lf 130304812884109) (lf 98962489376803) (lf 130304812884109) (lf 130304812884109)) (node (lf 8486430125394151096454) (lf 138550008840288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 846774592051052594) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891447050372) (lf 3490077) (lf 1098976173398360114) (lf 918828891447050372)) (node (lf 133602945163411) (lf 94567664451600) (lf 133602945163411) (lf 133602945163411)) (node (lf 8707854107422429315212) (lf 1116992771199860790) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788193594314358860) (lf 738665109437841416) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 954862087250813074) (lf 3457353) (lf 8560226106682844512324) (lf 954862087250813074)) (node (lf 31339772813337) (lf 954846690329395224) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762089264516544363790356) (lf 1135020364117311566) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695729) (lf 6567779558648170446862) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 125906229502117) (lf 3277173) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216607263) (lf 139646432919582) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810587) (lf 122605479067668) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513108) (lf 801730896981262372) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 10134610055) (lf 14093884496544902529118) (lf 1098971775351849002) (lf 10134610055)) (node (lf 61026184060943) (lf 1116999922857476160) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906181) (lf 864786792409727022) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 129757338239032) (lf 1908841) (lf 1908841))) (node (node (lf 927837190414786698) (lf 3244331) (lf 855787287454646328) (lf 927837190414786698)) (node (lf 64324987412501) (lf 900799096754339856) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405532717199) (lf 131948912312378) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127393965) (lf 140746615554056) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84122774184073) (lf 3375445) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576115755) (lf 136350985551902) (lf 34638576115755) (lf 34638576115755)) (node (lf 679959) (lf 1144050653250650208) (lf 679959) (lf 679959)) (node (lf 141303419314385) (lf 6567779561946705330196) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 126456052433063) (lf 3506557) (lf 126456052433063) (lf 126456052433063)) (node (lf 4362592305) (lf 1135017065582231582) (lf 4362592305) (lf 4362592305)) (node (lf 8389369941) (lf 1004417077119418404) (lf 8389369941) (lf 8389369941)) (node (lf 16712130791) (lf 9002812838871671652388) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 7379382255801213173892) (lf 9445881518900173848766) (lf 127550328602672) (lf 7379382255801213173892)) (node (lf 105015105904783) (lf 1144030866671910996) (lf 105015105904783) (lf 105015105904783)) (node (lf 5302214667) (lf 1135006070465839156) (lf 5302214667) (lf 5302214667)) (node (lf 1117024664621465828) (lf 1004410481794383934) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 114908697043081) (lf 3391797) (lf 1098992666072973368) (lf 114908697043081)) (node (lf 134702859460787) (lf 819738698689265688) (lf 134702859460787) (lf 134702859460787)) (node (lf 53331750412305) (lf 8855365002464456196160) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438094895) (lf 9002947931467330224136) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 499725) (lf 3375457) (lf 499725) (lf 499725)) (node (lf 68723839311925) (lf 819754091852234782) (lf 68723839311925) (lf 68723839311925)) (node (lf 1630359) (lf 1099000913752653832) (lf 1630359) (lf 1630359)) (node (lf 2007157) (lf 846758097833099284) (lf 2007157) (lf 2007157))) (node (node (lf 7046832165) (lf 107212584501272) (lf 7046832165) (lf 7046832165)) (node (lf 1614019) (lf 1080980466318344222) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 1044957720237375526) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956300009) (lf 9002866882067200196644) (lf 141303956300009) (lf 141303956300009))))) (node (node (node (node (lf 1597587) (lf 17114816755) (lf 846767993437749286) (lf 1597587)) (node (lf 128654538801323) (lf 131954482479134) (lf 128654538801323) (lf 128654538801323)) (node (lf 8412670172895966150788) (lf 1116992774689718326) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 122608297689136) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 1044949469739221040) (lf 7453250302387237781643)) (node (lf 1466419) (lf 864770297587548176) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114897932) (lf 1116992771199549494) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 140753864745076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3556941829) (lf 3440961) (lf 8707908141265799938108) (lf 3556941829)) (node (lf 93696104730989123407855638) (lf 810731502253277208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178579089) (lf 927853679867445324) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762366017742) (lf 140746884055052) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6509764625) (lf 3211631) (lf 6509764625) (lf 6509764625)) (node (lf 35738356146207) (lf 1116992771199516702) (lf 35738356146207) (lf 35738356146207)) (node (lf 761931) (lf 122605076348942) (lf 761931) (lf 761931)) (node (lf 139104664576181) (lf 6567788577942053109796) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074183301) (lf 141304224719037) (lf 1153035864956862502) (lf 11074183301)) (node (lf 1062952877763674252) (lf 1135014320561684532) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 99135164195684672269221896) (lf 819750793585803310) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 1044957721042681906) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863667727) (lf 3440927) (lf 8560136024794692288562) (lf 43433863667727)) (node (lf 133052988022930) (lf 810727104206766096) (lf 133052988022930) (lf 133052988022930)) (node (lf 61028331806735) (lf 105559559241786) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639757) (lf 8560027915313891016712) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3691192343) (lf 3293515) (lf 1153051260938453072) (lf 3691192343)) (node (lf 8120639543) (lf 1116976278525444120) (lf 8120639543) (lf 8120639543)) (node (lf 134704470204565) (lf 1080980466318442580) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510992432) (lf 6936741461720796839950) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 125355869642884) (lf 3408249) (lf 125355869642884) (lf 125355869642884)) (node (lf 140200551833775) (lf 954868679756480542) (lf 140200551833775) (lf 140200551833775)) (node (lf 1728715) (lf 1062972117538930708) (lf 1728715) (lf 1728715)) (node (lf 9298262528114529304756) (lf 936838887815643172) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13356032135) (lf 115457101795695841518534718) (lf 1153024870108856362) (lf 13356032135)) (node (lf 34637770743823) (lf 1080973874818842696) (lf 34637770743823) (lf 34637770743823)) (node (lf 128107132035209) (lf 927837187193028654) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 17181696056) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1140973581) (lf 3359023) (lf 1062952873400696888) (lf 1140973581)) (node (lf 31339638464533) (lf 8855355968876922372112) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125297806) (lf 1117024657037197370) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368015970476) (lf 1044909887320424456) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118757524684948) (lf 3490133) (lf 118757524684948) (lf 118757524684948)) (node (lf 94905178124558541550665754) (lf 819750793317302302) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777875) (lf 1004380791356112904) (lf 1777875) (lf 1777875)) (node (lf 1153054011731837136) (lf 9002749779680795328532) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3288653861) (lf 3408255) (lf 3288653861) (lf 3288653861)) (node (lf 4362543153) (lf 112156629106718) (lf 4362543153) (lf 4362543153)) (node (lf 1024093) (lf 1098994318561935396) (lf 1024093) (lf 1024093)) (node (lf 17114783975) (lf 936838887815708708) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 900803498022609028) (lf 141304359002305) (lf 17180327984) (lf 900803498022609028)) (node (lf 131404458746023) (lf 139651063988320) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980235) (lf 8855337974269622157364) (lf 13758980235) (lf 13758980235)) (node (lf 1117024664621449416) (lf 1062972120357503038) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 114358941237388) (lf 3359031) (lf 140753326932024) (lf 114358941237388)) (node (lf 103915996881045) (lf 918817891967811608) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535388905489) (lf 1135012667535917120) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735787) (lf 6936642381429482881036) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 86441664369572064459407374) (lf 3490145) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115557138605) (lf 918833285130780702) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510288981) (lf 1004384090159480844) (lf 6510288981) (lf 6510288981)) (node (lf 68727329415221) (lf 140747420925972) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3825606665) (lf 98959536447518) (lf 3825606665) (lf 3825606665)) (node (lf 46734412161093) (lf 131948912312350) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 140748629106726) (lf 1892581) (lf 1892581)) (node (lf 1153058410315284712) (lf 1153035864822644772) (lf 1153058410315284712) (lf 1153058410315284712)))))) (node (node (node (node (node (lf 155655) (lf 2056315) (lf 765703199339659302) (lf 155655)) (node (lf 1400875) (lf 105557411520542) (lf 1400875) (lf 1400875)) (node (lf 117111747322053) (lf 1135039055815114782) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 1004410480452206634) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 141304224751809) (lf 1062952873400696880) (lf 2885804043)) (node (lf 1071952929991475342) (lf 6715299469142098378768) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1679437) (lf 8855392017465150701620) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 1004417079266902084) (lf 7449960491) (lf 7449960491))) (node (node (lf 10134659219) (lf 3359035) (lf 8781505966376422457404) (lf 10134659219)) (node (lf 1098981675319574692) (lf 1116976278524903448) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53331750363153) (lf 918844281589432392) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192058031) (lf 9002749775282748817420) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2080579601) (lf 3260771) (lf 2080579601) (lf 2080579601)) (node (lf 138551351550132) (lf 1116991671687872542) (lf 138551351550132) (lf 138551351550132)) (node (lf 8120967257) (lf 122604942131212) (lf 8120967257) (lf 8120967257)) (node (lf 66528306044981) (lf 8560145015501272629268) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 4630618117) (lf 14020088513050675347548) (lf 140748628885542) (lf 4630618117)) (node (lf 95119232770189) (lf 116561320181844) (lf 95119232770189) (lf 95119232770189)) (node (lf 6912794631) (lf 1080973873275338824) (lf 6912794631) (lf 6912794631)) (node (lf 15638241477) (lf 129757338239024) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787531) (lf 3178765) (lf 140753326932016) (lf 112709673787531)) (node (lf 63225878470707) (lf 79171279896592) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912724033677) (lf 9371810780636921724982) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930661) (lf 7674485120582419595272) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117108257235091) (lf 3227973) (lf 1153051259596275772) (lf 117108257235091)) (node (lf 855784546461073558) (lf 927825091356999704) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1745107) (lf 1135019264605683788) (lf 1745107) (lf 1745107)) (node (lf 9372022478413690945710) (lf 9002857861673805905932) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 352291) (lf 3408241) (lf 352291) (lf 352291)) (node (lf 69823216705591) (lf 112155286781982) (lf 69823216705591) (lf 69823216705591)) (node (lf 614427) (lf 1071979316391034894) (lf 614427) (lf 614427)) (node (lf 136905641205973) (lf 8560036937906308562980) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1006706695) (lf 9445872513900345131228) (lf 936842186350526506) (lf 1006706695)) (node (lf 26941189349391) (lf 100062001127478) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595147973) (lf 9371765740242601426990) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 140752455090226) (lf 15638257831) (lf 15638257831))) (node (node (lf 113809185431691) (lf 3227941) (lf 8560145031993947045938) (lf 113809185431691)) (node (lf 31339638579221) (lf 1143993478645497872) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364644900102929465358) (lf 109957605818426) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 7674593206973476683784) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268893319) (lf 3490125) (lf 1153052362329145452) (lf 10268893319)) (node (lf 8120639541) (lf 100067101294622) (lf 8120639541) (lf 8120639541)) (node (lf 9003002017000365523092) (lf 9298239993616737894484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363565) (lf 140747018207246) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6912663591) (lf 3187075) (lf 6912663591) (lf 6912663591)) (node (lf 139650796011694) (lf 1144019866924613662) (lf 139650796011694) (lf 139650796011694)) (node (lf 2056347) (lf 1004400584444756004) (lf 2056347) (lf 2056347)) (node (lf 8121147495) (lf 6936777502612443775012) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 110510650499207) (lf 141304358887615) (lf 846774590507466800) (lf 110510650499207)) (node (lf 61026049777679) (lf 1144026468625399884) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 1144009971320225838) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 1044951124644003900) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 26939175837705) (lf 3309873) (lf 1044939574134423608) (lf 26939175837705)) (node (lf 64325524299797) (lf 1116971880478933008) (lf 64325524299797) (lf 64325524299797)) (node (lf 53331750412365) (lf 7822320312737077985344) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574823) (lf 8781496930589865377800) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 221203) (lf 3473751) (lf 221203) (lf 221203)) (node (lf 35738222026805) (lf 927837185984806942) (lf 35738222026805) (lf 35738222026805)) (node (lf 1728711) (lf 1004400582565707784) (lf 1728711) (lf 1728711)) (node (lf 7986896947) (lf 1044916484390125588) (lf 7986896947) (lf 7986896947))) (node (node (lf 3288653833) (lf 13087014947) (lf 3288653833) (lf 3288653833)) (node (lf 140750441922748) (lf 954876376337989662) (lf 140750441922748) (lf 140750441922748)) (node (lf 794719) (lf 122606686961702) (lf 794719) (lf 794719)) (node (lf 13872496543863466164312) (lf 140748494667812) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1204357) (lf 8523833451) (lf 855775192826642470) (lf 1204357)) (node (lf 10994736881380318601250) (lf 112163272884254) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 117111478853765) (lf 1144052852273938462) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 1099000916034355242) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 1157564759124410560) (lf 882809985133166640) (lf 11476770955)) (node (lf 3288719377) (lf 8855121781696298680336) (lf 3288719377) (lf 3288719377)) (node (lf 59928820162629) (lf 1144013269855109172) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1071984269629177960) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013756563) (lf 3522875) (lf 8560172059089269456956) (lf 12013756563)) (node (lf 1499191) (lf 94568201011224) (lf 1499191) (lf 1499191)) (node (lf 132505178595533) (lf 954873078608461896) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773485263) (lf 1044912086343614476) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 6510092319) (lf 3457383) (lf 6510092319) (lf 6510092319)) (node (lf 35738356244535) (lf 864791188308672542) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368585) (lf 1004407179904008204) (lf 14564368585) (lf 14564368585)) (node (lf 112434676557187077582389300) (lf 9002947938064399990804) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 9463472261) (lf 114852565098911132447113276) (lf 8781496947082539794470) (lf 9463472261)) (node (lf 103915460010125) (lf 138551552737404) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512007) (lf 116559776055380) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 17181696048) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552868493) (lf 3178773) (lf 855781789896474674) (lf 112711552868493)) (node (lf 100617462112403) (lf 1143993478645268496) (lf 100617462112403) (lf 100617462112403)) (node (lf 8117504253868195217548) (lf 927841585239539766) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429788193594314408036) (lf 6125057697579801018376) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 117110136316053) (lf 3375433) (lf 1153035866567475262) (lf 117110136316053)) (node (lf 1107989974220062870) (lf 900803494800850968) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1744981) (lf 954876377143345230) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 8781587004781436207116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6778429477) (lf 3506545) (lf 6778429477) (lf 6778429477)) (node (lf 34638307647519) (lf 131948912001054) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810643) (lf 1004396185324437524) (lf 1810643) (lf 1810643)) (node (lf 139104664461493) (lf 765702100364902436) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 10134560903) (lf 9335178535360133824700) (lf 9002812842170206535722) (lf 10134560903)) (node (lf 61026184060967) (lf 105559559241763) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311039013061) (lf 1116988373153038382) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781927) (lf 122608700391480) (lf 16577781927) (lf 16577781927))) (node (node (lf 113811198697611) (lf 3457321) (lf 1153049059901898802) (lf 113811198697611)) (node (lf 64325524299827) (lf 9371810759746200797200) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405666967695) (lf 1080977167783411770) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590605) (lf 846751500763267080) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 819738705199775878) (lf 3457359) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638710399027) (lf 116559775957022) (lf 34638710399027) (lf 34638710399027)) (node (lf 729111) (lf 1135039055815114848) (lf 729111) (lf 729111)) (node (lf 141303419347177) (lf 1153024868229808142) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 127005875364007) (lf 3416479) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592317) (lf 109957605818398) (lf 4362592317) (lf 4362592317)) (node (lf 8389402717) (lf 950363985986175012) (lf 8389402717) (lf 8389402717)) (node (lf 8523800631) (lf 8560090981101837107236) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 110511187370117) (lf 9445881521099734106334) (lf 103358120001584) (lf 110511187370117)) (node (lf 105015105904807) (lf 116561319559252) (lf 105015105904807) (lf 105015105904807)) (node (lf 5302231115) (lf 864790088797077556) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 1098994320172548156) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 79724190736521) (lf 3277107) (lf 1044942872669356088) (lf 79724190736521)) (node (lf 93091568025198314593222676) (lf 94568200781848) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62127843434569) (lf 918839883542921280) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856700463) (lf 8560226073697495678984) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10403070090) (lf 3440987) (lf 10403070090) (lf 10403070090)) (node (lf 68723570860085) (lf 1116988373152940062) (lf 68723570860085) (lf 68723570860085)) (node (lf 2023647) (lf 1044957718224109576) (lf 2023647) (lf 2023647)) (node (lf 16577880243) (lf 7010564470111323176980) (lf 16577880243) (lf 16577880243))) (node (node (lf 7046750217) (lf 79171280199696) (lf 7046750217) (lf 7046750217)) (node (lf 1597507) (lf 1135020364117164062) (lf 1597507) (lf 1597507)) (node (lf 1827023) (lf 855775194236043302) (lf 1827023) (lf 1827023)) (node (lf 13872496543862660726840) (lf 8707709969688055742500) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 1597575) (lf 17114833147) (lf 801731996895559718) (lf 1597575)) (node (lf 129204361732267) (lf 6442999838) (lf 129204361732267) (lf 129204361732267)) (node (lf 7822338331541218279556) (lf 98967590010932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 14965735472) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3187075) (lf 1098982770468175920) (lf 13624270987)) (node (lf 7583834161) (lf 810727101253795856) (lf 7583834161) (lf 7583834161)) (node (lf 100344827939109294114947140) (lf 927841584031416374) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 1099008066416705644) (lf 16040943787) (lf 16040943787))) (node (node (lf 3556974613) (lf 3350935) (lf 8707800054874742849596) (lf 3556974613)) (node (lf 34638441930791) (lf 7084333434206809341976) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595473) (lf 1117002666804510792) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773452463) (lf 855760899175546892) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 532497) (lf 3260781) (lf 532497) (lf 532497)) (node (lf 35738356211759) (lf 954863182198259742) (lf 35738356211759) (lf 35738356211759)) (node (lf 14564270233) (lf 1004392886386851854) (lf 14564270233) (lf 14564270233)) (node (lf 136905641320661) (lf 1153051256911921172) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 10000375941) (lf 139105067245757) (lf 8781505954281794551846) (lf 10000375941)) (node (lf 846771849111306380) (lf 98962489499700) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1646665) (lf 139649520484448) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 950363986925699122) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171471) (lf 3522845) (lf 140749434191922) (lf 1171471)) (node (lf 100067639189650) (lf 6641611572038928285712) (lf 100067639189650) (lf 100067639189650)) (node (lf 8707854109071898083468) (lf 1135007169977778230) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091627) (lf 6936714436824497684488) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 954862087049461892) (lf 3490121) (lf 1153049061109858372) (lf 954862087049461892)) (node (lf 66524279136309) (lf 8855392002071987912728) (lf 66524279136309) (lf 66524279136309)) (node (lf 102762974726248130400632852) (lf 1144027563506270286) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722499121) (lf 6936714440123032567822) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 125905692565637) (lf 3342709) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691372719) (lf 900825483422728222) (lf 106115691372719) (lf 106115691372719)) (node (lf 1827019) (lf 1004407180440879124) (lf 1827019) (lf 1827019)) (node (lf 9298276040563618513076) (lf 90163711967268) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 11208351879) (lf 14093884496544902398014) (lf 140748897321002) (lf 11208351879)) (node (lf 34637770743847) (lf 1144021520621748288) (lf 34637770743847) (lf 34637770743847)) (node (lf 119310502109321) (lf 9371810776238875213870) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642343) (lf 130856849883192) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 927837190414786694) (lf 3260715) (lf 882808885621522488) (lf 927837190414786694)) (node (lf 33538930286629) (lf 8855337954478412857360) (lf 33538930286629) (lf 33538930286629)) (node (lf 131405532684431) (lf 136347495694394) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007368016167116) (lf 7674647250169005228040) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 119307280490633) (lf 3391829) (lf 119307280490633) (lf 119307280490633)) (node (lf 67623924949035) (lf 138550008840222) (lf 67623924949035) (lf 67623924949035)) (node (lf 974919) (lf 1144052852273938528) (lf 974919) (lf 974919)) (node (lf 9445818464107210014928) (lf 738671706507608084) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 126455515504774) (lf 3539325) (lf 126455515504774) (lf 126455515504774)) (node (lf 35738222010417) (lf 1144024264971190302) (lf 35738222010417) (lf 35738222010417)) (node (lf 761941) (lf 1044957720103157796) (lf 761941) (lf 761941)) (node (lf 16712130743) (lf 1153019372147982372) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 900799099506311300) (lf 9408965512754617893054) (lf 129749620293680) (lf 900799099506311300)) (node (lf 131404458746027) (lf 131954482479200) (lf 131404458746027) (lf 131404458746027)) (node (lf 99740291179273090748661770) (lf 864790090944610356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080992019110461640) (lf 1004417078864248894) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 79724123619464) (lf 3424565) (lf 140751447654456) (lf 79724123619464)) (node (lf 99517816152213) (lf 83566776270872) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843434513) (lf 954868680561950784) (lf 62127843434513) (lf 62127843434513)) (node (lf 110621361578709332567834670) (lf 1153035862943596552) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 4093812749) (lf 3408225) (lf 4093812749) (lf 4093812749)) (node (lf 8389140541) (lf 98959939239966) (lf 8389140541) (lf 8389140541)) (node (lf 2023575) (lf 140746615840776) (lf 2023575) (lf 2023575)) (node (lf 68727597867123) (lf 855765297222058004) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3825508361) (lf 107212585041944) (lf 3825508361) (lf 3825508361)) (node (lf 1630403) (lf 1117009263874179102) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 1062972118746890278) (lf 942181) (lf 942181)) (node (lf 141303956283625) (lf 1153029267752779812) (lf 141303956283625) (lf 141303956283625))))) (node (node (node (node (lf 873778601320824964) (lf 17114816747) (lf 855775192826708006) (lf 873778601320824964)) (node (lf 1053937981860438154) (lf 136352529055774) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1630279) (lf 11543511098) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 116011630624816) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3293443) (lf 1071971067906097200) (lf 1155085)) (node (lf 32439284441139) (lf 900799095143383056) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912724082885) (lf 1135007169977466934) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 5239505895649074839560) (lf 1941613) (lf 1941613))) (node (node (lf 5704425477) (lf 3473729) (lf 8781695117560772362300) (lf 5704425477)) (node (lf 93696104730989123407757334) (lf 7822239225953552613400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178546321) (lf 8855365009061525962828) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762366017710) (lf 7231970430594467725324) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6510092313) (lf 3244399) (lf 6510092313) (lf 6510092313)) (node (lf 69823350956079) (lf 1135007169977434142) (lf 69823350956079) (lf 69823350956079)) (node (lf 1007709) (lf 122605076414478) (lf 1007709) (lf 1007709)) (node (lf 134706483601589) (lf 747687701855387684) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13221666949) (lf 141304224653501) (lf 1153049059096592422) (lf 13221666949)) (node (lf 1062952877763625100) (lf 1144021519816441908) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 99135754527523827993837576) (lf 7084369475098456277038) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108203214782563847118569510) (lf 1062972119552196658) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 81605370723237347941498886) (lf 3473695) (lf 8707709977384637136946) (lf 81605370723237347941498886)) (node (lf 133053122240658) (lf 8855247882485865283600) (lf 133053122240658) (lf 133053122240658)) (node (lf 43435743043599) (lf 1116998268757737530) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639725) (lf 1153011673687425032) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3691175955) (lf 3375437) (lf 1153055658985029712) (lf 3691175955)) (node (lf 66524279136281) (lf 1134990677303361560) (lf 66524279136281) (lf 66524279136281)) (node (lf 9003002018649834406084) (lf 1117009263874277460) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510795824) (lf 846754799298150414) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 125356406513796) (lf 3424633) (lf 125356406513796) (lf 125356406513796)) (node (lf 105565935550638) (lf 105559559241758) (lf 105565935550638) (lf 105565935550638)) (node (lf 2056403) (lf 1004393987374891044) (lf 2056403) (lf 2056403)) (node (lf 9298276040562678857908) (lf 1044925280483147812) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 7305658333200028598407) (lf 141304358985975) (lf 9002866885365735079978) (lf 7305658333200028598407)) (node (lf 61027123585067) (lf 1135017070347386952) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107668906121) (lf 954858784957300782) (lf 128107668906121) (lf 128107668906121)) (node (lf 8121098345) (lf 1004407183125233724) (lf 8121098345) (lf 8121098345))) (node (node (lf 26939175854093) (lf 3457327) (lf 1071960072789655608) (lf 26939175854093)) (node (lf 64325255864357) (lf 927820694518611984) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092566125265038) (lf 1144050653250650170) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298226494919463764140) (lf 140746615619592) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 972861642219094152) (lf 3539285) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178124558541550600218) (lf 95661404307486) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827033) (lf 1004392885984198664) (lf 1827033) (lf 1827033)) (node (lf 1153054011731804368) (lf 1153011674492731412) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3825524773) (lf 3441023) (lf 3825524773) (lf 3825524773)) (node (lf 11806208975238779568176) (lf 1080976068271767582) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832804045) (lf 1099000915631702052) (lf 14832804045) (lf 14832804045)) (node (lf 17114783927) (lf 1044925280483213348) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1138699) (lf 141304358969585) (lf 855787287454646320) (lf 1138699)) (node (lf 131403384938639) (lf 1144046259834699888) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772278987) (lf 9150485879449511854132) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 1071979319612260414) (lf 1925227) (lf 1925227))) (node (node (lf 114358941237384) (lf 3408183) (lf 140753863868472) (lf 114358941237384)) (node (lf 134702859460773) (lf 927825091356770328) (lf 134702859460773) (lf 134702859460773)) (node (lf 62128917192781) (lf 1144019866924875840) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 8559955859918876213260) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 253977) (lf 3514795) (lf 253977) (lf 253977)) (node (lf 139101174472885) (lf 927840484519739422) (lf 139101174472885) (lf 139101174472885)) (node (lf 5973385289) (lf 1004392886252634124) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867109) (lf 7010609506107596963860) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7046897713) (lf 98960543219742) (lf 7046897713) (lf 7046897713)) (node (lf 42336097181701) (lf 136347495694366) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925349) (lf 140752454991910) (lf 1925349) (lf 1925349)) (node (lf 1153058410315284696) (lf 9003056033251550101540) (lf 1153058410315284696) (lf 1153058410315284696)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8523849851) (lf 6936741474914936373286) (lf 77978150488493595035746308)) (node (lf 32438747488267) (lf 105557613084702) (lf 32438747488267) (lf 32438747488267)) (node (lf 125907840344261) (lf 1144046255204073502) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 1044957720505810986) (lf 1892547) (lf 1892547))) (node (node (lf 5033517067) (lf 141304224686273) (lf 1071960072789655600) (lf 5033517067)) (node (lf 1071961176664260750) (lf 684626312090026000) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162635) (lf 1080962874132398132) (lf 59928820162635) (lf 59928820162635)) (node (lf 7181262891) (lf 1099000917779185732) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403094675) (lf 3391803) (lf 9002866895261339729980) (lf 10403094675)) (node (lf 1098981675319574676) (lf 1134990677302820888) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 62127843385361) (lf 8855355999663247949896) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735759) (lf 747674507178983436) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6509813785) (lf 3309923) (lf 6509813785) (lf 6509813785)) (node (lf 138551351550124) (lf 1135006070465789982) (lf 138551351550124) (lf 138551351550124)) (node (lf 6510288921) (lf 1004400582834143244) (lf 6510288921) (lf 6510288921)) (node (lf 66528305913909) (lf 9002866873271107174420) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 2483200005) (lf 14020088513050675347516) (lf 7010609516003201613862) (lf 2483200005)) (node (lf 130303739125925) (lf 11543511075) (lf 130303739125925) (lf 130303739125925)) (node (lf 98531217785703672605851654) (lf 1117002670294368328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 130849266360368) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835723) (lf 3293453) (lf 1099009158747635760) (lf 112711552835723)) (node (lf 92484965266054652776169490) (lf 1080943082922557456) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510062301325) (lf 900819987475267638) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129722662989) (lf 1152999579059339272) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 117110136283283) (lf 3260741) (lf 9003083068043453907004) (lf 117110136283283)) (node (lf 1107989974220161190) (lf 83569326637080) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728707) (lf 1144026463994642508) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 1153024868095590412) (lf 1974385) (lf 1974385))) (node (node (lf 417827) (lf 3441009) (lf 417827) (lf 417827)) (node (lf 34638576082975) (lf 113254932627486) (lf 34638576082975) (lf 34638576082975)) (node (lf 1007643) (lf 140747018493966) (lf 1007643) (lf 1007643)) (node (lf 136905641205941) (lf 9002758795676143108132) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 2617368583) (lf 9445872513900345131196) (lf 1098971775351783466) (lf 2617368583)) (node (lf 61026184060971) (lf 107214598307894) (lf 61026184060971) (lf 61026184060971)) (node (lf 110514274869385) (lf 864786790262194222) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 122608163455032) (lf 16577847527) (lf 16577847527))) (node (node (lf 96216999387271) (lf 3162407) (lf 9002866889763781591090) (lf 96216999387271)) (node (lf 64325255864371) (lf 7527136352371890192400) (lf 64325255864371) (lf 64325255864371)) (node (lf 100949364644900102929432590) (lf 1080973869248479290) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091597) (lf 8560036922513145774088) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12282175639) (lf 3359055) (lf 12282175639) (lf 12282175639)) (node (lf 66524279119897) (lf 11543199774) (lf 66524279119897) (lf 66524279119897)) (node (lf 729171) (lf 9298276022413756923988) (lf 729171) (lf 729171)) (node (lf 141303419363561) (lf 6936777490517815869454) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 56628540203047) (lf 3219847) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581121) (lf 918844280247222302) (lf 1581121) (lf 1581121)) (node (lf 9224371956932425629850) (lf 116009483042852) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121147447) (lf 7010564478907416199204) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 110511187370119) (lf 140204578889919) (lf 855781789896425520) (lf 110511187370119)) (node (lf 61027123585039) (lf 113262784675918) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560262142083443769480) (lf 9298276001523035996206) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915977) (lf 1044957721713770556) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288473613) (lf 3326257) (lf 1062953972912341048) (lf 3288473613)) (node (lf 64324987297813) (lf 1134986279256850448) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434573) (lf 900825485033406528) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856897103) (lf 1153024867827154952) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 221195) (lf 3490135) (lf 221195) (lf 221195)) (node (lf 4362575931) (lf 954858784151683102) (lf 4362575931) (lf 4362575931)) (node (lf 2023635) (lf 122604673761288) (lf 2023635) (lf 2023635)) (node (lf 16577896691) (lf 140747420860436) (lf 16577896691) (lf 16577896691))) (node (node (lf 7046832167) (lf 107212047630352) (lf 7046832167) (lf 7046832167)) (node (lf 140750441922748) (lf 113256140750878) (lf 140750441922748) (lf 140750441922748)) (node (lf 778319) (lf 1004400584578973734) (lf 778319) (lf 778319)) (node (lf 13872496543863466164280) (lf 7010609514903689986084) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 1597573) (lf 8523833403) (lf 936839987327270950) (lf 1597573)) (node (lf 10994736874783047434250) (lf 113262784528414) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 125908377247941) (lf 918829993038544942) (lf 125908377247941) (lf 125908377247941)) (node (lf 1089999768121016514) (lf 122607492284464) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 13624254603) (lf 1157564759124345024) (lf 936853181466918960) (lf 13624254603)) (node (lf 7583703087) (lf 9150269686876188377104) (lf 7583703087) (lf 7583703087)) (node (lf 44535388872717) (lf 9150666023434607001652) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1099005867393450088) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 3178813) (lf 8707746011679214305340) (lf 7748434236364146507923)) (node (lf 34638441930803) (lf 94568201322520) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858316945) (lf 9150539933640156676168) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773485231) (lf 140746883989516) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 204817) (lf 3178861) (lf 204817) (lf 204817)) (node (lf 35738356244527) (lf 900819985864507422) (lf 35738356244527) (lf 35738356244527)) (node (lf 16711885013) (lf 1044957718492545036) (lf 16711885013) (lf 16711885013)) (node (lf 112434528969722038816768052) (lf 1153035863748902932) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 10000343173) (lf 14020088509751603462204) (lf 9002857875967457067046) (lf 10000343173)) (node (lf 130304812884133) (lf 107214061436974) (lf 130304812884133) (lf 130304812884133)) (node (lf 15503843527) (lf 131952938975328) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 116010422566962) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835717) (lf 3277077) (lf 1044932977064607794) (lf 112711552835717)) (node (lf 133602945179827) (lf 900814493138354192) (lf 133602945179827) (lf 133602945179827)) (node (lf 8707800064226900869260) (lf 954863183003811894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429734148749317144652) (lf 738665108900970504) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 117110136283269) (lf 3408201) (lf 9003056047545201262654) (lf 117110136283269)) (node (lf 35737953558581) (lf 918817893310365720) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327135043605) (lf 1080977167783559246) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856716849) (lf 1153049057351761932) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10773348927598900822020) (lf 3178869) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 69823216672815) (lf 136347495383070) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810635) (lf 122605479002132) (lf 1810635) (lf 1810635)) (node (lf 139104664330421) (lf 9002776810074652622884) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11208302727) (lf 9445872510601273245884) (lf 1153019372550635562) (lf 11208302727)) (node (lf 34637904994319) (lf 105559559266368) (lf 34637904994319) (lf 34637904994319)) (node (lf 128107132035269) (lf 1135002771930955822) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 122609505796152) (lf 15503777959) (lf 15503777959))) (node (node (lf 783705509597364358) (lf 3162411) (lf 1153051258925187122) (lf 783705509597364358)) (node (lf 29140480991253) (lf 7527172381168909221904) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405532717255) (lf 1135020364117164090) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127590573) (lf 936823494652854280) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253401) (lf 3490127) (lf 1253401) (lf 1253401)) (node (lf 34638710399019) (lf 11543511070) (lf 34638710399019) (lf 34638710399019)) (node (lf 680007) (lf 1144046255204073568) (lf 680007) (lf 680007)) (node (lf 132507057856721) (lf 9003056021156922195982) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 127005338427527) (lf 3441021) (lf 127005338427527) (lf 127005338427527)) (node (lf 35738356228145) (lf 1080973869248479262) (lf 35738356228145) (lf 35738356228145)) (node (lf 794717) (lf 1004407181514620964) (lf 794717) (lf 794717)) (node (lf 16712130803) (lf 8707664933691781955620) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 110511187435657) (lf 9445881521099733975230) (lf 104457765847088) (lf 110511187435657)) (node (lf 96218744414351) (lf 1117009268907638868) (lf 96218744414351) (lf 96218744414351)) (node (lf 5167996939) (lf 918833285130829876) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803273) (lf 140750105501756) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114908697059469) (lf 3309875) (lf 140750642249784) (lf 114908697059469)) (node (lf 103915996995749) (lf 783709901133430808) (lf 103915996995749) (lf 103915996995749)) (node (lf 44535523123217) (lf 8855355995265201438784) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438324303) (lf 8707800026287440527368) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 172045) (lf 3490139) (lf 172045) (lf 172045)) (node (lf 8389107771) (lf 1135002771930857502) (lf 8389107771) (lf 8389107771)) (node (lf 1826967) (lf 1062972116733624328) (lf 1826967) (lf 1826967)) (node (lf 16846315699) (lf 9002812830075578630164) (lf 16846315699) (lf 16846315699))) (node (node (lf 3825606693) (lf 107212048171024) (lf 3825606693) (lf 3825606693)) (node (lf 565315) (lf 1144027563506122782) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 1004407181648838694) (lf 2089183) (lf 2089183)) (node (lf 13872496542763149099064) (lf 9002857874867945439268) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 1204363) (lf 16980599027) (lf 7010564480006927826982) (lf 1204363)) (node (lf 129204227498123) (lf 13087014942) (lf 129204227498123) (lf 129204227498123)) (node (lf 8412634141899923931268) (lf 100067101327414) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 116011093688368) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3227907) (lf 936856480001851440) (lf 11476885643)) (node (lf 7583703057) (lf 819734300642754576) (lf 7583703057) (lf 7583703057)) (node (lf 100344237589254090412032012) (lf 100062001053750) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250155) (lf 140753327874156) (lf 16846250155) (lf 16846250155))) (node (node (lf 5704458261) (lf 3375425) (lf 8781587031169715273788) (lf 5704458261)) (node (lf 93694038668630720082395158) (lf 783709904489005080) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178579145) (lf 1135017065582428232) (lf 132505178579145) (lf 132505178579145)) (node (lf 131407143362735) (lf 1044912086343680012) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 794641) (lf 3342701) (lf 794641) (lf 794641)) (node (lf 35738356211743) (lf 100062001020958) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711884953) (lf 1004393985898496014) (lf 16711884953) (lf 16711884953)) (node (lf 136905641320629) (lf 1153055654958497812) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 11074117765) (lf 139105067180221) (lf 1153025969352065062) (lf 11074117765)) (node (lf 1062952877763674276) (lf 107214464090164) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729796874309) (lf 1117024660526923888) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 1004407182454145074) (lf 1892455) (lf 1892455))) (node (node (lf 25840603766799) (lf 3359007) (lf 7010609522600271380530) (lf 25840603766799)) (node (lf 133053122248883) (lf 783705506442493968) (lf 133053122248883) (lf 133053122248883)) (node (lf 1695823) (lf 1144014369366736950) (lf 1695823) (lf 1695823)) (node (lf 132507057873101) (lf 7010501413119470108680) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954862087250813060) (lf 3162443) (lf 8781695128555888640080) (lf 954862087250813060)) (node (lf 4362543159) (lf 9150539907251877609496) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726246480931749908) (lf 9150666037728258162766) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129454063665) (lf 1153011674090078222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 98967590576260) (lf 3252619) (lf 98967590576260) (lf 98967590576260)) (node (lf 140200686117047) (lf 918839882200645662) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056415) (lf 1004410478975811604) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618382004) (lf 846766893926055972) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 13355835527) (lf 14093884496544365527102) (lf 8707709972986590625834) (lf 13355835527)) (node (lf 25841409253391) (lf 954873085252239432) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595131529) (lf 900815589428756526) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161895) (lf 134154579509304) (lf 7584161895) (lf 7584161895))) (node (node (lf 927837190347636870) (lf 3309867) (lf 936852081955274808) (lf 927837190347636870)) (node (lf 33538930286613) (lf 7600977371862391160848) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781650092566125297862) (lf 138546787385402) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368016167084) (lf 846751500763332616) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 84122707067016) (lf 3424597) (lf 84122707067016) (lf 84122707067016)) (node (lf 94902964506261946789871642) (lf 139649520484382) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 974871) (lf 9298276037806919712880) (lf 974871) (lf 974871)) (node (lf 1153054011731837160) (lf 6936714443421567451156) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 126456052375686) (lf 3359103) (lf 126456052375686) (lf 126456052375686)) (node (lf 4362575929) (lf 927853678659469342) (lf 4362575929) (lf 4362575929)) (node (lf 8389369933) (lf 1062972118612672548) (lf 8389369933) (lf 8389369933)) (node (lf 17114783987) (lf 846766893926121508) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 900803497552822404) (lf 141304359002361) (lf 130849266139184) (lf 900803497552822404)) (node (lf 131403384971407) (lf 136352529055840) (lf 131403384971407) (lf 131403384971407)) (node (lf 13893214411) (lf 9298023803242437673012) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129425608) (lf 1044957721847988286) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 936828446616682632) (lf 3506485) (lf 1099005860212703288) (lf 936828446616682632)) (node (lf 134702322573477) (lf 864774695634059288) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395977) (lf 1080969471202164800) (lf 53331750395977) (lf 53331750395977)) (node (lf 110620845065368920025317422) (lf 1153052355618258952) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10478164998019837231116) (lf 3440993) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 8389107765) (lf 864790088797028382) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002143725928598) (lf 140752454746120) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306159701) (lf 1044916484390191124) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7046897701) (lf 13087637534) (lf 7046897701) (lf 7046897701)) (node (lf 1663171) (lf 1135023662652096542) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 1071979318001647654) (lf 942183) (lf 942183)) (node (lf 141303956185305) (lf 8707800041680603316260) (lf 141303956185305) (lf 141303956185305))))) (node (node (node (node (lf 1089541) (lf 1144052860663513322) (lf 936839987327336486) (lf 1089541)) (node (lf 128654404575370) (lf 138551552344094) (lf 128654404575370) (lf 128654404575370)) (node (lf 5302198343) (lf 105564659777600) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 122608700391472) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167521805) (lf 3326211) (lf 1071984262045827120) (lf 5167521805)) (node (lf 63225610018867) (lf 918813493921300496) (lf 63225610018867) (lf 63225610018867)) (node (lf 114912724082829) (lf 1144014369366425654) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930667) (lf 630578717843881992) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5704687637) (lf 3522881) (lf 9003056046445689634876) (lf 5704687637)) (node (lf 105015642841255) (lf 819738701508034584) (lf 105015642841255) (lf 105015642841255)) (node (lf 1080978823360118984) (lf 954875277631717452) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8855513644349823500462) (lf 7674692288364302270476) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6510092305) (lf 3285391) (lf 6510092305) (lf 6510092305)) (node (lf 69823350956063) (lf 1144014369366392862) (lf 69823350956063) (lf 69823350956063)) (node (lf 761883) (lf 1004407180038225934) (lf 761883) (lf 761883)) (node (lf 139104933028069) (lf 6936723459416915230756) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 13221798021) (lf 141304224522429) (lf 1153051258119880742) (lf 13221798021)) (node (lf 1433647) (lf 900827140072210486) (lf 1433647) (lf 1433647)) (node (lf 99135754527527676485877768) (lf 819750796135940142) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 1098994319501459506) (lf 16040927463) (lf 16040927463))) (node (node (lf 81605370723245044590043146) (lf 3490079) (lf 8781496953679609561138) (lf 81605370723245044590043146)) (node (lf 1482805) (lf 819734303461523472) (lf 1482805) (lf 1482805)) (node (lf 61028197556239) (lf 1135012667535654970) (lf 61028197556239) (lf 61028197556239)) (node (lf 130307900154029) (lf 747672308155727880) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3691241495) (lf 3391821) (lf 1153051262549065832) (lf 3691241495)) (node (lf 4362543157) (lf 1143997876692320280) (lf 4362543157) (lf 4362543157)) (node (lf 8117540287063797563540) (lf 1135023662652194900) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488242360368) (lf 855761998687109134) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1026919682631049348) (lf 3449251) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 139650863194294) (lf 1080969471201902622) (lf 139650863194294) (lf 139650863194294)) (node (lf 1728667) (lf 1004396186398179364) (lf 1728667) (lf 1728667)) (node (lf 2023543) (lf 1098968476816900132) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1122313) (lf 141304358985967) (lf 1153051258388316202) (lf 1122313)) (node (lf 61026049810447) (lf 1144024269602144328) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262142083443769540) (lf 1080959575597514798) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584161865) (lf 950367286131720252) (lf 7584161865) (lf 7584161865))) (node (node (lf 1140973577) (lf 3178801) (lf 1098981670956531768) (lf 1140973577)) (node (lf 64325255864341) (lf 8855364976076177129488) (lf 64325255864341) (lf 64325255864341)) (node (lf 8781650092016033906830) (lf 1144052852273938490) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007367613317292) (lf 7674692286165279014920) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118757524684936) (lf 3359063) (lf 118757524684936) (lf 118757524684936)) (node (lf 94905178115550791936065562) (lf 864786790262095902) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777863) (lf 1004393985495842824) (lf 1777863) (lf 1777863)) (node (lf 1153054011597586640) (lf 7010510426915794632724) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 2617548809) (lf 3473791) (lf 2617548809) (lf 2617548809)) (node (lf 141300197744829) (lf 1117004865827602462) (lf 141300197744829) (lf 141300197744829)) (node (lf 16980353237) (lf 140751649669156) (lf 16980353237) (lf 16980353237)) (node (lf 16577781943) (lf 1062939679261130788) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1006739467) (lf 141304358969537) (lf 882808885621522480) (lf 1006739467)) (node (lf 131404458745999) (lf 1135043458626453624) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893197963) (lf 918833286473154612) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 1099000917376532542) (lf 7449976939) (lf 7449976939))) (node (node (lf 114358941221000) (lf 3424567) (lf 7231979464182001549372) (lf 114358941221000)) (node (lf 134702859460757) (lf 954846689523646488) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750395921) (lf 9150666030031676768320) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192090799) (lf 1153002877862707212) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 253969) (lf 3162467) (lf 253969) (lf 253969)) (node (lf 139101174472877) (lf 954862082686615582) (lf 139101174472877) (lf 139101174472877)) (node (lf 8120901717) (lf 1004393985764278284) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867093) (lf 8560136008302017871892) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7046832137) (lf 107214463729694) (lf 7046832137) (lf 7046832137)) (node (lf 55531042054213) (lf 138546787385374) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990885) (lf 122606955397162) (lf 1990885) (lf 1990885)) (node (lf 1121531563521933528) (lf 1153049058962374692) (lf 1121531563521933528) (lf 1121531563521933528)))))))
set_option maxRecDepth 524288 in
private def p40122 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x304c1118ec9042219f255ac037045a06da33ec683034a02042498ad08c230a9c77991bb1dd6186c1f781b9037a088c116822f003e00ec76482111d423bbc75581a501021a0c249852f041e100c46789c512450a9e31882a70c223b7c17e8223037118461538611044e08947508ab50cfa3a8477781b523763bac25a849318dd2ad61538611044a3a841138eef0c6206d47678ab515aa46ec0de8eeb096a003424991891daa0d3477482731d4a03e406e8ab895ab3b3c17b8ed91daa0d34774826d03c63b1255acad5054e18441128ecf156a024c1108603230a3b140f18ed8a30b01540ea4ab59d4206d47678ea501f2037433e8ab4a2f3271c4704ad5854e3b3c11f91791d8a2b540ea801100aa1c8c75282531de145e611f8ecf049a092c7788ea51deb024c3914ad5847e3b3c301864b04423bc404982531d4924960e881d30022180c11046118c6206e40dd8301006e4662153c631054e06e40dd830105fa00dc7558edf02ea3a82153c2111d92069431881b51d9e18447778ef50d062b5476f823b124a00dc10681bd119e234c18082f7112a22647558ed91daa237c4c788eb02060f5414c82a70556036418683110bea07f476286af1dda121432280b10022075a56acec90c223bbc34186311dea08440d282fd045a46ec7508eeb0102124c30b8ad195a2083a492cec90c620d8c1a8823b1daa00dc17b81bc8c2308c4750822f1dbe184433ec301232d08467648ecf22f2091410880551d4918461188ea1045e3b7c31881bd0076465a108cec91d9e08fc8bc824703aa192c77841b5857e461c108918b036a06f400686111de62b548c48227045e3b5476483511dbd184615f81b5037a00ec75580371d42007c006918b23763bac1f791870c360b4c1728ed51dbe0ad4111822f235a3b24777867d0102124c1079195230906d68c586311de606d4750822d235506d68c5862d234e3b2476786271dda3bbc39986311de619f40da86110bf60afc8dd8eeb07de461c012808109261abc4c78993112a22644678925041e100c11f91790a5a14bc0ea8eab002604d28c5c2bf037218b48d249979142265a463c9c5118d461e15f81a5034e3b2476a8ed9230e088c76f82d705b23aac8c58ef2a30f069c76a82bf230e3aac01d8109235d469e56a91a523523bca108c2bf042218b40dc81bd045e00ec76f91a71d55084615f91bb1dd60fbc7778ad51de6185433e91a523523b248de81bd003e00dc01d8ea11d5602042499185232a08428decad51de646948d48ec90cfa3bbc30a82bf23763bac76785ff0c4e3bb439991bd1d4208b476f82cd05ca208c76a8eab0dee45244c791ad112a233c10651bd8102124c5688210a37700fc31981bca37318541f780250926100c3c586b0a34b2b5477982bf036e00ec8d28eaa8cfb2b547798eef057e3b3c33e867f0d063bc476491a9231e06dc775800b006e087475084b504ee124c45b51a9844646aa56aceef057e18c40dc81bd003e00dc01f803b1d423bac7558ef515aa1a0c8d44ef59dde3b3c3938733011e3bb477a91b78c7e1fd43394ad59dde185c24983ef0d5e264c44c892515a946a68d48ec8a36b263c35748c9913223228d9c8d9131317e44508988a36318c40df51af837e17fc15d51aba3563b7a346c68b0d1a171a8d6cec91d9e45e4121831f1dd146ae16c8ed8a353088c76f91a785ae3b628c3c2bf230d469616f8ed8841b468c1068ea10d0608c477751a38102082a468c9c711a10d4e1a783531daa0bbc76f42a782060a9a476c89b11d9243e8ca890ea3434654452519f87e600fc3198416a33b2194448519b87e600fc3198418a3333a848cbc1751d5546564e288ce800b069c002804305520c340eb44b5896a16bc257519388f612c2453c971114d46464db8924a31f00fc31981baa31b26dc46240278c32009c0d7518b821246263b582baa30f3b6416282df1daa3bcc318876b057600340df518592462b5608f8402930722644c185f895a31abc567c8cf138a263a45bcea11d4a03e406e8ab08dbf08cc36dc6db0bfa1b7a27dc9d9116d0356315884481a7034c00880d489df13ec2778acf09f2138c56f44fb89f62b3c56a84e715a113ee27d8d0709d2342a27dc50109ea340a277c50709f613bc68e4acf95ae2b6c2768ace984f197c61351838132171a8c0c0930d1e08828bfc64b0d121c928bec9bd137e246a8bad17517a219745e7517b938224ce4d58932a2f33b1476782411d9145de5bc8b850cb62e0a8bac65f0cc2300a33dc7530cf319ec2fd8678a2bf17b48af445384e23872222c453088a15da70ec6950e3d363670f8e1d0aed362e6c58d8d0aed11a6215842d03b1118e234855f08c545ce1f9853b0c5e106a349c6930d22171a8b8c59502b945be2ca815ea2db25d48b5c9cd12a945a64e68974a2cf32c43548cb4a2cb11b424b494f88fe137a451c8a3129d458e096815ca2c317b421484770a1613628afc42909b945763b782baa2b73afc76581eb1da11c8e34a82208e431c8c3018720a2b31f741e051578b2e057a8aac8bf12fa27820b0c16906d60d6a0abc1610ac6055a37bc6830d5918e631c86850ded454e31186708d771aec366860ea2a31af4367860ea29f0cbc1c6914d853a0c6a8a5c29d06ca0baa047cef11dde1cac767408b8116023c2e3514982120ae28a3c0350161) (ReplayFast.packedGroup 6 0x1bc945c51d01f947d621491f4a513165403780ff01fa02240598039006a1184943c57302b14a164be895aa50727644a3527f8bd21f0c93f5281875e498a93fc6eb0e7e216493ed1c9134549de2f79276a3ff14948ff527b8a9a152c18e52798a4615fc08f87870baa14d28f3c52523cd193e292864ea4ef21e43848870935326ac4d452758ac615d43fe52738bc21b1c42252718fa6198c3fc526f8bc2211229ec40b0a7949b62f788770fa221ba935c199169d499615392650ff947fe3d091fea4d3220c3ad52678c0e0072909c5250bbe484a8add0110402456a932c6c10d6a47da931c1c306394986288915ea4bf149490949cb8fd20c9e19389caa4bb46f448c525b86e641b292cd23d0fd1495e0978127003949562ef884ca4a71c2444952518f32183a193c9cd13750c961928575064d493e459897d13a54936405878124970db4414524991020f92903d2070fc9486e3ee921aa48f051c922c59102b5486e2f7887b2435490e291877f0a69490626680d2a3c302d48f0523f80de45ba91ed16b137548ee0348063003948e644383eaa46f1f0c8d15235863648ce1ad923191fa48be4e68906a45b148c1fd8530a457201c8e048fb93b223ea914c70f2445489e34788faa44b47244dc495f93b2257c2ac52238fae1f6c30745418b22150248fc921123d48864ef894d9356253290fc6c7243b146c258521b902a21ba8a6c7c7066a453290cc37d07d5485e2bf85db0a461dfc41481710a69485614e8160a42704b42a052118b12196c3f651d18bd20ecc8e8520f8b06140c2f9520d81160072905c8171091482628a84dca40f155421f52058faa1ff2901c6690c1e1ad440c8844a403189c0dc44af8a4615ec2f9853309c20fe425751ff8bbe15028fec0cb22c1230649088c0a3f701bc33a51f98b8a212247fc9bf11fd47de3e987cf0c1d3bbe77789d6936326dc4d851f58e0e135a8f9c81d1036183a8f8c52910361dc28f7c6210ce947b612f9086a3d714942ee8540a3d314942a051e7880a14f28f2c50f08ee12b28f1c46b0965478604e80f4a3bf149429e497b92fa25ea03dc109056901e603c800900f5461e3349186914b18fc31088a4a3bb1c3c38a860ea3b71e5c3d3860ea3af21f43e885ef0f261e7c40a91d686d3202c1b48828a3b30a7485b51d790da475637d87010c1d474e2cb815aa3a31bac42b51cf8b2e45e2481c921120547362c9866f100125568cb8954a39725cc8e4c9d913ad471e337875ea38b1784363884aa38717a43e6839910a947062f487cd07622152864c3a1219146fe3e68399234546f64e689caa35f273c8d28534a35b255c41489bf139d46ae14e82eaa35311048d3c955139a24ba8d2c9bf12ad468e2f488071dd621548ccc9cb232f27344ed518b8c7e21b28b4d1691395461e3e885ef0cc6183c40e86fb10d945e60a3815aa2e714943d286930c1d3bce3c9879f0c1d22fe4be88be916327344584ef192f625f44e14eef93b2245a776c1470fba0ca2775c80710513ba63e887a91dbf163c3fe464f8bba101429f464d8c9e19342bb4ed98d2a1c72450c64f11413b56304810d05753b3e3018ec9809e0752762c2150c1d3aae2b984609d4b18843394ea18c4a111433b499d933a1bd2457c021115e3ae236ec8410c521b72637c5930aed304e2cb815c981f15d40ae4ad58b2e1f443ff4ad18c5e1ed24cfc68504be02141074911933e244255cc10905f246224dac08504ae083a4d9d195118524a64b88928924f10ac233490f8d061ac2474c6410c1d233e39488ce918b10b400e420b8342021410588d3136e23140d748cf8cfe1ab245bc58d0aed22be76781ef1db122b631186748a7700f429d8134914b1d0c33a48a180b6075a44dc03d22e522663b582b6912b2dd4427c18318e1200e45089b48ff71fec2b08802908f185c33e468f93b226e230dc6950435106e1f984a90835184601d82fb037d00860108ed88807170425843d591d626dc46942a7908e16c4427421187e6106a106c05b0aed023e31f86748043023c750802102e63b7a0dac63f0ce504864cf89b2811f3b3c0108edf07aa0a9c77981b5006e048411282311d92084477781a51046023c0de84031d560bd476a8351041a243c1bc4403804205c476f4353a2f22642047c08f1d9d04860908ece80433b3c76c8021006e08b4090c1bb011f189c0fe8eec8043184476c82ef1daa0bec75582a71de606d475080211132463c77583ef0c3614bc44d8403011e124c777862d0d1e06ec005821e811f3a8444c918f1dd60a9c779861b0c220bec75580210a5e06d41778ed51db2040c3b18ec90422023c31681bb00120d4c44a88ad135e04841a5878e86a7020430882fb1d560bbc76a8103054e3bcc3b181a71db206d446788e92346083c15483530d0a0c447748ef11d8a192c13d81d49137040c3b181a71246249c44a889b11d222bc4d98ad10551023e7758ea11d9e3bbc25a84930cfa22dc607808f03c609f476248998c220bec755802105de3b5408182a71de61d8c0d38ed9036a088c11781b103663b241088eef0d06020430a820f119e234c44a8899114a22b44c789af11d60aa455c848509263bac1f9841b0a5a2b463c7833d02412ae67778ecf0d5e0a5c0504611854e3bcc0da8ecf23763bac30d86110c4e18b47768eef0e662ad475084b50926)) (q (ReplayFast.packedGroup 6 0x4d76403934f8f864d3a9adc01302614d664a688bca6af4ae42e353558dd6215a9a9c80710a54d462ab87e8a69f1ba4429534da39224b29a5c4790c1d4d263ec82af0ee14d1e2d18852a68b1034230534393b64d068de92faa67f162c1a392c2a67b201c99dc7c310a5118e291846708c610741fc893722d614c299cc01702614cde30287b2a66b1c6426d51a78882469c298531182924c42999c8a313a54cc6407932f8f862152269c69309a6120a94ec33d25394cb621484d8a65711ec2565329883e130a993c0330829481e3bf865b240d4c962aa87e48daf18a436b49ab829626aa971d1e7080a4b8a8b6d16d0a614c8e91084c0a64323ec8a653038b921e1c981531f898e488442b531da53245ac4ba85f2a59f17441fd92cf25314c6e45189aca3c3130c8f08498a6331f0c98bc80710a94c5602f843aa62724ec4ee885aa6230ab4087530f8c5e105a986c7730d3a20b2985d23d0a614c2623b84d6a60f02d420f84c68f7b1bb426347b78f7a17fc3db53058b921dfc981c5f322da14d244ec89d12d14c06156801ca5ff1f7443752fd8c4a105a97dc5db10160dbc41452c9a5921f9297cc4bf12294b4e3548738a5a3196c22041bf807e18cc0df52c98aaa10e2960c81510d94a9696f886ca50311b426052098ffe0fe43298438a3eb477c8c3c03d082d45ce37583af10b1458e37484c0a297201c8e84c1f8faa1ffa4ecc42908bd273637084dc938f01dc01780330a85271601780330a7d26fe0a589bd80a215da4dbc0c5003926d620791de9357052400e49a18b1e1fd422b91de9333179c60f44af8bca12ba4c8c79522e5263643e92d092af16444ab498b8b2e4b4a4c3c5cd2581082e122820a930b165496449818f9a4a024bec87d230d256e197914a85cb0b944ad48cf8a2247d2309c5ed2411068e30988ce8343068c4da40278342009a490c59122c50aa60d382a88557069c15541c983460722107c1a5041d10061f78400835f06840d744c38bce130a29ac5230a6914c629185308a6f148c29b45f38bca17ca42ac5e910a905ee2f5817a90af17a442b48538bd2214a42dc5e910b5131e2f384c68983179c26044c58bce1312486c921121923e649088f892cb25f44b2493992fa24e2459c97d116524d64be8934912f26dc44b4967938e259a4bfc9c7132118f64d5863c928726ac4a148cd935623324b6c9bf12d924ee4df893a919726fc4654963937e26f247ac9bf11e925864e68960927f273449f48f3939a23ca48ac9d912c524164ec890491b7276446d4427922a109a4b8c915134124ae4b8892a915725c4455496b938a25aa23ac9c508e925be4e289988c7b263431e496d931618f22fcc9850bf125ae4bf85f892d3261c2fc4967930217e22d4c96d0b5125964b785a892c725a42d4496192d616a22acc9650ab124ee4b185589273259c2ac493792c2156223ac93708e924ae49d8474913f24e423a44279256109a003c89f000d225e44b8006a41f179490751e78b1a17748f348598bd2216229ec5df0a79462e2f7918aa4ef165c9524eb9902a49da4cfc1a5133d114e3258452929f17b44a7441387e6104a20cc3f308311dc62948770821f14ac08745458a4a151229fc5250a7d150e292854289070fdc241441587e6105220bc3f3082d13662f684d888670fd421944db8bda136a26bc5ed09ad13762f684dc89bf17b426f48758bde21d2436c5ef10d921c62f788708043008475c52f7828e455a437c5ef10dd21ce2f78872a4db2054936521b876e486a8f8c7d723e149c60a18158a4071ff43fd92710f9e480a97ac5930cde1ffa957c28f255d4bce157860ea5e310ac2bb52ef8852144c23352ed88da1252975c47709614ba633787f8a5cf48943f452e5805a01c2971c83909694b8630286728a7b14943d5853ca3171f6c8c552df8f561e648ea52dd8d6a488a96dc57502b54a562f684290aed46be02f87ff0ca611024adc2df05ce3f5a4abc15b02be049491d4941889615da498c78b235d14ce94a8930893715f429185db0d520fec96d853312b6255c4be89bf13a62504415817309354b6e2ed817102de20ac24d89d3128b25f44a251af8a46176c1bb91aea5b34a144e952d78dc21ce296ac6270ce946be414811f235d4b4e3e892d18ffa20043cb9186a59f469c21c52cda47a1faa965c46308c2188c3218672a59314740378159258f15cc23352c18b0a4b02962c33b0f8e1fa2961c7c3100e176c1bb87812583272c41452bf93761f9295ec12d248d4aee27588dc928f45f41ee468f8d1e251a95cc819102e183a95bc5b30b8a213295ac9bf12614ac636092b0a4cb1e8c93248b5924222d2959d26b16914ac635a860ea4d7060493552af83864022956c79b0f5a4752955c7ed1372275e4ec85e913ae2152475c9b711d54aa63ea92a78f461ff28cbc80f0bd20e943e68854920f465c48352a58faa2002951c80f074a48528f1c7a30ff5307e39c84c10d3a478a5a4cc1f03062d22950c5ef0e0e21b443885710fba0ef40659208a53f0cec94ec7c70fd9484e2c89212a53702ac00e52998a4614ca612c65d0cc2309289ac3fb2269237620f843e84d726ac46e826aa52f1d044de9295937e269a8ffc58f23fd4a4e40086430aed4a4643b928f8fa21ff2932c88324c9227600389711139484e3d792128a8314942ef8540a51b) (q (ReplayFast.packedGroup 6 0x64c58454dd83262c0aa6dd4d928cb51945fe54d98306535e0c98b04a97752ec7ee8fa503d23aeaa5dd4bb03ba07d476354bb9db6077c81053e9935225e275fc5df0bc20842756c62b0c5e0a9a61bcc3703e6079c0ff8eac986f30dc0fc81e11d7d30dea5d8eae984f1a549f44c25984a309c61b54d5805e01daa69c58509fa5062a68c1e103ce3edaa67ca770cb62962a66c62d0375532e53a8a5909da299aa11c18317512a1ea118a870336061c54c54c98c6206e247cc78711f1531e9f98672a98b0e8c1d08b5881ab177c3d580d523bd530e0c18b7291f349e408f895d11f20bb2a0bd4170fd953060e19024a97f060c0cb8a98a97b2b040bf8baaa97707b47cc546d970a51b45cd54b99912335414e8cb2a86305aca2583a3286152de00b8134a96b21ec1f454b3a3be04d2a58d4b129663f4c16f8f52a9670b7416d8f6ea96342cc7b482e71f8552be0c18b52a59b1e1c96654ad8c5a06e2a55c035026950c647e922f06ad2c8e4288b23286152a601e801c8d83177c36087ab1089529e43888730fb647caa52c5cb0be5528e2e584fd0be552862e584f70be5527e04480b0a93b0234058549b80761512a4ccb850f8e2dcaa4bc03b007e14faa4ac6070c161c7aa49c5fd0e3d520e4259483109114462c68510a923168c260548f8c521ed2a45d1df291647a2a46d1e923be0424a45c03d0261522695c93aaa90f11fc00e464f8b1a193aa42c035007214fa991c6f3083e11b4991885aa907205496e92a4a903488c439547f8186031c00e547d901620a2914c86f245221c2a3dc5ff056d51e620f92cf087224bc49f816f22c951de40789d6a8eb158c2b98464a8e710c406484d8950f2bd40c58a86a81f465c481940ea8e31f1c4e5546f859a0c6aa36c29d175d51ae28e80fea8d305ac1b6880b1f0d519e1d1813f289605ac48088bf02f51fa63f48327105d51960be8b3aa8c71784369884aa54749e408f836b053a5042483d2a3120e465aa30c02d0161517e23684c4a8bb063c0c98ae0a8b71b24425516389f211b420f9162893713e424d4f87853a0e8c919944a9e63047c79881791f0d4ede9db87eca8b308f48c08234a8af1c243ab52cd8afe4b3429a52d78d3a4b5aa2ac80b0d5220aaa25c13f2895514e24185c6a8a30a741d1836d216d513e05d93efa7de05eaa26c78b1f0d2c461d38b10a8970e8c8a654498b9a272aa23c96513a5511640e8874a88714d4a08d41105d5272e3c089caa8831e043bf8c82a87f04140a6543da87250eea1d83b307522e2aa1dcb5b075630eaa1cd437074a0ec45ae5437875a0e841d78bb288b3161422c54358d9208daa19c0cb01f950c63e68b20a627107c989542f90b2472c2f944598afe162c599444988b211242bb542d8c8619042bb542b8b9214d2a14c4f92351509e59b85871a79509691e8534a7e7188c9f949d793ae17ca0c2cb1f172e061455f542397562c9c0c28ac0a82717bc1e24a8fa8262a3aa10c7870ba24d9aa0fce9710463a6aa0ec3fb2531506e96c8eeaa5cf1e0440392e710a950663f494179de217ca591c7c30f8e2c8aa0ac7c30f8e32daa09d413160a062c59d5413833606145fe4a8f951e2aa40c38ae49207240c4f15411a50a23daa07c3a5229946ae1b691aaa44b48948cb540d939247248cb49cb93964932918c13b053a0e943e692a324620c6a468c8d111c11446214851108cd502e3578acf041d50263848872a80f201c1d592fb23322152a02c7072611500e3848870a8031f549f249d793ae25ca9ffc6630ff504de2f086c7095504ce09b800d02654ff69ba84c6a7f71dfc3f453f98a3603e29fbd1bd10514fd64c1889ea7e7188415353f1900e24c29f7d359098d4fb640783a910a94fae3b587b8a7d3023410e4c2189fe141461053e787ee171a9f2c88923994f8e38384d6a7c31e2c4b453df87f6442a9eec7d510fe492c1db880110de21cc3d393db8c7e47ca9ecc1cb00394f5e43788732496200440e881b27ab18fc311860ea6ab0ea49aa4427a3e621b2003c427000d4f4e344860ea51f0ee4437524b90fe4a3a4b4c80b249524a64b4892908014f4638c8874a79f0edc8f9886ea79b07c483d53cb8e261c3430753c9a3d2477c422812b278f18ac20b53c5886615da9e1c11f1f054f064e48824a77f14c49ded23d0fc94eee4058914a7731f949dbc93913854ed609f922b0f9a24ec4ee51538c46454c9d9c6050f694ec61ad93af921a27529d6c47b09654eae3b487b4a753051403a53a7866a1fa29d2c42909ad4e8e0a3815ea7431aec95c8844a73f17748f5853f0ee60fe4964539d80de055a9cdc70710d94b7636092dca73311b448a4c0f8ac2303a9cbc03908294e562e184b0a72718bc20c5391883e4a0298ec5c90af613dc1fd931ca71f032400e538d883218ac25852039106480a9c5c661253d4d7e9af884ca36b25ac8da53898d0224529c3c87d270b1f44400498d8fa226329c1c877102a4e063e8886ca6ff04449bec05f02ad4a1e2af9286a6f71f3498b5207a56a258c90353798c6608429bbc57502bd4dd64a68978a6e70fe423253718ca61f929b7c46107f24a629b6c7150e1e3bca9b5c3f90ee6477a9b4c94d13be21628d4c3fb0ba246a494c5367a4b214d29b2c6e110a54d8e01c8416a6c34b64412522189824884429535f8b8212ca039c04b00e5) (ReplayFast.packedGroup 6 0x357c06881731afd39d60f181e51ace0344ac04d9784c655bc6ad8d969bf301540e84d979b2e078c6ce4da19cb2078c6fc4d5b8bda356c6cd805501ae0224abb4d5b9c1639d46d0864503aa013c6ce81fb1ab539d60fe8d9c9c1717b402a918501ae19140448d6d03fa56026b6c1731b1d3146628958f1ad931460ff81fb1ca12c965928d5f03f637a2592c1e303ca359a58acb150c73382c31c4b158bde31545d083b3198118e62f7863918a20e7c5ae46398bde0e441c98b7084c72c942b6856f04c62c5431c8e1b1c323114aba9525065118e65928263162a18e41e483e118a931162f7943d16e255046224639964a18e46f781e31c9518e659282631c06397458a88210bde45fc73e899f11b225c4a938e7f10463a0c73d863907c2223a31cc7270e9a1d4473b8e75097618e2a93d5750ada15bc17b83292ae545fe72e85ed0ada17bc2b7956522fe192c73d81d3104654ac73f4b15962a093c1228e02962b386c12d8dfe84c72c9405a8b1504c654cca938def049e3792a93c2610496386a58acb252a4e559c410856d0bde15bc2ae957506520cb40d982f505ee0abcab6958d07c222343ff95851d9e057458a5527924a549cac8957f1c8d56460f1957f1bd5549eaba82271c32549c71288231c5605d41808daeab1f07f40ff8d66aae7386c72581e303f607f4ab98deeab1b0dbc6244b158332064c58a558b805e01d2ac0c1731b112c965928e151c8e55d4abd82f506025604ac4ce591046394aabdc1711b652c96abd81e3164a55b46f54b25aaf607f4ab395750bda15bc2ae95890602056c0a8836f164a2bd405d8b1282a30d2c0a894db0fea36e2ac4d57b03fa07ec0f195750366562417a958b02e236aaac5c31f2ae556262db856d0ee2560474795872b0a3b3c6b788231ae5561e6fa88231bf15616322955cab0717b42f787470e413a3e74588231d1d56062f6856d0bde15bc1189413065645fcabe82532aff0dbc624818316b955f60b98d90aaf755d470c9523060238ac4118e251c3255e6118957782e63612abad0952af255dcaba8e14aaf342546e08dc903c607ec6de956b1ab955de0ed81ef03e237a4ab58d66aaeb07740fa90951bca55ac6b1557383a60744322804f1ad955c602781d0aadf391c70c956d03c637aa468c8d10531559eab38dfd1c5a396c0fd81fd1aee013c0ea86451d2155b670c8e4703f607f46b48e672ad7013cab4c64503a9507ea0f8e70aacf38b40f18e5aaacb559411b95312a663752ab2c5ed0bde54fc8bf8dd5aaca37546de81f31be537560f381db1ba955966e08e2303c23792a2dcd8903c635fa6d8c5b70b56516a6d2c2f7060236c26cfc5ab0aba0bd417b91e887970e2c1f043c9879638641e48e1484c736946cf825104c5367e6cf8e1a9b4b369473e824f1c5133962c18ce4aac706640ca8aa4aabf557cab0c39f07320e4c5c5555f8bde557c64f8391173d557e2f7838d072e2ecaaaec1d5002a183aaadc213013555662f783c10ada17bc2b783bf04f20caaaabc3b1074a2e8262ac5ef188e2d7c1d58c54aaab2f04aa9c18319f154761d18cc084c708fc13382631b3654746f24d9f847e094c1268d9f2a3a37baaa6d54d014155461d383a91789553e32581d4845738941158dfeaa9b05fc0ca954b832e2ef2aa4c5ef0e4e223c7414e0b8bde0e741cd838f17650f3e70582451b4903462f6808901a10f2e1e583cf1c8d1a16342820e81a303b406855478bde0f02aa2c04f0039550e1eb8e14aa830e8c628553d8bde54f2a9fc63f0bda17bc34487430e3554f64478de0aa772f14a9cc18319f950f62f7943caa6f1afc30755358d922242a99c5ed0bde1a543258724aa6317b42f786950c7e1c92a97c8010ffa198c8ed54e98f5253a2a96c38b2392215aa95c2f70651034602580d0aa5337fca93c2251b09549617a952382e236baa90c64b230954762f6951caa3f08fc2f68243049e382c6d2951d8126015406b5095a12a394470a81f31b91513632e828f067641ca898c5971001429e16b82db1fdd425684a8e2303ee370284ac1ef03fa375218cc18316a1097618c9095208e097485350619fc643dc0f99078a0bb047ca264319863244c4123905c8633090c1289060862f0c642ab8316aa3707cc0fc8ecaaa33164c2cb8076a87f054ca1f551788a2467a165c2cb1ed20b847e142cb85960b247aa5515866648c2a89c885254d54463798856a93f107c27584c294c3298400e54958ed60ae2947c60b292a4a3c38d4d0b805a03b4a4f4d079a16341c2758d1c9a0713f4681550f89ce13b46824d0389e2140c6814d0b89ca13dc685550d8d121b527c7cf8f1ff60b6c87a550b809a054ca6a55098b1e177c3d091deaa0f1c0c21784d6aa0b177423b850d0d86540e20784aaa6af17849ab550188ae18940198418a9d3165c09691eb29d2150aa7fc06f130a0564335857304221182a7ec6210c521fe2a7dc58309d617caa7cc10701220072a7bc5830b9a17caa7ac5150eb14d564079354a9e71f1c33087eaa9e313c437494ef10a6152c2aa85f326ea1302a77c9df13c225344bd84c10a9217ca8b1c6e922c61f349b454ed8b2201a40958158a9d7160c28189d68437086c110808d047953a63ea814729cf1ffc0ae94e58066189422b8416a9c7089401b80b2950b2a140c58af2a9c3070c1d7901ca9bf)))) (q (q (ReplayFast.packedGroup 6 0x62b685ef0ade15741bd8001071606bc119832905e2056c33e86192a7119f65de819315ed18661d585f7830632ea2fac5ef149229541d58a0887ab2eec1fd8bb484a315ac2b6856f0aba37446c681ef1c9908ce1e883d31c2906be2f7955f035e555c115d51d178906beaaf85ef171a3294013c3ab192500062f7837b04a20efc02382bf07aa08ac0d78dc11b0a08cc1148e251bfe18640138c45061a09e413d831f1b3638a40008e0e804f08ac6c282291bfe08cc71283d51b8217bc1bd83bf008e0afc58c8e2b04f209ec17f8d9b1c5236bc013899e835f094411585ef06f60efc02382bf0bea07bc0d78b1904f209b413d8e011cb236246ce8e5505fe08cc4cf8db31ca6009e469918d004d06be0f783d50bde0dec1df8047057e298430e830d04f209b413d831f1c0238c46ce8e5500031d8c4cf88d3231a23ac0d78001055117d6128822b07aa0dec1c080471afa08cc1148dd71b7e54f434187270bea1854530827904f636546ec90951b92267c0fd88d91aba265c35784851bc253943a98dd1091a374a2fac25107aa0e041bd822b1afa08cc6eb953d0e4e08a46df86830bde0efc1868363008e08fc15f8b191bba09e413d831f05fe36546ec8dc51b52267c08188d311b223ac4cb8971055217d42fb87650dee1abc37a85d7234508ae1ea85ef06f60efc18680470cfa230c58c827904da09ec18f822b1366377417f816f1b5126ce15f802303de38c472c8d9d1caa380417f899f136636ca115c2bf1b82383c715822b1b3638a401182ff133e36bc4d9c8d30206463447581af0bea0aa2461c3d50bde0dec1df8047057e0274186823f0bda4254622827904da09ec18f81cd047226cc07388c31b2a37646e28dc91b7e02143b181fb133e357446988d711d6229c4558005055202f400084bb2a9a374c242874f08b6147a461c0230c3a07bc0d78e011b3a39544619195133d26ce6e08dff1b3638a4011861d133e26cc0d74c4594c238546e081dd1bc929865308dbd03de37a2530c1e303b6372233ec09d07aa17bc1bd83bf0702011c2da856d0ade16ac2ae869d047208541368dd516321dcc33e87fd0656223c17887530cde19a48f484b10826298424884931d092c662b6856f06560bcc6d08e2a94c337542db856d0bde15743b993490cfa1ff444786630cd2183c506818314c519f62f7888d1bc238b40ed8dfc87ab17bc1bd83bf061a011c11f82bf0b7216d42b6856f0b5615740d88223045e0bbc17e82fb045a0cacaac810f23d209ec0e5809b003a0fcc25983d51c4a36bc7158d850cfa387a1eac5ab0aba47a41ea8d931c1a3a5474c8e870e56211a1eac5ab0b6a12cc2dc809b0ade043c1ea8dad1c123604702867d8a5e124c53043d5963219f46c38d7b1b220f546bc4b199c7a3a4c6dd8da307ab1d8c081899f07aa0aa233ec0810d06083c46988d711d6229c33e80250926553233ece391b6e1d8c08182a884a30e041bd8047047e15ac2b6856f0b5615741288dcf044608bc17e82fb045a386c7018e7b1c9639fc8f48d8b03fa07ecaa486151cee35ac33e95011ce509461288e4a962737bc6b58acf8c8a232602781d68c731a0c107425183de386a023c5ef008e0dec1e0863904a2232231cc5ef008e0dec1e083cf0c7223262b6856f2aea55cc1778328879f314c0c18b5e84a318e412883b307522e82128c5ef178a0e9c660424999f605460c18bc2808f0f3c0a88047119255cc128824904862b3c6f48df71bc607f4a988df2959f09441a7951e91930544a0943cf82a2504c0a88c452ae5098e0278c5082a3011c464956f189e356c705957507d60544129824504c60894a99957c84c70f3c700958303fa381a0a8c047189e2b3cab795750366098c2db85ab02e605449a48b13109a1af411895851b1207f46b64b1398c62dbc0c38b1882a3011c464956f02e605c41f58acf2aea0c046d2957b1af607f411281511b5a0d445894c5582e2310a627c0472aea15bc2b6832b05ea310c0b8956e988736cc0f18daa959f55d42b6856f0aba2b3c19582f502b52b3e023956f2aea06c42b7855d1ab6057c0ad804f0246075430386450c9600745678253189e07f40708c4301465602627c0e11886028c6b64c43956e2c560c18a92959f3a340fe8e5491932b3caba81b3008e17bc1e0856d0ade0ca446482af1c9607f40fd8e771ad63b3cac24acf8ada15bcaa3832c808f011caa380471192386a46ac6f7159e267a464c5ef0c722c54aa88c54869f192c0e940479c3235fc1e38263057e011c6cd95751c2a232471488d51c4608046b1804f069e074246ac8c91c5255d46bf8d9b008e0f1c13182bf0c8a074c1a7c34f02e654a21a7c99f11aa24441bc834f06a2386c18f8e0e919338546bf8d9b008e098c2f685ef0e4254cc3258dff03a607540278d630402388cac18db107c60c7c7078351199e313c05d8bb0862b048c98840479afe366c70a8de503d6388c023826504ae38a4a988dfe808f38546f281eb1c46011c714958307d5011e6bf8d9b1bca011c70a957504c618ec18a899f1bfe54a411388c902ea36ba464cde51c2a16dc2b6856f0b560bd41808e0f065621341888c42862b234c46481c9061a0c54a098e1a9aff02d46cb8e1884c7098cab78d7f1b36365e6ad8de51c2a07a46b180d12aed35fe6cb82632ade356c73a8de903f6) (q (ReplayFast.packedGroup 6 0x38546b181e91bc91ab600083e1035d106e0d780010836011a021c1af0002011c021841ba12a311432281a3009e0f240eb420b8e9a3a920d1c1a3041637040fa8d62841707ec0f78d5c834738546e481f11acd010e000841b0c32010c11881a32b01072622d80748347068c0218231044e000420d8619036606bc02381fd03f607241bc86b30d5a082c1f146b38392068c02182311886516c000841b02ea1862356c2790c8a26cc339874d1aed0de66c781751b71082ea9f874d0506191475241c98346078c0fd81fd0086089c000841b0c3206bc17a837906760f2c023820b03920d445c5861f8306325a1bcc2f50346078c0fd81fd0086089c000841b0c3206bc1e58047041607241a88cd504c7060c5d741c99c6e359471d81c91bcd082e7018d611bc6381c0e4c2791365068e0218231030b000420d95770c31010e000841b0c32010c180952300860bdc2b785b90602043c000841b036606c402381a30392082c11d826304a206143228a550c9631443ac80a72a2d06161f9830105ee000420d8619036606c42b7855d03ae183c027879d02ba08440568a87151e061471883511c0106161a5833b150a0612131c3f3008e17bc1318011014e075c10886450f5e222c72d81fd1d21098e52a801d0ce6098a105c1c907e6068c02182f70ade16e4180810f036606c40d78001008e17bc10a821304da09c452a801d07c6183c3ce879b0dea222a0e4c047000206bc0d9841b00860c0417b856f0b72043c0d1856b0ade15741f083eb02b609b411d8a4918a2191433986770ea611820d1c0430602000420d8c550c3104862b7855d02b5010e000841b0c3206cc0d783c7008e08fc15f85b70ada16ac2ae81a30a5a367c8ef91e90ee20fcc09681270086082c0e481210467394c0f18df4841716dc2d5884d0c320f1c2da85ef07c6222c356860f042a082a0e4c5b70b6a09b413d823b0d362924307864518a104866ad8da112de18540e48e311bd21d8c0f287911ace048422b94e5132a19e424287270d6507260fd81e31bce357c3b184570f2201e433c812101b21c9c4718298808715742d591df07e615b42db877123d214b4000884d0c32011c0d783c7047e0afc70a8e2b1c4a383c41186150ec6187c3c88e1b135e200c463891306f20d446ff8215042609b430792571bca18dc02183110391068e2db85ab0002213420d8619008e06bc1e385b50bde0f841f5888b0e4e068c70a8e2b1c4a208c30a82331bca07a40f58d631c4654043a98e1f095638842468cab067634aa119c26d04f209ec6ff8d9b11aa38a20d1c5ef11161c9c1c5823f0dee244458981a312de208c13681d71cb208cc0fd8d72962709ec3a38d5a9223394c0fd81e31ade23246fa46f78e4e08fc37b87050346394c0fe81e312223a2a0d1cb130bde2c640c18d551a7e32d46a88cd7232e0cec2bf89dd1caa258c0d1929e963317b42f78c0d17da2ffc5d88bf718122e7440785850b920cec3e38e5913ae185427286b29627265c473829902fe065c5ff496f9b42561c41181e31ca51bd62da856b0b561574027805518a20a1c3a98677044a118425882108d5b1c9c11f86370e0a1ab437a861f0def1bdc4118e5303fa078c74789118c8a37d237bce591b4207f43228e8e8c3f17bc30f8c9d19be0ec45d846f59c96333c0f186451bdd187e2f7861f19720e8c60646ad9c3638ac7128e291046185433f86ad131e26544b789110dea0de430fc3ab074a2e7230cce191c8e07f40fd81e31cce35a45678dea8837000402381af07930ed41f042518b6e16d4105c6ff0d3506be0008047035e0f241058e1b04a2186430f86190bde0efc84a8c450c4607341368673046e1d3471642518bde06bc1058e1b077e00046bc9095188a0c7c18287f51c59082e0d78b13041635e420d420b989e06bc5898001008e0afc37b9095188a07341368279063e08dc18183051d4a1b2c3a6889b04a2082c6f046f7989e06bc58980010792011c2dc85b50bde06c46b581cb04da09e466083010dee2234124941f0462026c58c81231afa0072627c1af162600041e4856d0ade15741948d6d05ea313a589c5ef077e2c4c6674d7980020f240d7856d0ade35ac6bc8e5d06520bd40b88db49ad700041e4856f0aba35ac6274d798366011c2db856d0aba0734136827b0c3e1ff49a48d791afb29446bdc183141135e62db85b50bde183c34d86b922a2223a30fc56f0aba0c04627441b800206bc02382bf212a31145898d6d04da09e418f8235046e0c1431487f50f523784181803508360944105c1ef0c3e00ac7238e011b3a38c41a8820a9adb392c0f78dce8c331bdc30c4d6b8ada15bc62282f506552c4e2f783bf1c36392c0f181fb1625356e6ad8de903ce39426adc1e303fa37ca667ce4b03fa39da660c56f0aba313e0ad8b198cfa29860be81831655295630381cf00392926016804f00e2075c0519266936754fc1198971850a230e32281d68c3317bc4468e2c8beb075c14243c987920f64aa143c99c320f6c7234233809e012c14241af80020f240d7838b0bea1864119476584264f6237bc5b70bde16ac42495351099186600080470b6e15b42b785ab065a0ca40e682af22a2213417b87ad1d8a08da119c1af071600042b6856f0aba08cc5e18ba106de38641948e4703de372c17a815b0cf908ce30c85ef2a75) (ReplayFast.packedGroup 6 0x4cb26f8c7c3101e1ba49104da18bae0fec6d04def8b424cba0cfc5d1283906361c68393173d06260cf8189031a2a2a0cfcb01033e2a0a6f5c33b29e537a614e94309bcf175ca2a4de582d63e1a6f1c57d285137662c293029baf15f48d44dd58afa4b3a4c5c87d13151fae2c587ea94c306045304dd38732555a683cd031a0d3746278950e9b97188c8db43e786f60f9a6e0c1f72a3536fe3e691729b7b0b7c8534dbb88b2509a6dcd43b1b6f2144a1c492b87e224aa23ac3f108e9227e1f8889e9b3717bc6cd4a7186fa29c252ac5c914a936d640391c29b670134a1f4db1811a538a467c5ef119d14f62c6853c9b5f203c1c9932e9b5b0a6c1af820504760bbc11c4dab8dd2524442b4da989ba136c21894869b4b483c281897913521d026d1c7db0fae47cc8ea8870916f149445b4da18efe367e92c85309b3b13ac20f84c089a7171c04a84d280a3014422384328f670c2c181876b0f651fae3e3833d0fd5366e29383f50b2e1f442bb4d97901e53c2538c88514771e8c1534a2d91120faa511ca23145928c65388a310efe28ea6cac6070c0219dc6b5867294e31e1c3c08a709b27146c2564a2b8f1628aa6c8c57b0ba61dfc515d1ad0a69288e51186a91455363e4ed91bd104936361bd83ea9b170e2c1f44d898fa221fc8984d8790fe36161dc83e89b0314646554d7fa1e2426c0f190389af30fcc30686010b2214fc8ef812d0f6935de40f85c69ae71dfc4174a898c0e1f4443f8a889adf165c9254d6982a615da6afd4b11ef20b0c7ad4d598e3a137a544d28f10d90d666af83f707ea181c3008b131ac20d6403786771ab221ec4438d69030629d453b8a5914f6058c2c487c31ae235bc523813f253e0ec44dc84fb239205ec42c80b50dc21ba45444d6f801e0fdc293801b003218041da83e110660df441f81bd02da35ba6b8ca7b14ea182c303871d145e0a3c375909e9ab30fac0c18d589adf42542e34d6d8b96534a6b4c1831acf533c53a43599ac22c4c6af800f0c1618343038601002a359c4439219037a35ac33b835903ae35a4aae4d6b8a3a32aa6b3c0150c0e2c4c6af8d671ad2075c30086731aca003c1ac81bd243221ec0c18a7514ee29645238a7b1496533c2c49225253d35a6007801b028e0ed40ab815f07c216441be81349acf181c00a81d5162618043398d65030629d451794cf051e41cc76881e9202135961f983f50b2a11926b1d47522dd357e4428b131abe0faa6b0c18302fe27ba6afc597110a0fcca84800f003600640b68d5f06fa04d40ad4d5f87ee149c2b785750ffa20d442185c69627060c5894d5d86fe0faa6adc51b026d35661bf8a2899bf22d40bb4ccf843608da660c5ef0a4e0fd4592c7dd164932e6286813787e60fdc09b4cab87e60fd464ec06f0b2a118262ac51518a9326627193de992b1654a7f4c5587ee0fd49f14c518d920e041534c4f83062882621c597255130de2c7853e982f165c29383f50faa2c960a3857696330edc7764b1382fa27d2544c4df14cd14ce27688dd0a661d02543c0c508fe1362542c87d27011a2ea8686d50d1621b252ac57b0be520be2e993610a69169e7de907305aa420a1accc3729750d5e1ac85a706ad1a4631f86910c1d209e413859d105d29262c29304936726cc4ca8ab29367065c0bf8b4e932b060c548496f8b16489494e491387620eac60b491191aa238e5768193169d23560c1817d161d231e000855d1691062e0c58a8890071c1437f860e8f3b33dc3c8c183177d1e360c18bc48def002400580d68deb065c54146b38d36183a038c04f00e11ab601b94cc8c3317f40dd45b9830230022dbc19103322c022aec00124d5106e32281d286f30bfc3fe434d8dc21d62187c627006206ea119c6030db106be322820a830b064c583417583062cf2068c64b03ad011e5ff804382fa2cf2000c5b90002011c0d785ed0ada17bc2b7855d0086106c0d881850ffe200417b83011112043c0688e191c2a388c70781eb040237946b1804f04660ca470d81d7069a0c3c3258c9f192a32643748e2881a315bc2dc810f0ada356c628804f04660ca40eb864b14aa084c14380d10c3205d40fe837882eb05d46c44233809e16e42da856f076a09b413c81d723a62954524809a830b106c0d7856d0aba010ca898001008e16dc2da86ad076a18640c2864504da09ec0eb8015009e08cc359823112221a6c8ed87fd11121bdc0fd8e552b121cac37a46f79ae235cc39588230de91ace1198185008e06bc35683b50c8a075c02780010c3205cc359417582ea36ca359cd8903f63562119c185008e06bc35683b50c8a075c00a827904f609b40008619083606cc0218dff1c52366c4cf88d3136255e43f082bf0b6e16d4712869b23b6183c7158761104618543c641858002011c0d786ad076a186420d81b300861acc1198de50dee1fd44448e2b030a0274118822501a254a471282851b361a0c41186150c7e068433a88d908b6115c4cb8e211c3e123435841858466061237bc00107d606ba119c41b046608c4a2d8047035e1ab41da800102e61862119c001008e06bc35683b50c32010c119896f0fea1e42119c233000206bc20d81b30ada157402195130dee0faa3c8ce5b03c637f237bc6b311121bd439a872b0f22078c72a86f71c9d1e466f88df70def116c04746f5980a060c6a646b3964a))) (q (ReplayFast.packedGroup 6 0x89430c821caaff018c70a80fa86d31dfc1b452538a3612d261dc7dd0776494a1cdc39b187555f63d8840f0a8955ee28d80faaaf311dc28784b0808310344e29485292e01029c8c4e3272155de8ee9524a5cf174c97355738cc21f9a4a3c9470fcd55b61c29120aacf174c1b45565815a03faab0d1bb0471557604480fea7571edc2e085b12756103caae555f8b8216c48f384052756557631484aaa83317342c29418aab31c24a92531b8e7e4c6c26353518a9a4d42aabc4c90aed2b4629f8ad123d112562eb882b0b461252aa8c51d0ebd15d62ba923ea6e710749b94d458a9a35123f7c65b0b12258c3f7855524211be627c86f8aa9b01bc70a80fea5933854a1342ab868a54c2013c3b1004d040e08182aa93370fecaa646f98ba20fec32d92c88d4f197466346a18d421a9c4cd86f8aa9b15fc2e88530916f051445b449792a625648e48943092e2152a9fd53f2882322a978c7df25e139ee27d813f02d60e8c700817b08d639eaaa4c62b08254b262c492c8a54321e49505547902a21e456e83bd10dd497692e83dcaa8710a42898e04aa8348ec0ab553f857e51043c38d3eaa7b1eb43cd860ea77f15fc9df55358f8605ac1d5880f27be4cbc4ed89dd245e258c3f282d9058e0d6aa99c70b09b54dae8cf936b082d4b26298895922d624cc4dd92c8aa6319743f34d4592c64d42648c6e12a4932166a28c85192154ae2aa9280aa5306cc11b48c587ea2312a93d1bd104d4dae31582369bab174432d941d1baa45ac2aa89bb24211fbe4b192b50fde4dac21c55258fba0eec43a55238fba0eeca04551f8a9e2582a8ec7dd10d9046608c8a2aaa3711b42fc550f873e0e5c65b54ff85160a5462f54f38efe20a23e0c7c11139538e3ed88749cff205443c8e7f15b9494e437925310e9534e3d591e8a2bf144c8af54cf8cb613e439f4eb987763ae2a66c4e7017638a29acc4e7017605ec9ac8e28a98f11b494189152977153c9405487a90e32ec1cf8cd8a90f0e441d58cfc9d8b1c1c762546b81fe133407a545b806e423a9d9c5fb27650b8686f82e11fc50b2e1658fd721560b3c7b95455a76225a2a22c6010c1a1ed26a2cc850f0e3512a1fc1d9085e192c26f52cf8bf64b3a6bbc60d0c160fdc6bb543d8c02181c3384d598c0e0fd430583f71ab150ee19d8c68a6cf15fc9b35433811250ca24bc5a3092d12262f5816b10161222a1cd469195d50ce02580cea8630ee4a045429865a0c943ec82baa84f01bca355379807e4de289ac65b226916a649d85a8a83f3ab420953df8f86203c1d592aaa7b3462ca6353c18bfa180c3394361807606f20d3c513286506960d281a706c146061399180a777022406753a782120aea9cdc67921c94e3e3ef87d922a1389627c8e24a6c30af42ff8416a60b196c982512f83a2074c02c864c8133026411048b7885a22da7a7d12f02f23d3a996d32d07560e8c65b532d99b20ec464b4e9990f63a62985c5610ac60caa982c29324fd4c0e1f583e1076e222a97ec44f25f94b9e2bf924284171884967820a9ae735cc65752db8c5a06f2241c5c70d26120a967c6030da94aa62b18328a53b17f430487b4a52f46b4a475249900e4922947c3b725fd49c61a583451635499e192832d02920aea92cc7dd10e5495e4058e01278149266c79318a3871dac72e51b78c5218ac2a251ad8bfe182436a51a9876e0f82700c5eb1c0146362bf85891a1945fe23684e50de653bc42c503b838640ea8b9c4e5294945b68b59242a20322041f550ff818a4e3a878c0cb01f5429e44083e8a13f23d417650918d3a08ea847c631037942363a880faa0fb41f41d583b3189141f666c83a718c93e1e3e192e69d8b145426d4e99902a212a74ac70b0196136a749c5ed085222da701c6610ba20fec7014e9191024e6a747c3a913ad3a2e35c860e9d0f0eac9984e85876e49223b2c2890eca0a1a73fd2dd109539f63e193ec9cf702d426f4651839a194273bc429150d39d63e393a6891346f48b585d70afe1dfc29884890bf139ce27b83fb22da17ca733c3b907c1397631887b49cab18a4a8694450da9120e38c8482990b1dfc3c08c84891312244124e5389ee275a727c65308cd39361dc94b49c7b27140ac4e3b864e1f9a64fc3970722327a0c6d561031a2eca71cc3730f0220a2715c3dd24ba209a714c6ed28bd389694b87ec92cf1e0435488268d4f1a9c35089669c471f9419388249c431c241dd82889c3f0fd429385769c37172c9074e198bde14942ef88150115385605180a90039383e2c8812524e1380e2bf8e029b2b031c0e58d949c1b17f43018676821f050c0874e0b8ab615a40ad4e098ac24b6a02ec14500b91d2e28a9432891b03ec3a58286879b38241e983cd20fe420424690849c1338241ec908f212212348464e09a20643fc24691009c0f381c1eb83db2115381e83d83d921c10f4670383d707a20f6c83e4e079c0e41bc1ec90d29c0f0f4c1e6906c9b2b10b402e4d6580de36546b2418d87220632702c46708c218941084add902a1c2443c886c91db140427e84e715b91e0e4ed922f06b517e629185d112c10aae3c18777055623b42fc47e78fce152c3f74e03a6161fba700c16b277535ce2bf8d729bff0c2c181876b05790336066894e9bfb280400e4df7828a019c0ac4d9f8b1217441fd87871b3d37d60658df38a26) (q (ReplayFast.packedGroup 6 0x1bc2ca93a3000e484c28e95470b2a15c460781291c09471640a887923894ab640a88790c264ab44365581813a49ca950c815254102ce04580b2aaef205443c86c11b4555b61c588749b47368c437555f88ee51ca670c50309fa3382679c4eb19e5550631582109bdf385407a439b9c2a08ea1cbc397073524e63e1890111fe24e44ee8deea6ef15849bb5405828e0efa9f4c53f261e47a2955c7c325554a2e2f080ad0da655e264ac06f0a3a4a2c64a80ff0186031c94d9288992b01bc94580c70a3a03fc3d9954d0152048c64a53b981ea03fc28980d6a59301bc2ef8e0f0082007470c9580808316540958040a4e703d407f80b509c2130a92ac6c9070515d62ba9546993f0e7c64f524390f21c24363851b0eb545b69f4873e928f0a5432e89469b2b01940a58d949b431e64abb47b38a325592314c7af24a9184e43c881524e51686065870b0c25001e0c0800708c7060c67d4007830217ac00385a10a461dfc2bf8a610f66060c67b8629194204fc3e384630a1e14646788ce7083e196c9dc44638afe1dfc2e9846319ce196c6d044638afe1dfc2e9806f0b2a118a314ca6103021ecc0c18cf70b421dfc8d98ce722da31d431484e1259215fc2e989d3139e4a14903937f248545b62bf8931101632ea314c00714c206043d9818319ee16843bf91b319ce196c52887e1112615fc2e9852319764bec4e489d31c024a1423592430a6204441fc86290cf205bc79747b3800e16842bf85230302146c8b68e2303061ecc65087c7280a26e49c55405827e17ac8e4895f2456107420f940519f91ece0c085a1030645b4711877f0f6631d4a99d27922d626ecab947b394c2001c0c085a10306294428d857f0efe174c29685230fc232ec97d89c913a63804942846b248614c408883f902ae01a431484b50d961b0c1c381bb0f6518a60ab8069015a02941c3954126220ab42d98307060612ac31481baa2db001c28d8a610b4215fc3bf85d3030217ac03785952a0e060c650813f0f8e118e23186530fca055c4dd811122d9541e8d98a60a77f568407f4da18fca4efc4dd83f922d646f4ad1924302e2209a2d0c18114c21684417c18319e9168600387e10b4220bc6d087e11126060433c81832b4e33dc32e90f89b431f84003882f0b42224c0c092bd0cf2060c63a8cf70cba0ddcab6482f8a3220ba2d0c00703021f842f5851b2a0e20bc2ed8da10b1254cc0c18c7519421e041bb8335258604fc3e38e7519fa26e44dd91bd105216844af841d083e5016a028cf0aa67060400395070fc2146c4178da10b1217742c8812d23d21dcc0c18ca12b5e56b2417c64f025604b44175507800e146c3f08181257a051ca7685db105e388ca83818318ea55cc4dd91bd12d232eaa83c781030631d292bc6cb0479388e0c08da18306339a417c5910bba1494327840500de557c09284610ad62314045847b1c4919564ed916b237a485a244c345258511be2aa843c885b107c271843a80932a1c06295332a0e15c40ea83c10659001e0be8181085a060c5958a4d149e33b467a8da119ee56ec6508cbb0f8e04fc3bf86f90d5215fc29185db02c617ac40584890746495c4178e23117224dc0bd846f08da044c08e86550092001aaddc77f19ee1be4adccce72367051c91f4da1885a06040c18cf50afe1dfc29185db19da05f459585eb2366328409f87c71b421474037859508c6194c3f293bf13720fe44af841d08c136863e38cf50afe33b4673833b1b4146ce0c0817d1656051c8d995b7a47e339a8d9c57f0efe176c0c083fb0a6246944e792c8885b06048d9818319da31d41bb8781085a33dcadac9672b67273c4b182aa885b06048d98183085a31d2ad8c05503ad10b63c0818102fa2cac21695af937646f4964d2fb197510b61a287810b222944ab987e719ce194c28e806f08ce383c21692c8a3670604ad78a6103064af46768cf72b4e328465d813f0cba293c52685db02c617ac1b7880b074646cc6f3938b253e27244e98ce70a8e13ec4b28df382f611ac23680b51be633c2ad7c18114c2060c95e812d2b4e3284ad78cbaa4c704fc1d69262ab5f293c5268a510b2246cc9c58ce700de37dc70792c9a5922d228d9c80b027e0dbc0b187c7074648d415285db137226ec27d88fb120a46f40bd831d06ba4bec41581c3038a1a0c042820f0efa46caad6d38b253e339c3298984ab5718ac31491deab531e0473a55a786763282ad2c4ed083e4c6e05d86ed26354fbe276841f01764fbaad1c69d096a56860568b4887fb0ff444e559f8dc24e42acec86f10da1c241de4ccd81961362663c0b501f5330e661850309d63332661ccc309e2331aacdc13f02f556661db90a6ab2f2774acac9630fc955ce1a29572ab274c644aa92e6ab230edc1f4541d92f653ea9f7c3a70dda4fba3dec41f0f7904662e981189c4b1464701c405095937564e9880d92f6483a18dc4f91ba9040e2e8857f0a4604fc3e385eb0cc2380c9c593df276e26e44dd842111f647248b5831b265e507440681028d4319747018e25083e533c3bb86a08097012c00e558f8536070419553fb8afe4fea712c5891c4956360348156ab131474230538b8b124e2aac3c16b027e13ec47d890502f60c741ae80b50382081414255858a3603faac1c77f2589560606180f4a71b4e3425646198252055a10ec037011a) (ReplayFast.packedGroup 6 0x33dcad0917f09c2143c678841f11ba338c496892f256a314c941916b134e1aec0888123253248ec1fc847b09661b4c5a446bb883e10d43f086790cc2382435d8891181d1aee0a385e1102a0eeca928eed065a1b8432584530e1e0abc4cc860f0d7618cc11c8b489d57051c90985e10a361b1c8bf8eab014a15840aa923b255a0ab4988832b0652170c1e084ab04f654043ac517f80d24e341fb85c308f63aac91d81552621455653080490302055c0918129192a060c9df84e10a1e33c4ad08137083e060467b865b14a244d66718c531c4751fc07a4ce3851e4c6a64ac04903025684ac24c91a77a14d249cc7870afe39d43f6c9bb22d649e209bc0491c461464530859500de04dc3f681810bd64e8c0c18ca119ee33d409f85d5192204442bf85230f8e197449c4c91a73a298249cc33b2b4e4edc4dd841d22d64dba204c4f119c504de3f6804914c2146c71181370b2a01bc0ab923f0ae6050c2308409026904de5308e230b2a01bc64880070092146c09b87ed030217acad19135030633f46508cf5192a0ec409f857f1272314a89ac613238a0bfc0ab4f2987064712755d3a322f201a40318123003a11ec052938c8fdb298402487e10b221fb4711806f0a32479c20292ca8fdb29842c880490a36388c03784051d5648fa37cd3a322f2017c0888de286371e1c37c404983060c6c3f68181009231d467a87872a65252e2b4814524191fb67948183063616244a580070302298489a8cf71942196c3e3833522aa1fb2794c1831296001c0c08a61226a328409f917f1e5233f28bfc1810306001c4a58ca10636162421a8a61226a16442ef881510f24f243b98e7522ab26e447d944b1975252e0c08183129633b27c9c28f24fd293e21785769297252c5308007063616240c08183226a33f41a2866127be32ea4a5c0070bbe29840a38591063610d42c494ed0302060c89a92130a4a17bc40a87dd198215dc3308345083a3e4c67b84f90fde252c5278cf1169210c42179155138224cc21f843900be0fe470791df003a1e643d5847f22a2183c9e582170d3545562c88b49086a1494ab9877323be47a48dd8417024a18ac00e8e1508fe171c04b82389f2720542c885df1f2544d69098c74a267198484bc3450fd93e4e43c92a527910c6e0c08183063633f40248c751922328409f8f29a81e32ea727c6e926d24a026f9c145247d37be8aa817a992329840c081832b7115d62e5917e863701240c0818319da339c63a950719421f1c19a857519ea15fc18d457594c2001c2ef804100de383c0c080492a0e15d467b8c7519420cd43e3859514a219740af8145003a386464882ab0ee6477c63a8ca1066a32ec15a829d28ce42bc05a844f889e03da648ca51137223ec93192c918a5293e27394cd2502324462949cd8b0a17243c3942505552606291929926e6257a18dc11f284109e69ba85f2820747c48ea404994c2060400382bf2426260418d8183149a293c6768cf519fa37bc4e6804919420ec419d810280930604530866100c6017c003921319ea29440a382790222048c6eb923b09c2138c678847f009109e653081470302001c9098cf507f6198402f858902b638242af8279088237cc4964279828e294427084e319e22a1c91d82ad26220ca419585c3078209e426c4def930206040c18ced14c2001c9098cf5063637bc67b4df3a39233f4a439331197537be32d87e1112210d433c9135082a4e5c0948c0f9e5e05bc7c949cd8302060c5308007242633d42918981139a37cc65049cd83020c6c0c18cfd0f8626046768a61000e484c67a83fb0b1210d49d181570abe04440918129033e10544a9895922d6472449989bb139a162433087ed0872110420f81fb19e2145484b49cd94a213842718cf10e962a1c629801d076603244e688588d43203c955431b930216245308007242606040c18ced19ea0fec6f78e4f19ee196c27c831b00be110449989c127150c6e0c08a61000e484c0c18cf5130233b47278cf71bde205427c865b0f8e04fc1fd8523149e293442885890bd64e2c19d89b913820c6c9db88fb126626a4088841f0842498c2208c0f19e21a8462981e50e3255b418e4e4f800e06045308981030637bc3e3813f242633d429185890bd6198419d93b7083e4a846784df38f8e04fc2c481810bd619849c5833b13724edc47d841f24c633c43a58c529bdf33b49098cf507f6162421a87e119421f746f9815700be01a433084151bde33dc33c84f91bc644cc0b780f31e5137be9508def19e2252c95a842c9be732843ee8ced242633d41fd8589086a1f840888129033e10544a992831bde33dc32d8de3063619e40fd90989bdf205443c92a110da567c678498194c2001c90981811bde388c0378595274637ca49cc33b130223ec49c89b9083a393c94f4df382c617ac0c18ced290e33d467e8cbb1942203c8cb813f13b627842fc88bf1be537be7118a6100de1654aa393a302c6001c9098181030633d467b8cbb194215fc1d1813f1bde05ec45d95ad92c6569a6f7c18114c201bc2ca93a32a8e060c6508cbb0746001c9098cf50afe33dc6f789b92b4f197494f4def816a0604530806f0b2a4e8c65087c7027e001c9098cf50afe148cad185eb11f6257c20e87c7027e06045288a6100de0cec18e81c100ba37bc5a455a38286048c0ac554794c2))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc4bb896312e64a0c69b95a70cba2e4c5ca8d29172134de5f99583173134a6236877f264a49ca66dcdf31a8e336c131880b0bca05a41b7818317be2fac5fa8de708da148ca234cdb9a86336c69b8d291806148c52a846d1c0225caac4c8a103ae1914232541981264f9a9f1c36d27c5505e0c18b98a667060c5fa4df3830630226b1c06f0b2a45bc6b185732b1219ca69cc1831bf909e66b282789a57292c5238a7714f228dca348a169937060c50d427980de383c13c8df31c29319e2ec85db1a4931362c2941692a30ddc45cc7812b69187e049822084f3578403780ff0a26138407a80b5284e383c3d9916f02ae04e40a3812d025651fcaf3836304f2254445c861e98831e04a0c48b982c6060c4b383ad02f622e445e91bd129a31046268c67199253346654c67a8d2379c63f4c4d990e519c6694c419a9a34cc9ac8d2492cf312461c946918c5187e30f8183187d187eaf283a70c3d25464a88c4119360e9caf2495192a23134633890d874624324a8c3ad12a234e46958d5702c64d624a8c90d03063352486c80b02d6497c45c922f06b6060ca5c427984f22e6c5ef8beb1812300c5d7946d16da327c405816907420d6c486895084f3259caf1827917064ccc60255e38f8e2da45b78b5916ba0cd4a244279abc609e45f655e3a666578c5bd8b75129246f46f3427997fe2f842c285cf04f2327a999c3350f8e1e04a0c8bab101605a414e83a12469259e5c88b9316e62e645ad8b9d193e4ccc4b355e7a3020f82af2c163030630fc6568ca926b232c2af1cb7b16b22e0c64f8b7cabc301bc07a8e0f06fe177c020947f22de0f841f581472bbf21ec1e255dd83062e6aaedd2db047606daaecc57f0b0a320a635c7c30f8e31aaaebc28f20193bc62c2865b241e3bc43f255d58062574e31381bc87cb0e241f255d18a56149409a4c7b8cba198463d55cf87f64262ae6ce09065138f62c8812b1c79497e0b5813f074605ea928c5df0d824944422436186020d828c0d25f047a460411a525f80764b6c0de823b0bfa024c1398220a167164492f4fef9822060c5a042c985923f4c86082d521650b261648fef0586437a164c2c105923f8aae5c29d066240529dbc33103860a7480a4e43a76e390aae4d283239213129ebc3b70fba21fc2c793d6a5971f4c3e7860f1de64b2aae3c707102a2a1273bd1c925061bcc73b8852ab8b135c26d8431019d570e2cb87fcab831eec61b87b480ff01fc05055bf809e01daadecfb51fba079c7ce55bb9eaa0b4c7f14a3b8c9a4f124ecc3811475142e28589d8ab73179c2e593989f2f3e5c87e82db200556be3e3833b24c556863ee8874898b131c2628555268d567e3859154a06b0ebc0e19034ab2b31d40c18b76aadb0ad415b80130c0a0762aa3cf731ef20b8c7aa51a38a96468aa24c585289149262e685850f864c644eb924913ba1cc4aca5533a2c226dc13e827f0659475e8eb8612a85719b433391f29c53220c8e649b58f4a163c4da4c9f89ce38a20c6cc9f031937ae2c48deaa6d30ee49b4539f8af650aa679c57b19e546362c2918c833f15f40cf4df78b2a37da6e5c7471b95026634c80988b9316249cf44af8b9212ba903c57d240d4f262ef93c8a647138c99153b58bd24ed28d3c57d234d4f3e3ee93cea8631f4443f9430aa57155442d550788f21a6aa12c58f2849512e3b587baa6cb10742aa936509bd509644287a1240909ae13588bca84319a43ff445faa0200cc20c862f0ffd10ae333842b08bd1c5e38b84dea8071c2454253e784764b6c11a53e38b9a15ec51553cb87ee0fcc25953bf904a0b6441553bd900e20aa9dbc52b0a520ae29b9c71922a94dbe35f871c99d321642aa8daa934f10bc26c44098812269c67444098a0610226a3c5cd0b92351a9b4c88128054c6e2c791eaa62351fc07c523d8af648f2968c3b32a214b2e33487fa9cef1394a9547858f0a2272335c5131ced19963358664a5930fec9684c93874e324a952c5cd24991996332860ea4ff149c9f3523d8ee650aa90fc65b0e71483625984b508ee14828bfc5cd1dd545ee3838892a2ab032c287913588ee136a7a0c6d310993aae3c38e749ca345a44154cf38b9214c2286c4770a1a12c2208c4110a7d338e1408287039a1c443074ccd852e19747a04c958efe1f924dbc4770a164e923f6c7dd076e21ca35dc477119d04de28a93e2809310a42d040078fc2001c0c08a61009204dc21a86bb0fda017c0c18a5118ea19841a295a1136e054c0aa8ccd0bc214944ab847b192a19e487c8e511e2e22440b9881521b2171c41d883d012e477cab08382936f0d1433089b7199b33d4607c78724f248f43f349b78cc2294421a85e10fc216448f5853f0ee61e643d583f9136e107420f8cf10a1e11dc98493cb192a224433c8c0e992b178490f49b78b121f9c8bd843c8fdb060435d818318ea26dc67a8787192a33dc3f682aa936f29840ab812b0302060c0248a511c1e56846668cf10a1e11dc07b9473136d33360c0804914c2060c5288c9519ee04dc32d8e0f02ae04acad0841f09da44d24d3c50319e51aee09b858914c201240c080070bd6484c35d8183194233d409f87c70a46198419d929f276e26e420e841f11f633c4931850f08ee333462946bb800e29840249213026e162421a85e10302455402f818314a233d42ea86611d56) (q (ReplayFast.packedGroup 6 0x2002b37d02103e64022b36c57d0a693b0e9ec8ec2acd70c340e18331053a599480a566982fe2acab33c11127394f6e3e8956327b621baaf4c7d12bd244c2afdc7d12bf5095e8058f3d04ae4102b32c5ef069e44bc2de9380acc709ec1a75661807a1052b2fc4a3278d260628e8980a46748cc18b41d383a60d3c3ed92c0acbb060c5a6527f8032006c0b6927eacb71f1c9665659830630c2b2bc6050ced4b3608f85d5259947661c691d8a907177c40a9482acab1e548ea44a5894a4bf2b29c62526c559462c891deac9f17bc448564d80664f1ab25d18f0a8522a64c488a8ac93197486c538590ee4e12b1ed63d033d591e44483e8a93700fca4d48ad8faa165c93b88ad0ff956063ee832ca2cb107c236958122c959161dc90a6a63f1bcc98f56438a564a52b20c817269158fea7d86f312e64a0c8e49347a68e3672b1ec95325064e42b1dc58f0f52492a98dc7a9263558e62ef85c6ac6f055c704845b2261493e9278176ac6b1ea48595417a85a19d2658d417196157ee1dc85972bf54db69b693829457174c2be8a2aabdf172c27295eea6bf1784369935e895b11dc8b08429095a03b423056338b26119ab18cfd9203a076c83743618c620d82225c5770896057ab17c44b0ce9538e0e9834f29c558b62ee8405095558aeaf48754ac531e1c9b3544b9102548a990c7d50b2e49dc3fe862328953be60a1812323a53a8e3c3834726cd3a7e1be8d57910a0faa6a2c38d24d928e61c88a389a87051c196815f02b6013cac54b9990161e041b98341053a1f1c5cc859f1c72272c4e4854d26412e663e3835b246a35144844b2597062eb414e8b9894ff0e445c24a3994fe2e1a518ca3114710e461c88c090f162fd21c8c7810f0e2fda06fc39101be2e2c1c78b5a81bf0e341ca8b5c81b7037c06d8e9e94ff1dfc5bf4a6f8bde2c921cbc14513790e461c88396947329bc51c878b14fd038e75180e31df132163bf878116fd311e6428d57191e1e2c6a14c3d988e2d7c1d18c3cac4f051c1de494b8286252a241c5ef10be120a320c641285a111420c858f0cf131be33a86730faa31bab12c77f25f64b649735623a1c23fc40ee9030ac43050c15e55478f86565c74353d983ea07a47cf42e5902a4f62170d54705ca0b82171c2e31f85587e16682c8ac3b587416382dd1f8958767eb82d12155586e5b4817d162d58661db87dd1dda457443751a787f6469ab0bd1310c4635bab0ac7492bd1584e94191c9250258462aa8852ac1f1f0c778560d8faa0ca2b05c1470651582644291e2ac0f473c97b802f026958162fd86450f761ffa931c33124c5580e8cc8de6ac03081411d544f883e513aaffc37b07c157f68b494a4abf721fc439924b10de200438a862323e557e61da83e8abef203c1d28783853a1e0c8cb55f5860e04440bb809d2bd93a06740912f206d57ce405836f02d20d6aaf8d07b07be41baaf7c6f308da53bca8852658b2e49924ecc6c9110627624cec983133957b611d82fb0471427e4e781f3213d57ae02d81d4abd325f440d8a84a8ab1f1ca24526d90164ec44144ae190160a741b6945495472a8c0c18ae09d9f4bdc8e781470b2e1f4440a887724da4a449c0927707761e4c3cf8ab90c7e183c767832aabcf21243fd87fd0c824ae2af2c14500ce45baaf0ceef232d3d0e05d8f428d871b0c30749c5938a4fa2ae4c7a70c421fea1cdc2ad07020e6aadac3a90d41560e27294a52b7225ca494c3ef1251558e3e888728d6709bc32291848903120434d85c5013516ee29385290b7616f4359554b8c4a1062978c1470b2a4bc2a2fc6452771506636584b4a77322840eb80590aed22a645480a0a753115c8c0532ba65606040bf818315914caeab1954b15354c96008800b00e949ce3839223084d26064c09288a303189433b51678b2a231400e806708c1458e1d89162a28b04449cf4ea592e6393e8e4935499d3472494186e92b9205e46744d7380de16542ee84050c9e14640208461024a2314052932a9ac7056c9d481569a6f34dc16d82cf216934de7bd82c31ee1062e0ef81f1202506260c48af703162caa694c72d0e66451266fc00b2831336e2738e4e993f337c4ae490d856a01ec085815884f3041c0b6420b930209e403787b322de055c9bb8143028a051c0888d651c2a509c07a8cdb28fe04a401d803d28ea082c139918104720dfc9678ea48417194c05a83e107d20d8c1bf820b111608e413b8875100a24346948c9f17b62e045fd88b917fd327ea9f8c67193e33446f28c829a5332d465491671ae524365fe8d511966243466a4cdb80de45bc0a181451aca385407a9427028e055c13c87b32772002c049813506f636341f08235047606ccaa08d632bbe4b3a64fc57f0a6a32448d287c7139e32d46348969192d260613c806f0f66359491f8143028a3854a1380f501fe02d427085130b9e260466d818318062f7c5f58bf50af617cc4b99283193e517c5b686e91c9a302a4c0c58500de1ecc13c85951aca48fc0a281431c2a173c07f851309c203d4a1381470272179469485f312e625d44bb928322d6258c69b818324f249cc5cc929f0f8e4e743298111130149ce05a95a717262e445b9945f24321ba443d8b9e9a8f04a4a3f4d378b0a060c5ca95a717e534a62c280ff09c217cc4bb8963030634a45ce95a7180934a607f84e10b0a) (ReplayFast.packedGroup 6 0x5b4529835113d2001c5044d39902a49fa610c16b27dd2c4e41491bd257d2a263698a70950315ec739414d90fe003c00d814d1dd204c253ec333053a3da20a6c7d110fe17bc1f9858f0a7e16c443783b7029929ce6af94b1058e0b44add416d94e605b458989f294e705b40c98a659626285a0b6c16d14bf358450b819713cd0f8e1dc83e294af0f141f042e385922904171961c94830b2416c961c947f0e8c1d28a2086a3065c528418b90fe558a0b6d6c11afa062c1a8816d1936181c11684c683431efc4eb416d86a2062cb608d7d02da0fa44448c9a82db0d441f9816d03425ae40c18a108343003c30081bd03421b660c189fe83430c34303801503ae006c30682bd184105b61a8857b0716283cb608d7d03421b6440787cd02da01bc51f416d8f9a21442bd852d0342165c507800f0a4e006c00c815f02ae05b42b781351d3e35dc2f18d81147f060c50584eb13ad1b661a896c11afa1b64627852d001e006c0ab813510fe35bc17f83ea8db3283cb608d7d03160d4403785a50a5a28fc32986d8947f003c00d8d8914fa222489887fb07d6382417f81348db313ac02f92bb256a25dc52a4351ad8235f40c5860d0036181c00a8a7511120fac11682bd148e075c1a8837b14510d460078601146e06f4610422d9112165c3ea91cf2d125a3490241a18b9e176c2ea96bc831706842e7818a834306841a88a7a831706840c589c912e61c9cb608d7d241e08b46c086d9141b060c5068a1f14470dbc6f344c7801e006c00c80151a7108b61168a5e8343062c4e489730c16181c3938a0f2d8235f442886e90e36288c2e7920f1b2e068423684c7028e48fc2d2c1831415131e51f8d81148106868cb89df129a13c452a86e90be6483ca7785490b4a11b423884c70e4e1f841f681830342295c6c086d917c1295e1f98a572a1229720d0c907232e276c91783a5101e06944ef87cd25f60dbcaf9882b06ba0a94352878f135e46544b581a10cae18f2511c80f02d2288c5239197074a241c4ed8a37245e3a7c53c85db06de379c415835d1452298c34e8205015a4d0a511c7270c0e18040a38c17247e19d452c865f1d19062e50791c903160d4453d96bf0756285a1a8d6c11afa05a439385970a4e0fd443f8d6f14de2a241168773142e291c40a8cab1b020e8c53c8c6709c20d445708ee9146d062e50796c11afa288c2e7818a94474724306801b101e465cb5f86e907160eac42987bf1446051c8e7832905760bc41f04a23801e006c00c80151bf9062e39396c11afa062c6c08c4f045b181c30086751b11062e3038727141e5b046be859707e6149c1fa8019002a1b645118a6510fe366c5378ee902d22a242d88805186e36cc1f483eb10d20ee41c480d703b203d41168a81031629cc7f24a818bce35d475392f91ded29ce0fd81e9202529962788a6515025b140b4836f2b72379c2a395fc9447283cb608d7d0e4e1b64278835110fe299453996c50a4605a4adc43518c02182c39396c11afa1b6436a860d00360064a958d8d043e288c74b905f2276305c28f82bd00de45bcb1b90cf24ea0d4417f9124aa57003c30686010f765acc93a91d28db30fcc007860b0c0e1804a8488851aba1b6453896b31c12055c8fd9130917b23044f188bd129a1ba41d5952b098d5b060c096c0ad8b203c4058a80ad870cdc14a83dcad83066450b56bf901e1ba442b56bd87e629e4a848a6cad771ea40984e1f8b1e1f5470f56b98f5230cab5bc5910a7d5ad63b98c338b2230ca6afd4b11abe0b141678fe294cf15ec4984a0f941e060c53352bb8b064aea055c0ab2ce701ac07f55cb8306302a9fac5df23bd3a2e3628e8aa58f00ec17d81b684ab45bc2ca92c6848759cc12a824320114d0e1bd823a8843107c21093f4992b15f432d8c94a61b4c643bf9342a48b04b492249378ff64c343ab455989c6107c29185d107f624dc4af8559127e24b44a695caad67006c09a56b18676198495556af8d961d6aa3dd47b03795a9632e96a4ad5b00c403b56ab83de404ab54d22f2be55a9e19d8c4cad4b13c462656a3a19a43e4188903c9dfb05cc0b88efc9e073c0c0b98feaaadb4094ab690b4a7fb53ec20f93fcad430d943c1569f875e15d2b4ec2d306b55a6e4ef894d2721524620f84ed0dd2524499d4ea3822a1754751564183ba41ca3cdc79b2c8130ce096854296ab2d540c18c32a5fb00f497e5699825a4c6aa8fc6e92c262722910c8070f86139c236935d0dd2547c9105447a88e379ab4bc9c91bcd37c66f8951faa3e276ab30c7cd10b1572e216805f22c9525eb30932702ad46c6a4b91b09477083451d4c2186620a74ae58fc303b6418a558c19715452abe6108ab109ee2abab4ac78728215a4eb348b4ea02b408c7ce82d120295a461f58b48ad1f174cb36568d828e5a2e55c832aad13051c0af95f91d915a1e3e98663100153261da8ec89f770bf4a644fa39f4641c480f81db1fb53e8eb438fbb03c63e8ab43c1dd03de403ab42c18316ad5a0e7658ec103b63acab40c8fb229d59fe30287df2cfb0aec19452038bbe163c3d09202a5471e1c19a92a2a82349e41b5811f282152a6037923f2bca055c0a194a8acf7188c9ed567983062d12b3bc37d247159d637d869aace741bc120901ca79f0edc92c8701279d238e0c188e2829b005400d814d1c3d59c63e885932856))) (q (ReplayFast.packedGroup 6 0xb847ad8dbd1eae0b747c042c985c658741644fa5828e0caa171d61f05c53d6e1708dbd05aa0b647ad4f9da2b20ef2474c7d911d13e667cc8b2b031e2b227ccc19103113e363bf899a987b037c61e4cdf8112337a7b4c80724913a9e27c8ea69ea332e495640ab8a3202aa794c81d2ce93bde0a395809deb0f1c0034ed59972475a765c7d12c2d2a0619a94548b97172c5404ec781da50ca760c0312b7d319e2e78c669ab3356403046ad84621ab24dac5dd1369315662a8060997332e40304eaf8746561a755ccab2a993a9e2bf92c89d1f486c7944c918afe32424a3c349128d3a362c893c89cf316248994d778a4e35da712c0ad24ad37f62bf8eaa9b4f174c9f04d818bba3892013c39f004d083617d803b02610766a0981d900b208326b5c64529922b3a6b3c7d30c8a44c26b2c889238d34e68a8938f193707341964c4f8306323256fcfbb2c952a362cb889294cb09f4a904a63848a021431c4a6185e604348c44a2f9daa1a4a0cdc19b15c6063c59c419b8336065c546419b833628ba52ec1e503c65a0a208c5dd0821296e52d8a5d22b607f40fd8ec694bb296c760900903fe408252dca5b14ba07940f38eda94bb296c76581ed20e5296e0f181eb03d23b420f0ca5b03c256f40f181eb1f79296e52d966f03de07dc8084a5b9f3a3e640fe8fa483c3076c0f0964094b3139456f4a3fa1963e3416290f294631f34a754a2f83262b8a036c06d02b1289613b8ef4941f2fc45ff877f17f928365e1867d97761dfc5e045b794c216dc33e49f18bfe4b82438c81510f221c24f7cb9514ce2dca4f2c135003a05144ab4935acd6318a3e0c51d0ced1566003932a80c301842ac86e38306292a305c5a3242d181ea2281310a8918061ba91be8b4b01bc8b8455980c2280a232c06f08c9131e0fe81f71d5d12e62e5846d29de584c42989730a9617ca1f6c5cb08da201ca7843518dd21f34429416d8dd24d1a089c3f3001e006c2c785dd23be5aec2ee8c3680c305b40308a7703062872030c061147e0fb403085cf141e0d442ac8585022613c42f98977256a25d48de916b02da18043058d9b0b4a131c5aa84b91449131e6c080ad287a183400d8607002a296c371930321b20af40eb90bb20520c4426346e386de05cc52e8f0d257607ec78b460b87da01842e78a0f0b0a182c089460187da01845078351022605b430085cf0b0a182e27885f312ea46f450646018b9e161427885f312ea46f48b58d9b0306287c40592fb242e28941bd8a308b4b065c4f88aa30973202c90b43ed94be05b46b283ed0ab2147c2f08d3900c2283c2e78585022613c42f989732392047462743ed86a2283c2ac80610226173c2c284f10be625cc8e4811d02da32aca1e83ed0cb644e443d8c4e87db32ac2d2411d901e4d3a089c559193601862ac835102da283c2f38a7502d229946b58a791016176c1b78da714f627bc37386e30dda28bc1dc860114da148c2bf877f2c4a4bec089811d1392274c4e78915126a4a144b18473097214c403092c5148d01862bf89e507da149c1fa8a6f0b2a359c52c88dd0fca0ffc03087c08c0329e453a860b0c02365c6cd8a4714c61b546ba86a91cf20e8c50b49ef9ad629e41b785db101629940b4855914ea05b450785e713de29b46cd8a6309ce531cb4b49ef9ad629e41b785db14ca05a42ac8a7502da283c291857f0efe58946ba92fb0222298c4e9893513de359ca658a5926fa23726d3ca790bce4d7491089db14c646f46cd88290efe29b26b5ca650ab229d41a88a0f07e6369c53d8d6b101e4d3c53689dd0b22484c2ef896323be28dc3b982aa9b4f29d4507860b0032181c00a887b1c9a285c38f8a2f01ae1bb405d8f509ad717542918a6502d2182c2ac8a7502da283c2f383f30c0e1c6c53d880f0dd24d3c4ed89df12c225344d4846d14c617844f7943d1ace532c52c9137083e14846b5899893df36044f7817f142d35ae0568a288ab315646b58a649b27466441549f987e60fdc4fc4d6b8ab228fe0c9818313e527e62ee8d9293ef1f0c6ad45598ab2297c1a88a0f13ee27e43e18c4e93f335ac4fc8da7189e173c2c2800f0036006400a880f0306282c6fe84eb147e275a6d3c5cf1ad60ed41f083e906c6221cb6281831416287ca7d8975237a4a9441489ff0efe4af450849f9989e173c0c18a0b2c7e27e26adc585101e3a3a4fbd5990bde27dc26387c7030627fc95183351422512450f88150bbe49fa4fbc8811b1a060c4fb455986a2297c6b5816d141e296420f85891d1a291c2ac8a7b1102591450b813f0f8e283c2f38019002a035c51780bb24be22ec6d3893a8ab3285c523813f07461f1c6b58a590b12179c6ad8a630ab229b41ac8a470f8e285c1f98a791a565ad4a034d5b9ab6366c7538a789d1b283c1a88a5f142e35ac52c83f31dee0e2c1db83b514f628bc40787c326463a345314ef7a14e0fa453d88870f860eac53c930d280e29b43c092bd146d3a9e9868a6c94b7198432e8a5a86d33a9c1b44ee98efe2c4a753c32727f53a5ea519375272134e62f78d389aeb202c2f3846d288d0d461a881991ae93a365148e738a3602b4a0c4d9b8bba35e26bacd7506a1365e29383f50b2229ba6bac181142d27a6271846d083e4e444f484c29ac3145c365962c9abf0cec529c77f27f60c9c97d49e984ca094c12f900486a3) (q (ReplayFast.packedGroup 6 0x5fc55d8c151bf6082c63c8c6919121f1c09f8c39146e162432d8c21162632043b9953f0b22477c964803d024a279487f801109be50fc2b9842f1d425a8a6fdcb8118d204fc61c8a370bb635bc6c485971d9659c43b991f318f24becb328643184227240e18c811bf639ea85ccc8703062e0a44acd4b196251a45fd437382ea17dc1b9881b102a0e14a2285b7112a51544309221061a0adca288bbd10c20dbc14e945110be42fc719887d02d2176c40e88150b822014533819715362efc5dd94c72172532c5da920f12ea46f4415872b20c9532e6b9851329932edc6ba8bb8a98f2efc270850309fa2ed436b8bb6a4435114a2a88610b6e0dcc91094c6a8ab51142db837328aa4564a63cca12963060c5c65455912a20541c281750bee0dbc40d830d053a512615b90c2a4930d8492451598bde305c4c8915910d23bb2a23c6a919ed5116a2285b69653047c08a8b28a673002c99c5445a88a16c440a881b2592044444a81750bee0dcc9959555288e001c5de54478f020dbc0c192a5249e273c04e89632ae60aac5da9427177d511644a81750bee0dbc1b98805265655540038bbb177a047c6c8521d83062f0244ac3732b2917de1b985f728651b8e0c18ba08bef17dc3718cd303062eb2371c8950fa21b8c440881b149625f48989418912b1b8c0ba8895243a4fbe0be8baaa43b3354593878106ee176c2e088050b622eac2f5816327de3344291811f24f2254c4ae91a5122a22d44e7817f02ee20b4560809d09161a7490e8cc8a7df16c45d581631496220440d88150b224b240929619192e04fc0bf8ac121ee31241d693ef02f650f645d88ff2b5d4fbe2e080b501763b1466550f7910220742d883b927dd213e0bf8ac08dc705d444a86e3109e098c1bb85db100a1e049fb88290b22468487b53ef8e121a44a4052af87ea018462a80150e0e137a427c1830326213a371c89502ea060c371484f9036280c9138af48dc720145338ba88bef17dc5ba884f0bef0dcca1e85f7287a1b8ca1e818327de50f40be8b271b12165cafd91a10836312464b8331255d50f65d5817506ee05d49f785db100a064ca1e8a0315ea35bc6c48773285620a46ea8ba2a87b0dcc5d053ef86e64fbca19c5f717414fbe44a81750bb620141bb93ef19aa1e04ad98828a8332eaca09c17d164d4fbe9f793f78326060c57a53ef903620542d893ef13a643dc94283b71dda4e9c964826324f2508a9f7c3770bb62014414878104c543de4e7896304c61614ad4818317153e463c085cd0cb6483c87b8f9112ea0b5c9fb522792fa362249bc9c9126d394672885f2a3af489cad751a190360edc8eb513792fa4e1a4c8c7d1103620542f782b7264226448ac50c9866644da858c29d2191360643f87d11dbd272e32086748b3f0db41a3858b02760a743e383a11396167c91a49359102515a348d5ab27dd118e40d95631b123b2c348417582ea118c8d08373102a42c467d881b102a20142d8893510ba218443f8d511b02051c19493a7259234fc3db953f023e0d147bc49359036205440287ed056e360465a8cd714f2165cafd8934a16305d48d08373103620540c18bc3216221841db83b9056e2e7440a8bb1053a2dbca098c090b2e59aaa09c3352169187e85f9065048e094c30f53d5832e2aaa858d1a1102a060c5d883731786173c0ba84631036062c60493d5056e2e7414e8335216242d29f7c75727c3189431191dea16320545ce87c710360adc4408c052162418c396872f18994f5640a818b1812206c2d887dd028e1fb41948881274e30149648bf72793047c4e653c38d8a1d5a0bac175032605d440a938f82fa2ffa0bac815160e20540ba537583062c1a4c8c5c50b62163c76f88010c7e26429aec2db1f8d4d1e0c18bb088c721a4231885f07d1360666b8bff1aa232d41b58de488c70dcc40a8bc306e62054231440b8bf616f42d8948b23be004c082840b27891b5e6c0962d23ce02b436b5257801a01d28ecc58d15a1468640a8b87102a060c645437386e606640c08b809c730b147c14373a3b2495c8d08373102a0f1c40d88050b62176c0cc8181268e0d043c08e3913a6273c4ea928511ea258c48f92790fce0f742db8bf1259204440f982eca68f47649a1c18103322ff28ecc19903022eac8d08815078e0e142db8199142e4764910886110d245628ecc37310360adc5cb91d9053a218486152f98c1e073493352e1878e16da964c59115a1493e2ed8169249e4bea95fd1bb23bd4ab60c98b96986f006c00783f3026230da92dc199172d495e1c58815078e0e141e85249a37618c4ae0522d8076574a910c81b0b2e475e0a38eed274e056a8d0c8151e8d412e8058265210d3d1e0cc818117fd187e7a3861f2095456e4828916a2b316f42f781470b2e49dcb3895e9285a22b289dc33f24b544de14e90aaa26704cc9e150f38c2e432a33dc45b0cf5432e395867f09261aba85dc64b11df09c476448a7914e23ba853c64b04e20754391c0110e45149e294852727a902868d080a08d0b091c342505f8a5214ac15d45698ad2156c0af5021886a466a808c0332a81401607982389f7718843a78674809700b4293852b0112012a38ec5dd0961033e2fd85fd0e39005600a8019019d3e062be922c9eb704440cf486b8ae221ac26b4dbd8bda159426885c685c70ef4a8e83c085c3) (ReplayFast.packedGroup 6 0x509cab98b8e8543020c36c81750bee0dcc10488810106118c1b78815100a16f42f781ad03062dcca4c8b850676261c51c859121ee44bca608b58835b0dccacc8208835702b4258408384120dcc40d8083146e489c2d88373010628dc5c08209110205d42fb836f1036207440a8805191206ac1dc944b0e12502463494810ac21efc1d186910f6e510488383890d8a1d5c3328c79067637ac75789b88357020c1b98c891702082444081750bee170461c81ab022206b4092961918d205fc55d82a1287a497a150c0b501763b1464041ad970232242f585db0b82320caec852325ce5664634895302fe04fc3e384fb1c02257c55d925f083a12f409b8c8083570dcc2d88083191208240ba881b102a4b243db94412b3231a461c81572ae20cec0e1902281070dcc10485b10bee05d440d88150106044408f84632592566453a408384120dcc2fb81751036020c50b922711022ff40d59591172d06ae3c08a17102a2014951833517e246ac2c888f1120a48541d090f72bc5020e104837302ea17dc1b788150b822014041830d1bca0e8c0bf9215121622fc92f80b5035616442318d2b15ca3b1487b8d31017631820d5c5f702ea020c40d830d056e20141b78de506e608244408815035635bc76587ba83571edc53a878b1bf5020e1b98209110256441b9820908c622040ba85f706de20146598781010606b41508caf03560d1417642a18f020dbc0b485db0a4649e40bf895312ba469455f8e01116a273c0bb882d0d3a122c3af851b195106ae40a84631a5606aa0d6c36f02d2176c47888f711ea4a0c45989cf02ee20b404e817f0d3a2afca13875f0eae329c28a851b0dc232b49c88ca8835716442de85ef035243dc89781e0810716c42318cb30f02290c52288151a560dbc40d88050ca60d1442f88f9035606b40418caf0b224f843da89fc81071e041b781690bb6148c93c9411259a05fc4a9895d234a0a843e28e01116a273c0bb882d01061a0424588a893fb206c40a85bd0b6217bc2c892c927c243dc8f9841b285a054c8118a5d20f123e62d888151036118c42f8cb3068a23e4657859127c21ed47f1485f99660d140d48e5d2ba623e4a4d8cae8db738ec97d446390361704a188d89255e25f2104c5b106e605d42fb836f02d2176c40d8815100a082436d885f13fa21fc6b78d890b2e1dcc8d082b71d4221744848a4708c657ec1c59249187e106c936828f2c4657c41618fc09d43165c43f8a17172e57ecb358b6892130dbc0b4829d07460d6c48488f506620baa4fec1750bee0dcc10486db10be206c4fe91a1056e39eca5c8cb317fa05fc5728c31041619e468a83310cbe42ba73dc5db13f537ee1b78169297232cc5fe90c1074605fc1c4835b15ca082c4848d15234a5a3a4fec80513f929d669e943917e127f62c885790bb624c469e89fb8f022646ad9924c90bf201442f8895234215e42c889311a75217e53a887f0b2e4564afd8991196259ac62f46db84120dcc2fb817503061b6c50d885f180621fc2cb91592bf62644658966b16d5217e0c18805150216146588931234216445f946db82ea17dc1b982090306206c40a880514ce217c36d87dd076e051c8d083290b2a16449d387b717962fd433c8f908db7201453385b1056e27ec5408bf5259204440cb8aa9053a16441b781690bb61b6c5e8920f12e625d448288b1237a0d7c0bb947d1056081404e8b530ee61a74ab091de8db735cc1058bdf07121b6c35490bc93f70dbc2ed8b9b13de161492681971842274c54b8b9112f635cc433d20f171d217e0ba85f706e608240c185db100a21fc6b78d890b2e1dcc8d092fb1392274c482897b241e217c6c5921490bf2804a158b8e90bb04440ab8d372baa1dd67f282c51fa908260ba85f706e608243ba887f10ce21740c185b106de05a42ed881b102a2e0c4ff8b850b0a217c8d08b73293253144fd92c90222049409589fd0ee6477c1fc8c2116f610148bb8b79241e140c4ba897711624ad40cb817708822a5404e805f1c45308627e95fd1bcd27f64ff836f0bb63bc4927819716f2027454a806f1c4527ee5c285db16fe28e4b128ef1032e04445bc939d1529217e5c285db0b2a16445bc8a391841217643f885d10be0dbc0b485db102a20144fd814723420ca42ca8591053649b41ad8c47121625ec907818316f127eea6185db0b82060c5c18b850b0a27ec90785f316f2138427893a516f927ee5c28585170656b44bb48679702219c0bf8aba90cf0dcc3ba887f1912321c5c0885d10be08240ba85f71036205443383a318d2051c8d091b3065231ec33c859118f24e9c3db8c832882055c97d90a12282017c4e7872f240d219e1b9877510fe322442e820902ea17dc1b781690bb6219c634814723420ca42c8829b288249b2433cc150416321c6448c790cb619e419d90e48eeb08241f48372841305d42fb83731036205440285b1071621841db83b92172219c0cb8183152a2d646fd94990412082c5a14209970a16144fd89fd0bca0dbc0b485db22ee2de4589920f0a061dcc3be8775147225cc4ba89770b22477c9648905116246f495a83f902220d740bb8de708720204104854f084225826fdc9ff0bb635bcb38877316f230866ea92fa90cf05d42fb837310c20edc43483b92172206c15b88670b620dbc2ed88150b8220142de85ef1702)))) (q (q (ReplayFast.packedGroup 6 0x162c0be834728e22e5a205c7810816060c8ba86da88171e042318b2d1672196c36d419b9036158c47a88150b62066c8ec85b1102a206c04188f5081621a408b85f702ea20143db94db0f0211349388f79022a047c478444d8f02064c49888f0881715e456883239b7611642bd85811675066e03083330fba0dcc1dc881b24ce07348f981cb0ac6102c47a8869022e020c0ba88150b7a16c42f794db0f02066c29084ef0b3215e4191419b80c20ccc3ee83730772206c93381cd23e6158c20588f510d2045c04185c10b7a16c42f7819b0a3e12cc317840f0c661134459419b902a206c0ba85f706e6020c08b8333077221a447a87dd0816499c0cd8ec100f20f84320882c89df21a40ba808311ea205440d85f706e6045c19983b90fba102c2b1806124ce07348f994db0f020dbc2ed85ef013a14842cc92fb249e274c08a897b1172341c2f943238cf201845688a3b0f6e4e5c0a483230c6a28fc01b81b71c2a13ba2ccc5c10b7a16c447c84ab2756166431988b394760c8c53945218a42147c05688b291732cbc45c8b388ac7020c99c813310364e9c20587dd00c223d4434837306660ee408b81750bee17042d89267065207342b189ab23e600bc01a803d27c251d4259851f033520b611c83888337536c07f8345033519465fd817d1671190613780fa88171f74030837306660ee440d881d08164be22a2d48b0265102e1998545102a206c47a948f0fba0dcc1dc80830bde190409992a90815190634e85b10c81151634e80610666206c2d893a70a8a4774320d1b711ea21a404181750bee0dbc2ed880529b61e0441689d3250a24222a2c33322ba042c006881b274e205447a948f0d3a1f740308117010605d42fb836f0bb6207440285bd0b6217bc41589d3250a2424a4691b70a8a157c30786410ca1242647a8869022e020c2fb817529b61e0493c88f108c705f423148f98b8216c4a8148f58666361c1b948f18bb62cd44c88b368b3f206c40e91dd29010cce2cf833310d2020c0ba880514ce1b5e0c1819315fd167e0418333026621a41b985f702ea167c36b817d16662c7c08f878b100a242236bc17d076e205458b8b33074e047c82e87b710fe3e222cfc083160221a419981750bee0dbc5f888050233160408c433381060ccc2cf8b010b3e0ccc434811701060dcc0ba85f70bb616c436b88f1167227ec59d46d78b3e0ccc434808306e605d42fb836f02d2176c58f829d074651a459d8d810ee649b22cfc33310d2020c1b981750bee0dbc0b485db0b3e22a46c0877303062bcc577829d074249b22cfc33310d2045c041837302ea17dc1b785db103a20542e085b111e2060c5818b050b0a4a940cb8c2113a62a0c57d897b241e17cc57c84e10dad0cce0c9808306e616c4199859f11e330dc9eb459f82ea17dc434817d022e118a199c8690bee05d4402833302fa2e5c5b4859f17f90cce434837302ea17dc6c08773066605f45cb4333822a0dbc14e833305d623d44e792fa91670e241f0444d889a1662332c66516011fb640d87dd24ce1fb432581d50026052cb3e47eb87422da20cdc19b151e1f1632e87810db5181e17093a70591118e0c98bfd07cb39ec5fd42098cba1b6a09dc19302fa2fea08bc3730276045c516413b822e08241b980830bee05d440d813b115205f445492ad11520adc1b790c8827722041b783e502fa2dcc5c2833d21c1045e10483731102020c2fb8175102a16c41c4811708c6181c43488a902fa4ab408a836f02d2207440a8805053a064c09d833317fa1e043e382eb246a23cc1c583a11376578c3f587090ca61f12454c8a916022c145408af29153536c0c19469163d21a604182a087cb0f9457846078036003c1f9860688c7045c40d80830b6230dc2c79136822f0dcc40a83891036082415b8881010605d42fb836f0bb617044028133022e50c495782a1115222cc57f8af315de118c08f829d074248547b6890510d224da459c11514fa4ab2454c17d2862118c45483a3162122a640d82b7110220543fd87bb0d8a18c43ab886911522c7408f8f631f0a07cc7ac48a9853a3f1c83381f32189118e40d897c87230cc414e87b48543118c1504117902a1edc1c8846316e62dfc5788b85067a1dfc08b8f788723206c15b88150f6e0e440be88a928d22c7408f962491532c8459b829d023e1e2c7b743918f6e0e444548b0515fe4a8c57948a9822a3dbc7bc834728d9217e004935a8db305f4332c18302fe2a2a30fc78b1e61118e0be83e583062c6a150caf103262e02104d59906e506b60c78aa4810706b42fb8169100a05d41b782a106e6082404186d9053a206c15b818308c62a041f28b6d07420d6c48289c90bb61994440881d102a16c442f88690eae187c34e8389105a1b14365822f0ee629fc53985910256477c20b819713022aa242fc5f702ea0a841b9820901061b6440d82b70306118c54083e516da220485847c5a78652021f2c1750bb617dc1b783730412020c15081830db22a042318665143a220440e881507721c2449a94810d8a0f92332ca1d053a22040b4881b103a205440285b10cca2f442c183310f6a2db41dc8709281252042b0869117ea0e4408f94428f6b0e840e192328db3060c40d8815100a16c4500922706de05a42ed8b9b0f024a940cb89ef13a6273c54b92c91166258c0888177013a) (q (ReplayFast.packedGroup 6 0x27848de897b105653ec34e8d65179533062cb8cc122b120b6516882d071148669d3832a845b165cb43822ca40f0f14b235155901e060c5fa8bf326764d3c370915517c93d4644295f89a93203c4058d489d332fe49aa8bf29b470a6caf947ad8bc20dfc3698e988c27184c3d6881519723d447ce8da2905b146c3658e73015a20b43af919b2a0247667f3823892fb146c3658e73015a0dec11d897d1fcd471e44583e8a36f2224afc51b5931646ae0418a84a3433af40f0515d81761ef28acc3b70b2e21fc9ee88f48d872f2c27891fd17c91ade35b86c2a28307547648009026a057289bce732376389226fc4df00c1441e5bf8585091132163e385cf190a3bc487bd0f7179543f632f92ba895b082c739919b1c490ebe2c287cd14220ebc375942f09c2140c2788bcb17ca1654256866b295143de5a690e7832e2a8c871c51900de5592868c18317f143260c18bf6a183060c5f950b98de64cf235fc6bf042a08ea68fc0a525352f6668f8bd89fbb06dc5584783875605ac40787829a3f060c68f4fd58f02501a3c1c36d0f0526de03789b69f5350744f04f7186f6333a412c8070f9a04fc1d891c113b627748de88ff104a20ac9df946e9be302ec98f4c7387565afa08ec11d08da37c2636cc7318d938b60f08a5b00624b6a63bc0372ba531ce1ba836718e531b6636836f18ed22e677982a68dbb03f401680fa859f3dd47ec82cf21591b1e3e38c4c863f060c5c241b7a4720c7c4438fdd24321b1c4438fdd06fe48640db46c787d20e2c85b806900c6054c0aa95d10d8e1b74af88e2d21723a84b4481d68dbb0fa436390b703de076c0f98e5b204a43e47509689159d1b1e85b8fe51f8207f40f18fff1ad63ea235ac8b9216a3f5416e90d0863f0dfc4439219063e1b1c35a86dd295a430218fc31f110e3dc43ab8fdd06fe48640db83e92cc6078218fcf711fba0dfc4439219036e0fa47d981e1063e1dd27b8cfdd06fe221c90c92011ee2051c8e7924707d2055c7048d6b06563ecc173862327d53dc6443921906fe3dc2862c5ff2cad43061738fb29ee3480475e4e399ee20b0471c4f71a1860b5c7b848b991723f9416890fca17f37e4ab880f4a0b341641298f3a9da716bc2d9809a9d7b3af47698acf217241ec0ed9024a1730774b554ebd9fca3f040fd81e31d7a2b3c7d450b79da63f947e081fb1d793b4e85b8edd03de3b4a85bc1f52799239645588e4a1630fd41fb84d700c142be9968b9717560e94600507986d6307282ec6f701e93e062e88f80a0a31d6c31f875e9093177c40b87991091200e385806110053cae795907d16d20ea460050238bce546a803c7a327fd3f9e07c8a250eb53f8e12590069fbb24447e3c8871ab93efe292963885671f64159801c9f7b2fc40be8b3285670acc3b84fb3982a060c5a14f978306537a7c8c51509b13e2e59f8f8982fa30027c2c51d25113df66b5832a9ef7165cb438ef32596570a7bcc29b2c1935a60aa95d11ad13dbe009800902693db62cb9205028e473c55c960c9ec705f459f4c9f823e175464f92789eb3479c57c4f418a063132798c19315e93cae83e8baa9e2b00d401b8a729def39ec13c41b7836e4b1cac64ec596fe060c6414c4f989e2e22760cb7b030631fa757c3a507622dd269bc5df037e46c49fa47759a6e1dd47ae4ea7a9f2171a750c64d285a078273dc00b296d370e1638dc29bf7417c6fd42e79f2e0b9c16e82df1eb90b9e7bd82e71fc9184631386109cbb39749ae8f6c9cbb0b0c1628f589c771db46ffc5972409087e15b82b50c12005c10f4dfb94c2171a6f7c3a5261937ae2fd93369b77084c11c4d878c4e19ca1f3c87f07ce23d261ec6451d9230f26c0c3b71ded32b60ad81431bfd324e9b2843e987b051c97b916f0cf130de2de95a0966f04b40ab4b3587524c32590c3612baa1fea58ec5e11e812c4601d93a70bfe06f257fd0d31fce2bfc16e82db220e2ae47be4affa1a63f9c16190b68fdb1fb497f4adf82d249b2437c7d110dd23d63e888f510dd2b462ee858f23bd2a3e795816f1f1529f653e81f503f63ef253ed07303e23f7253ac6152369299e8cb8a4586de580a521c335258528fe3b9838b15c127f62c889fc87c70dec1f149fd860e0c241bd8ade93df17749d649b78b2a4bba38ec6cb1ce602b428d8e250476466c04c871c92fb22043ad875f0e024ea242dc4d709b21b8405a8def10b51db615b88990eda570a49bc4fd25a520264049389105524d693e873892134dfc75348f994760caa478d0e320de414487390e51e2a090c399884691730b0c163900288cb4cac2db85710ac2119206fc0df187a22e41d083ad174122e66498b8c916722cc45c906905863efa45cc2dd058e3eca459d0791f6a0b4483148a98bbe534a434c5930fa221f4974482d90fa471a3d8c33f0c830a2c1ee46358ace1a4c8fb45f78b2e4a9a0c4c18903263e62119c5fb046516660c18bb48ac7344c1fd8d3a8a43066468244ef8f261dc222cc5e10961102e2c7857686671774975419b8b2611820bac64b069e075402d8c6e822f1ec48f4408382ea17dc08b886911ea118c0ba85f70106045c199886903361164277871911ea0dbc93888b9136e102a277c36f032616140cb818315062c0c9b98c2115f5116647a808329b5066e47a8869010617dc0ba819b115211360c994db0bb6) (ReplayFast.packedGroup 6 0x130c668818b11ba2a8a687c1831a81237646e8a6c998f070c81e48dd947e1b5c1f38bd911ba21fc6638bf117ee2fd41b785851841331e66381831a7e31746888caf1a7a0dbc40586a9144627244e88c2d09f624144d4820b24be0d744a28d0d04be487a663c3b71dda0a6c0c18d3f18ba0dbc40583a72762379a46ed59107ce2f6446e818317ee2e545b3836f10160e846f38b4d139224146c692151d89237669f8d11195e0dbc4058de7185a2724482921511b9062e0c58e4d154743446a0418b8316130e55181971ef9062e36f86d707ce130c0d380cb147e2f6466885d906de062c53641a780de069a0c5c80b198e0ee438c8287031608146f389c913a624144bd835d06be0a6c7768d111842386c2c28d0e9a232fc41d18cae998f35046888b339baa379a4a2c4fd09f23432261c4c31a5a060c5f244c389861b7e8648d3e898728fc5ec84c300de334459985d906de29b423686a91bce35d44e489d30a9e4a0c4a291e0898728fc28f8cd117b22ccc2ec836f14da11b43548de71aea27242a78e611d124a0c36f8cc709853346a118cd0966713942738d3a94db430469d4a6b93b6277c4b0894d29751a2e3e894fd0d1528fe0b18169175126363e6969e8e7b020c9474267849e099c39e46d78dae3ef24bec36f18411b361be85e10f4629c436695e6884732bc2cb8cd114da57ec4c68c5d0846320a46ecd8d19050f9e1f38485075e334212ac06f04a912b628780fa87cf28fc1f38485075e34ec6a088dd12fa2fc41f588891a7a1f0c4438d3f280e54fc0bf8aa3095a30b24bec485075e28fc6a083e71a7625f444388891a7a2fc4534c7c31a7e501c534953e92fb12141d78a3f1a8223741f38d3b12fa34f41168caf120e29aa4bec485075e2fc424283af147e35043e18c2d06fe0dec69f953f280d237646e8485075e2ccc1f38d3b28ba146c61686cb015a39cc4be823a91bb12141d78b33147e35041f38d3b11ba221c4448d3f1a7a4cfc535cc8314d30dec61648dd890a0ebc71c8485075e0f9c69d88dd185928fe1f38485075e34ec4408c2d11ba29a2211c76d2cd50f9e2118485075e05a47288a6b195e30b41bf837b1a7e320c2ed89071a823db469e83e7147e35ba7b6ccaf190634fca348bf094d7394424283af0846051c616837b14d61f548e792f72c0e0424544d60d06560f7c6b5927694d712141d78423185a0dfc69f85db06f6320c69e953f1321108e2118485075e30b24d7c3b52c191eb61d283ab1729108e24283af1ca23db421189af0f5a34fc1b78d3d195e1c9c19d865d21b219e41058a699efa2a8a4d7ccaf1a7a35048cb89dd12c63df4551820b2716343231ec88b07d5108e24283af1eda32bc2118d4108eb21fc1f544238fc205a45358a69090a17a440791970f9a241c1d289db13be320c458922f237a2a2469f836f0bb657cc97d882b06ba0a6c15287730d4a1a7c183878f022226bc0bb896b01021b940e286570c7a153c211847512c13db624283af1ca21c9c7b683c918ba3df455191b31a1a0f841f5838b076e222c6a08bf12516203c69684ed1be3107c6f84f7d82fe2fc27b6c7271982350497b8dad1a7e0dbc5f8817f154646cc68683e1076a197c62e86eb051e421c84180cf0c7e47ea76ad1bd06ba20ac75cc2052121141e28393049d330d2cada4e51890a0ebc7de4e399546063c59942dfa1c23e0c71c82df231244aa1b6c5cd10160db47284e8f96fe1f0c2c285f312ee258c32e90969b5b051c2cb92f70faa473c44291310ffa2ae47be8f6c97e73a645b34365871a0d9414e8bf307b935961db83e68c2721e446e8612990b22241164bf3a2b60d6a558c5970ffe0574ab5832c875f0ebc41646139d7221e43098e8e91f34c8447c4a11801608824bec0ff01f654045128758905b06640c18bba875f2f64a1186d7075e20b44be83b71dda486c66081690b9e065c0c18aa317e62fd45fb91b310160dbc5e5920f12e625d448291bd249a20ac7628b4d0d3a02b46d6497d942220b40b485cf032e060c5518bf317ea2e544be8bf710160dbc6428b4d21ce02b41bd8bcb07c2483c1c5897312ea25dc48291bd12c60d7441592211ac928466b78d890c461dcc43f81690b9e060c5088b9527b60e2c5588bf715c2356e7628d8d16992ac60c1897d8f5a2d32416d5991059237605691592b0920b64168881032e060c5518bf5172a06dc5fb8a811d8a25f45a6482d9daa165c440819703062a8c508898d10590ebe5ec94230dae237455883ae8d870dfc8e343af97b20ebc2e7819703062a8c5f98bf517f246cc3e18bcb241e140c4b98d5b239245545b343af8b9e065c0c190f715462fcc5fa8bf9172a17842c287c3075e203c1d294eb16ce1b0c4eb4ab195622f64a1186d711ba060c5fc8fdd036e2fdc8838bf49fbb2d34256c37b095935965ca939d27162f2a46ec8dd15613526aea823c91bb3f746a48d650b2e060c91387d523664bdc8e7845f00be04440b485cf17ee2fcc5e5836f0b06483c32f850312ea25dc45891bd256a05dc41588dd013a1a745f2850f0969489e7ee8d6521ed488634e82052bd943de0c18d490b9e2fcc5fc8b95074a1f34a7590f69fbb22146ae965c9acb2ac40c18a2d06c6591c444822d1fba35242e78d64a2b3146c3658e732a021d7a6b2c38b0a360f145fc8bf7172a567c9bd8be513b6))) (q (ReplayFast.packedGroup 6 0x2fde0a391cf247e04442ea83c7111e2ffc6008bcd1bfe0dd42be877317952fce1ba85d50f16468c9f84be58cea07825b3c375172e2fec6da839916ce278a5e5d41b0a6900ae0159342972b10a464e4b4da47603d21cdc79b102a051c3ee83bb2a4a1c64776832d1a72114c0e5839a94d31c1c93048f9838644bc80646d18da254da46ec3fb17a121ce276915c8e4718fca4981b48a4f21cc46e8874894f3cf48f690408373412c79e402b805606e4970449f893e129c2e34373846e31dc11d41b9878e27541b98a850df61c1c43e87d10bde14b40dc91cd2262570c0308597028e3dec29388f8837321f43e883c706e62a1438086fb0e121c1c47a85ef2c4e44c43a18669239a570c03085971ef6149c0dc83850aee28ac391843294bf004c0a193c4945708dca2d823a837306e475e49d59316315452f495b87ee4aba494c44914751e16302895a8dcf1c6403091dc8d4b47cc9c0461dac0e04248e7402b805614de1e3932a85d70d9c1ba8cd680570664015829f83022fea015c1990055081e1e3837118d905d62788b928057081c97085970fa217bc1e3852d00560a7c1b988f52702589c17583bd24ee37fc8c5879f23f6057455c832b02ea14ac8a042eb840e00ac14f83c7070a1874373908a853f00ac97087d1057e2754970802b0fa217dc7a392e1040e00ac2cb87d10ffa1e9c3b98801078e17540c08b69142e2eac9ed8169071e49b4b1383bd0536071e61e832a8057081c970887714d22d3430e81810056051c8e7923f17022eac5ff8111179a202c515402b830221dc7a38877038e18742ea8b8114262e5c08f802a838f18742ea8c63187e31243c28c39053a05a46a2402b8f160e5419783dd1c56245c48c86a90d4a1a7c47d88f322d60bac17685352d1e14dc14f802b24f6071c4944b4d90ee2d34970820710ee165c3e885ef0baa06047a38ef916d2285c5d5838f169e29b40a392f7239e48fc0318bcd1c2a197c5ca832b1d9230f432687ff05fe39925cac80b05360bc417a95f3120a2724415869d047929b65b48bab071e0f1c1de8b97066e070c724912f203929a610386e7852206045b44207a5c20a5437381990302081c5348bab172e2e04197829d14d92dfe7b3807b20d529b63b69062840f29a42cb87d1057e17dc3fe87730f4e1e5c10389d586ce0dd453642078baa06045ff8bab172e081c1c689d516cf247cb6146e790ee1b9c5a6c3751e8d1b9e0cc829525c214b437383bb1dda473c084960707a30bc41e846e790ee3d1c0c08bab172e0e344058169142a284c11f85d50a460cdcb618e1320de245c48c8865120a24548de90772be60d74043868728fa288c152820f0f12234c46b89830dce24aa551d373147529b663885f719ad29ae38c80610b2e1f449b687fc840f559c4148a4b100a081a534c5ef24ee305c1dd967b1bfd28fe6618cd31986331466184ed1995256e304871e913b1b4c93748138cbe1cfa408c6ed1b391e1661c878b18c518761b883751915081e8ee9380827b1214685411b88da139c2ec86eb0bd205a49aa880f14d5008e011831706ae2044409813d02824d4408d81c7040e1e122cec1c324f6569a011c36702d20e5414e914f242a0ba44ad831706ae04f40a0859d1022204c30e81c7040e05dc011889c905b28fc4164945905a251451fc19917e125160c0882c91bb2054449482d831620b467a411d901e17a408e47ad88fa1a6a36fc59500de550a36bc65d1f2508ce2cb888514e2544c6c691e30466572430cd1fb26ed130ea4e82368847557407e422dad52276a0c5c18b045a06dc261422d845a33421f3c5151d2908b626184230dbe28fc0c586d707ce2224116861903062e544838d5a8c332fc465787830c310f9e36b880f07ce2f642ec87ad030626049998bcb231a1f0c27b94f7169a275c4ba838b237a57fc9528b7e8f5b0dbc40785d917e234f41d587c31d0e501c4ed87732a7e22c491791bd2be60d74415829b040a30b434e837b2be9108e2618aa30dae062c1f38bd92b32220462a96450f5a165c21187d11b1259949f28183172a2f2c5b3961509ee40ea3d6c6d711020f9c5ec87ad130223749998585294a25d48de90c9254a59746c68ec491bb13dc0c18bca8f5b2204acc8bf11a7e32bc69e836f1016379430ccc831b1a30b22a4c0690c31062e2618a6d19a21b5c534818b10a20f9c5ec85d9101e15245f884fd0f5a2d9c5f983a92bde27845f2897b2946386c2c28bcb266646cc2898885078a44b23d6cbf10f5a4ccc7a88e9f172a241c5bf47ad97e2203c2c287c313ae1eb41e4837d1d1d152636b8a6903160f9c5ec81830a92251444288dc928b060c62e83ab1a7a30b41058d0d128a196c7c94b33824638522a4c1830dae0f9c5ec85491a7a3d4474f8caf120e320a2a4c18307561f0c74389dd12c62ccc65795a70a92463466d81a71a592cce1e4837f185929a65368cd103160f9c5ec85d9101e29a45998bf716ce0dbc354882b17f346649aa4b3387ce2f640c1880f0bb2317469f914b06de1aa46c94a698dae062c1f38bd90bb229a45fb836f14ce2e548d98bcb16662fc2534c18b0dae0f9c5ec81830756203c2ec8d3f06de1aa44158a67139232bc1e48905028e0ed453495f31ef234f20c5c18b1a1e2fe443d8d5d1699344632e86c69a1f343c0c5818310f623766ae8c2c8317) (q (ReplayFast.packedGroup 6 0x4852804c0ad2b09401e2ea85d917b13f7633c90829e7b13b432d8f3c9f7b55fc07e4641869219027c9d5a722fa5b0a7c8c6cb22b202b48ec439f88d60e7a7bfc5d5023e58a279ec6e90e7e268c94191c92921080e95c82028973139425c43698ba60da253fc87d1e7928e651c8a7e9b5342c46d44e65814a39927bec1b725412c4617a8b1089df1f3c2774f7985ee470a765c87f1d9510462c88410894b00e4252402b8fc200aa7b6d3830df61c04ae380611de53d66271916488430fc4210444b8b2a112a7a8c6052c093a067418e80917b203c45e4f4787e652a279ed0b12c55252e2b7894a9d2f160c74b4f2191024f3a51cc7e114712e661c68b989d9f3dfc0b78f209d8b1dcc3c090b315293a5646284669d1f196c2c4843c8faf1f5cace46b9847a08d435c822084d302d413440f99a3e03e2744c09d0d3a143208bc1170c1d399628d91929c4721e47114e6180564d0a723c51b1ae639cc36590510ebe103c33b4a4f8bda1f7c527451788f6193c2028517024a459a708c46d1c21388e3ee92c10e021bec40a86c129064b7c8ea9251269249526a2cbeb083e2f42575c87929052b0e3628d4489bf0fd41fb84de957b20542ef88a91b4247a22cfc59f2451080e1c091510c5100ae1018181033200ac1e392e117e234fc55e8aeb07822b0c5cb87d5028e473c97b832d024a59fc7644ac38332060469f8b81157a30045618baa95d706040cc8bab1a7e2e041b88abd1802149450b83c72656165c5618b970faa051c97b8e1329da480c91f895700c606f41c2833f1c8e15dc750843308fe0f9a561c393101e05a4b504abd942e0f1c43e8e53119623d46ff83bc919721f43e88e230f521e548ea91aa840700ac101432f99622af4575890715850a7e9d795f2840706040cc83c725c22fc469f829f2656285c5c08371065e1f540a392f7247e017c5e68295067e197c5d58169040630047678bff070a44ea101c295101e0e4c1ee891712362414465835b2b1e080a197c199030234fc5c08b97065e30041b2c90717550cbe0cc81811a7e2e045cb832f053e2fcc5ff8295175605a440583649ca7020ca014adf8bb62b7a728d0e91fb20b448564e39a1fe457a69dcb391a76353a715c7731eb121a63e8887d235621a471196549a7f165c3d4812d2d325ae40ab8e091a7d0d36270834c9c47163c3d286690ff1387e34d95070b5e47d48f44e1b80c217b470f4e138b1e1e94a104e1189c64ca24e3c525137e271a609c7a918250bae33782ea9bab48ec7114411825610426c9c9750d3a549a6adc6e72a49304e93a8c129a8b06cc11c472584e21c926a0c90716352fde5fb8cd698271ea409696b92d32304ca7287fa950b1c1c5424d3d8b1e1ea40968d3d2d7134fea7287fe9a7b5a64a73440d881a150a0e7c1cf277134ee6588c872462334a69cc6f32d365442696cc1712ad32e6092810e985b13640304bf38b1e1e84948442b8a3210aa536d1c9262d2626030947e8a6748ec70a947f2ab510962f39398805700ac9a1437582c605a45d741c58cbe428a015c1c5185a4b84299802b030206642128989110637fc3c9877324ee19a42cb96870faa38a41e381470bd217542918b811756285c5e68375023e05a44078f7b25624ae42be829b0a6a0ca41958953078209ec136891508d61a6a212c19917022eac2128bfe93130664300cb8107a32eac4838b9686eb17545c08bcd023e0dc419f857d28850bae037851d2c6507169708533038a1f541ba818105d50dd644185f685d70f1c015853325c207142ae8c17028e1f5461685970baa06647a3932b1df24e8c8e7923f05d648ec0888bcd0afa2f2c3b98dff0ffe1d4c1ba83c1018603ec051926a86eb0f4419441c5830200ac0c683c7077e4b8461685330baa07147a388830f4617dc8f190070f7e1f3c337866913120dd444191e30bee06647049377142e499417d8acf066e58c21bacb8b172e2e3c5c8880f0af6394a0e2c3c7265630b44038375005606341e383bf25c215742f485970a661c9c2ea852303322eac50a8a13172e29b40b486011b6a0cdc11f87790f12276c91791bd12c20d749de846b010e1a1c31c88d311b2260c4cb8637038a1abc80e9023114256c47c88be69313178465c93a0912f31dc196439f816a136a1cec39d073e2da21ccc399073e2e5a212c39317e5050644b89830282109449d46ef8dde1bc44c44d0f8386384489790089a1b2aec55f8907158132763ea960a98bb04448e94b6798ee0caa48ec0ad26bd14ce299829e919b241c658429f83320a7a299d2e1005614cc0cc83c703024cac5b3852d17022eac600890707262e5c3ea81472c0e473c97b923f0212017c5e6832b052a0cfc32f81c107ba080c466891c96cf0d9c1b88c708a6714cc1b3819903022eaa299d2e116ce00ac1e38199030230049958ef90f4615742cb852d18ba1f540a38c1722f24e8c3ff923f022204a402f923b0ca6552c5e682950afa378c5ed85e1014a11ec2598c9d0d3a14cc5f34c5d9756063462e8b96995f04a46574d0bac020d72668c14500c6057a661cba307f62e92657c38103620c2a64ec5e123c9320e0c18a8294eb1f2c53a44078da212d42588407269531de2bb864d2bd52d9e5b3853698bb5784b614b6796ce3d1a5fbc90719152d9e616802b25c206640c08bf716cd30b601581990b71) (ReplayFast.packedGroup 6 0x22141bf828b284a0c72300c09f16020da45a78b8118022ff41bf86010c262fc493c8953239218741e48b688c3b1f0c9f68baa8c273004300837f0792177c6008bfd0f860dfc5c08b6917563cac40793ed13b62774917896302c20a6c7e38bfb06aa2f3429e8041055516e61a290d88b3b30d460e816920d515766a98cd51912241c659455386761672155c1bd2c3a0aaa2a5c849289114de08f87870cb632421eec7c327da255493c43558b12484432d82c70fc9027e5a7835506d2027c5808b8118022eac4838b97078f051c1da87d52c1a0cb40e6861d20be1f540a38597078e16ac2bb92f7239e321455c93a70ffe17fcb1743c78faa165c97b91cf190a2ae49d391df0ffe17fc22b8674813f0da45808b8117fe30045d58bfd120e3e645cb89d3250a49e40c5924717fa2e045d58bff1f32274c94292790316164460089c923924cf43708907172e051c148838b0f02285c08881250256493ca148765039651fc1f493a3003a2a94445958b012a027c6b08bda873b0d147bf439b99b232341ccc80b12610e5666c8c8d196e4a8c6a9438f868a4d9a1c6c5db1dd50dc65c6890717890d561aa8b01028e0da45c08bff18022da45d58f2b0bb6201c1488bfd0b2e1f5497b8c8517f64d544ed922f237a0584775829b0ee60cac3ff8d6b2c190da60118bbc86cf4fc46d3854b14da27221b2d013230a3d121aacb9718020d945c043418fc20ce6105938b18f10c7659f8b1f1a822c9a148c78103310a2e899818a8333176c91b4191866a3dfa011c191004506564d58e9283031eac6d040238332008a01ac6e7050d008e0c08022805709e42e340239cc2008c77a83490056051c01a8bf10afe14dc5d5880f07260ce49554035806a00ac95e8ef4806b00ac73083490522008c3e18ef517020dc47bf8bf10a6e2eac6d7839313ba278c4b1891f1cf20f745e6829500de36545fd8b4f1c1e1474755402b80460e645cb831d051639841a48291142e008c77a802b24262fc42bf81951f262a945fd8bab101e4aac3298661179a1654037928d284e2614ad1803528fd00ae7308a1700463bd401583c717fe176c8df8db526561dcc50789dd13c642cc0968963123e17749c596c3179a2feca13806f1f0a37dc7078e1485232da4011839d0522398219cc661247e2f3218ec60100450a465d583671b5e3bbc32040238302008c145c367175509a661c80bb1901008e0c08022822f4a2c69a40239dea008c08b81951cc200ac50b8c01154a2054134955917f619741a4828b17e2303c5c0839b169d0a2e1a488152ab22fec32e82952a4a1c54148426996d23bd40a38e6100560d241458269063a2fec32e9073247e19e218ec815142e21e4a8e87010df654f46288b4e84d32da473083491dea051c5c0826917f619746078bf10a4a1644537841d17560e3c4a387b10ee6246c9fa92b507f248fc0af8bcd00be3a3a134c28b1cc20d2440a8a171dea0f1c43c8e231efa2eac309951d17e22f9c0b4838f2d2a2f6c80386e10a46047c93c85e708da58f44a98915179a236c1aa82692519008e0c08ef5022e0c749098bf10baa39842bf8c01032a2a940118b97142e2eac1c68f9317f61c2456e887924863df496e8bdb17ce1d6c28e903d17990c765c08117180206545528023102a2e5c50b8e6100562eac9518bf1063a2fec3848add10f21b043ed92dd28ae1f043ad431d871a1f1cb618f93122e1534b4042918b22177c40e9072804739845cb8339078e2da41ca8023077a434c1c08b4e80472da47308b9706721f1c1e38b8100460a445fd831d1efe2fc218eca17077a55da011cb81172e2da41ca8e610672285450980231755045e1a0855d063a060477a8147032a398401583c718022a945ff83bb0fba30ec5d5832d10360d240e6811717e2283cb1286db022219842a9431d830215741a0819518022a945ff8b97063a2eac73083390f8e0da45f88a171dea0a545a78bfb0e1216e431d8143028a424470a8bdb0e96509c07a8be7179a02d49c5868f1c2118ee77a8e6106721f1c1b4892117e116e677a8e6106721f1c1b48bf1025a16441c6880b02d2176c0378bcd271619844dc89bb0db624148de877306ba20ac8f58c33040a1a748cf94e5200a1d622a9c5a517990c767308b9706721f1c5ff85db032a2a946008a151426157411f83411dea2eac0b4880b071a0da41ee8bf1122e24642c8812d11f624148de95f306ba4bec41582a50d061dcc3be91eb21662f6c2d78a2317f61c241f38be7084a154c713831d0c7626722aec3410aba06047308bff16d22eac1c786411016398477a8147123245ac8de9217248a2fc22aec55d03020a2c5b4455d83020d045ff8ef51cc22e5c3e3833916d20e541ee891b12c64fec5f885910a4a15741e383bd11f10d062dc81811cc200ac04183c7068230ec5cc8b96868306045b4828b16d22ffc5c08bab1cc20d047cc838f24b94246056851b08224c425cccbff17562e645c050778cc233125fbcbf7196941ae60c8c152bee3072825cd1f01fd40f62bf866107f6138ca3c503ba78e08f20e9c1d32025008e1ee89171232246c47d8905116223cc4b18022a03b1774859481da7c219ca08bc81d0b62365c2c8812d022d0c5e0e183169f33176c9264ef5833239847cc8ef516013e661e38f98804739841a0838f06ce1f1c14e914d0046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc1e48d151a9631842be91d113b622c48b58177253214d40cf809d07f21dcc9af8d22822f045c58d8c8d18e20eac9868e871916276c4ee89df06fe45ac95a894d02fe2aec10581b7079231e46438c39063721cc640928b18fe0aae484819e822f15fc2ea811f24f21e1c0bf895323920aac08b87c327e23a1c6488b2719ae082c0db8cc50cb6334a08bd27912a64a0c2bf8b3f0736082c6aa8d1906fe06dc1e48d4f18ca0c6c43981171a4d0aae5608e8715d106461a181190316027c18e932d072a15743e1819118d231c48cb89dd02fe258c19c814e83230aac10594150baa047c0c88787192232dc65381990cb632d40db8cb0868305fc57242ab83220a460bf8abe82330d0c08c809e829f3434574411987a2058c1a081470232323451b8c8918e2203c1d58e8713b648bc1ae8205029e0dfc0bf8abb29da255c05193e6829f323440781630756322474389db245e0d7410291bd11621f0c51b81470b22322c2ed940710561dcc0bf869d2746491c55d806302220494095820b12ae38540bb8c7904720a4433091bb2ba606f48ef89ef0bf63b4c63f8ec901e212446bf4119868204641bf814f02fe2b9410581b70792345433c8d4b038b18ec630414f8232177c1bf84250682051c2c8816306b24e8c92383c91c7a0494795814f041606dc0318679038a203c74389db245e0d741028e1527cd071666286610b71053e2ef81471c7a05fc3e1837f02c62b044078e8713b62774917896306b60a6c7e38ae306aa2b4c29e82aa823310941a081470b22046453b8d5119aa201c1d5817f2746491c5728111024a04ac105806312ae38541488c61038a053c1068cdf1116276c7de92d10a2a34c2148c3b528fe084c1f4848d111507162c893a300c629dc92381251c2a082c095814718c2053c1ef94292cfe07520a7cd15029e19e46a5828f0389053e53b8e471a4634e4698851521fe03ea08cc4250f8605fc320820b02320eac743829113ba053c68b46418f862b9c7ea8ac08233335c08c8cc4884b0d042c88cd9084a0dfc0bf93a307922ba40378c65036e346433c8d4f0c77197c1479082884b354c2c88d550f023e644e7896302fe4e8c574806f2ae634621a0c55d084a32346348c71232e27740bf896306823432212c42506fe157431d817f1a1a082c0db86790c82325c6538cb10b121974a9a4641920e0cd4b248cd28c77177c1bf859119b232dc14e817f066a37948558ae9100a243444c807b04162c744e244258aba4cb40bf8425191632346348abb2632082c4ee8c790b6b258c9c54425a65a109466c8cb728d23552212c29117ed0f4659f8b3b164e0c7458d83ab05222cf436c81b716720dfc1e48b1724e20a3c836435f82fe2ba21a1c09f00462d245958c7519fa0d0c1af859707a233d408f8cbb120e32843ea81472656581c8e792f7247e14ac084805f08be339c1958329078209b40e6827b084a33dc32f8de319da1b4c2f0928b015a297c2da84b2884b1b244419269164240121e8c5970686008c67e8a5118ea1494a8487a1265632ec4838ca10faa051c90187ff247e46ec3128675285a191462243658f9a36fc481926286bf008c04f83478ab233e21a1c02319fa31d467d83431942051c1a38cf527e24cac2be95b6868f008c63a8cfb0ab233e467e83431942051c3ea8597100e176c0b18525068e33b41af92771bfe188c3b9838d139232ec1c294871cde39c4884932b1c02109494983c125ee11ac67883e723f50d7e0118c7519f6156467c8cfd068632840a387d514a2223c70983852656255ca7680a3037a08f466f908c868f14940118c7519f6156467c8cfd068632840a387d50b2e29444da83471bfe1e541c294871ce244249959293078202b435f860e868f223c1c2913726550d0e011878319750966056957a829f258c73c41198b12122208acf4708c1027e5c0809f02320da40a78b4f06fe096408a828b284a2ff41a390e0822b30044428bfd0c76062c1a3858b110e09641bf81151ee62eac407834317f62ff432e90d90cf227c429e93a70ce61914192434397f630041c5865d255509661e88c00831f1c846a78c651a6a0a3c3769086823b139c08e411997022ffc320809f06d22d3c60083d102320f841da818f16d108360b485db116248bc8de817706ba20ac04e8eb8831f0d0c870836520d90466600818f154a201c08c818b0b1e0f445d58259022a0fa4b238bfb02d21f5450b85db029e0d0c3608715267209e429c87ff041a081411487c1053652341af85dd120a2f6c4e48a228f83583419289ab0d661ec601780f4841b1f542c787ff10be4ce45fd8807142e1b54b068325029226ac0e68e15041a522c01782390bba03fc34e8bdb09c23eec289882b2a3e2f9a36ac85f274e2c44084948d0bfe182470a85dd0daa08e23bed60d215a0524168820d1fb114e63ea85250ee61e943ca87f506c214e49279267212a02740e6860f042a1a3411c47158b1e3d8438a87ff23d6150ca7291bb1d5207c47aa47158ee61fd41c6909f1eed1b065b48f2b20de43ac1b2c28f11122fea12cc169100e0e2c1da83df16d248143b9838d139224148e4835d26aa215c5fd825f048e0964b4383648d1f01ec85a4641813e2ffc600933f17f918ee3e18ea28c03201c4058cdc813f027c3008369169e18764428d5c8c27008c5958b1b161e) (ReplayFast.packedGroup 6 0x416412382451e951e9631f88ee8f1f116c027864500ea146c33a478388b61e0a0e4c04f03911e0e3a48714839300b407981c88efb296456d47158c7e4b52315c62b26c51b960fd90e08dab191496a46c19942070c6294697a9fe33dc1478c528ccb33b467a83fb19cd195ea878cfd07623282320cdd11a1213e468d42d38c821bac16946419a6a1bb4632463b97be23745fa461399862ea22dcc53919f516762eb93bc8abb2edc3548bc2891b12345aa4539a88e33b2246cc2f0d5230a20d6c1ad0cc910965d8919717390f5634b881e87a31f0c4038ee8878f32f40038ba0873713b499443959a02001c5e1436787aa2eda1b2c33b17190d6e407902313b631ca1acd0ff1f790d568cb8c1b1d0e2d121a1c023177e299c5db422da32e0e9411643398bd225844a489db2c22130218ec02317862e845c6940d071906b60be81ac85a71ba462d4243aaea31da106cd67115906fe0bf8ae6832316440df91b12ca1063e3ef8c9a829f4b647c6413995e24fc45834119821252aa08bc8850b2e1e8469b8e3b0d69027e05289570286051468f4085813e05f404f8343022e021461a8b0f023236b41c481390792304209ccc15183a32146178dad07122d541d5880f0faa165c0b1814f22961dcc4ed87ff245e48041ad829b2c3904662ce8085822e0d0c04f808502720f1c08c8f2b1b5a051c2cb87d502c6063c0c88cd718c6203c64291cf25ee353401791d12ba2276c917835b05360cacab78c768323063c4038191190a473c97b8111048630e41068c86848700bc08888070bb6051c2cb87d502c60d9c0c58e1b024a090c0318e1527ce08141ae8905139225a441587730d3a35243ff424382fe201c55b8ae3041b452c10689da8323201c2ed81470b2e1f540b18c49190a473c97b8cd3022200bc8a595d113b622c48de8177105655bc04e869d16ce2c4411e418f828e1f540c791cf25ee2ae4544418f8b2e481444481470b2e1f5490287ff07be30f41964139813e0d0c08b80850232058c58d8613164e2cf440783ab02722c5c0a7818f145a2ce48a589db245e5a74106413996362cf459383ab0db20ed4b238b392bf20d9c0c5858f13ea1f540b1819102224ce442f82790a7204e4194832d02121b5470a813104de1ec209cc3ab13ea04e40a489ab1c2a00bc07f80f509c202d4065817b117a2cc20c8cb1b07560ed4b238b3906ce062c2c785db02c6064414d926d2be61dcc48291eb1392379c597419196360eac1da964716720d9c0c5858f2c1a0c9409c81cd0322150c8dd8a7283230eac4fa81630ee61e543d2838d0c1e272410a84fb239205ec63980b519c62cc20c7c3ab06ce062c2c7880f02c6053c3b9920511120f7c59c914b13b648bc1ad829b058e0b4c3be8f74829f0eac4078163071a501c4e4855709f624148e4817b06ba097c42b4119967e04641e48119028e165c3ea8c65190a473c97b8d4f005e05fcae88ae9236634640c7865f2ade0a3c5278b6721064e9c2ff86748233051c2cb87d502320ed4194832d20be073464291cf25ee57e49d38ab9021217fc3ff96070cea26842d5844a8233051c2cb87d518ca32148e792f71a9e00bc0bf95d115d246cc68c865f051e569469a85ed149e31dc45683df0659021608b8343013e0c740428d5702324cb45fb8243100e05fc0a78191146e31a463891c113b608340888354832328b40b183590672291c64b836703160d54092812b13ca028c0c84355a3a656340ab8143028a48ec70a819184264f9a042c09f0686045c18e8119265a1f840b185eb06fe2fdc2ed8807048608fc0bf814f032228d45198c6918e21f348e0940713b627744f08773245e46f445f835b06ba20ac92f8763040a021431c86150d0602d446988d71362260c3c7852312c20d5444483df190e0a0453386e5038224ac25e865712d90d562cb87fd0ff64ddcaea8ebc83230dfc5fb8163032222241ef83590672291c64b836703160d54092812b13ca51fc008828686ab474cac6815702860514a3f923b050f084c14380d105010ce640385db0b2e1e0c8e088251496276c34e86a9237a33241c680ad0ee61e2c19c818a83232fdc0b1876d03220d641b28c9706ce062c3b683550f7e38249bb940716421dcc35a435586aa3b7a1b2c8070bb6165c0b1813f0f06470441289db13c21aa48de88bf19920e340bd80ad0ee602d43fe86b501ea2c84704419183221dcc1c689c923924c5c3df8355a26209a675e95d506c2055a121c11917ee201c99683c506aa591c1218c6918e2321c8e08a6713c23b0445f80ad24be02d425682688487058cb2383590b2e176c4038365192e30fc9aa89db245e46f41ad835d12d20b1c1218e4b1c9244ba1b2c78306ca31221acccd32bee32c21aac17f029d04666468cd9196e0a7408c8d5506fe22143b690c2823332dc6468cd9053a29ec2cb932d02c6176c4058ae12be605fc3b9878b121624140a7818b117e272492f882b0d3a04640c88d4f1bce349c0568339936a10448f581bd024a36ec4f241918b2e22243b687fd0d6a38245909376823333641e28c652c8e02ec6a78d351bce349c05685dd2af1045e04f8117186a30545878c310f8630742ce8e8713ba258c0bf8ab3236639e461141178686027c0b18119031617540c88117167632246a98cd5023e203c1d5836702fe3544572837f0416)) (q (ReplayFast.packedGroup 6 0x1dcc3cb87a705fe0bf4373815723a601a491d806f0ae629b410980cd061210248028d930be500d69958ef91a7e1f442cb83630ffe16f42e285970fa21ffcae1932b1a7e00d44308183047e17342f28363140e28145d08bbf1776202c0b485230af630845db80ad26e62ee42788a5512e625d44828b99237a0d74af9847108e651f441582050c721d8c3c4869d11a6541c11c89830c6e073a2e2c5970fa21ffc77c8d3f26560d8c1c580350b7b18fc3878719039e060c2e68ba1177e2eec5dc880b02d2148c27894c914aa02b44ba91bd10561a7411c8213144a2d32184c57b19c90bbe5df8b5f2bae2e340e18b5e839f06cc17791f10c1d00d63e885970bde558c43a87f50b7a171440d81cf06120bbc0d88035021e51fa0e7c129024651fc14381cf05110c261848ef905792b76071921c95b755c40f04ad3978616da4f7c7a90b1e307a402cadb100a01824afc79726911bd60c986f486270c4c4af498583264dd23dac58f24122b42071c02301c61f8465e4533944a08e21e3c51b15b9038e01180e30fc230940a840e380461f846128b490b9a179407185ef06c64cac2db8559078e202c0b48359171a051c95e923f177628d4291962513e204444e489d322f224544bd855f08d653ec9078bb9026e2efa1acc7e126560f1c2ac8363061a1f1c1ac8bbb06ca2b4a1acc30d077a15645af87e126560f1c1d087c702d2202c50485b70b0a0d8c2928591025a44bc1b281c30f6a261c6f68f5f206e0a6c3b98c6f02de224c8598bb71e1216ccac180a9021e2ee428a8358864f008c67d40e38fc2038c6128559160d00d60d982230069038e0118c2506c62d2462d8cbd0b0a31cc2998559078e2e340718bbf0cfa4bec19392c48cfb2e343e385cd0ee619f4637812d21662edc2d7836507ce2ee42728c4d0ca626144f740e3878e16142e68c21176e31bc87180e28a6731cc6128b4918b61f740a38c3b0776167419683290b8217140e582ad0ab2055c50480690a6532f66128c44994b146cb574c9b8a46174c4b04c73984a16da637c773203a283262dcc2526552ea60968ba898a3008c622c559177930961bd8bc3184a2d5260dc7730efe306a612c37b188a2d4c622837b184a2204acc8d85168e2d1462d8b40984b31142ed837b169e31bc6288b45184a314c5a34c258f8e4e74612833b16a23d045a54c6f86f6065c5484c4586f659641bd8c45110256646c28fef0306307460c8c5b98a6070c19d81572ae24092622cc4518a2060c1bd8c1d18320e8c629939d0cf2309419d90f907be4392629c111025a58940c54c5186f62c648d992bd05e60bbc0c58679184a1dfc8308ffd03de4282622c18306f659a261ec18327a930b62ca942700de5794ad18d1e984f04440968d910315306e80e818a97ef065c54b45b1a6d215842d88d78881b04bc2c6840c8baf175c6ba4bc397ee0dec5e18aec97ef064c5fac37b169e2f0e1bd88d48b3f1c1c3ad456191021c249b483b92812167c2d8856097531774abe48058e322012036c147025201b25ccc80b02d22452590cf5b02ad266ea3e92d9133524a60a3892906552c563ea8fa4960f008c5e14add870e39cc8cd8f9095b70eec2cf4ad38efe174c9fd832728f906360c6802695374c649bd8ca2951355144124a77901e0d7242dc41d10b5038e5c68a3517421f1c2c4865b01c50a1e143801c94db51fc7de4a5980462eea527c023153528d60118bb4942f1f5450b4a338f121de4291857d08424ed21adc16b06b5285e8bc81470b3928562b284d681d3033c04740e390162c4a070c1631741036e07080db01c5038607480e101ce3a72115d1992779009e013822b1949009e0138a14832b19ac0ca4a159ba62e322cec2f106510e56354859c829f001c1ca8bb517762edc403814e94270ab45b3414f829e27c2508c66107a127c62e994f293df19840038bb4937b2ee45e286f316bd26c62bf83d08dcb422c3728ee68d2348fc2db45618ac21a424d0c77d15c5267688681f31fd125b62af857129f921ae0118cfe8ff3341c6898d2109c634ba3e0c10b0569195e32b8bbc8c83340c32047b18b1e1e543fc43f587ea0fdc616452f804633c2253c00d0569109e77d8f1d0a5e3c921a9c4d710d610bc21340dd8c2e094c39580dd21960d4c14c40598c4e016420d40758f62129a02dc7c1210641b41008ecc80b31914ab4805b00b101c6018804f00e24bc403a4949902a518a495cae903062ab2266c63f099a3872490c0231595221e02689bc84af221c12b491f8062423a48dc1e703c64362201c5b1080524660ab85b6922f16cc9ca490d804633da484c197162923e60118c5280b3016463740d381a6490497541df83be3b0c80d41df91f2077c9ec8fd691f33ad40ee8ed691df23bc47c90d903ba3faa162c9031f8a0b147ab490385860b6c7b548f9a9a223ba0fac1f51fd63ad41008fd683eb23e40fa81f71dc123e686c81f91dad102e292840a91df40a47cf81f7203523768478a111455236e34a8e1d0cd6088245ec63f1db10cce8cf8333233522b63ca8ede8c8f18fc3238800836b189c0da40d7844a309a049c09301ad221e4438f3b04823ce2443c2451fc51c9634a864b0e4901c60188070904b26ac195481d806e00fc25948058776496203cc07500f2165c1cb47c18f823b840fd90d88f8307fc0fe8ed68f63) (q (ReplayFast.packedGroup 6 0xc3c1c3802705f600d418e87d50b2e02f477c91cf25ee04a417f82f1151237fc60f92f5264a1d4c5364035861e4cac18e8005061e009c1e08359006a0e1a17dc02314a100d601a83c711f2165c77c8cd103a2070ca70900d066e07bc5288fa11c2a0bec784816f1ebd0f1e0118ca0806b051c3ea859d00690c3e18e830f01790e4e1488b9686b3521c1c98bbc86ab0eac40385d302d704fc3e685230bd205ac989431d804e2fd42db42bd80462f12013c023004e060c5a3837b1741053e20f87b4804f008c00282bd0f1a008c0c182bd004e2f045a480010a0a02f41b1932b029e52c418e867d06b1053e9958005111a02f41b18147257a48fc1e3814e804f141415e8183141205a45a4880b0b9a02f40028363265634fc52c845f2962009c8cb89db13c248bc8de897b14ee4ef422b82050d3a2edc1aa80ad24a630b4561841888bf165c0a387d5239e4bdc91f845f02222ed4739931d176d141615e85b681f302a407c44578bca326c2438a5486ab06c40548238857b0dec05e800517865a141bd880b0b9a0d8c343830f295e161461381570a0a0d544ed89e1237a25ec8bf89f10be61dcc60d818b155e491461995e508ae050c8c789fd057a18140eb81e08a0b202c61392bd22f2062c2ca89f10c7227244e991c912f63a1c52a850515211a1e1bd880b0b9a0d8c2a4830f295e1f0c2c28c27273a18e43308b1313621dcc60d818b13fa4af49228c3302864d8231cc18316950c3e1bd8889190a0c3a2e2d1a1119242da1ffcc0b17aa2e7c1ff87c70cc25a9a2decc272b9516a60c1819715590de68cb93312bb90c3e1bc85a9061e2b3c8d045a9a2621fec17f8e088a731d2c030853886f3165c9bb837902ad14e62a4880b0b9a2cdc0ab818b184e048c2bd95dd0f9a0e944eb84e10a6351fc07e44bf828e048c15695cc88e70ea448444218a361d6c3ae86630d6d0ffe5ea84eb17dd03e628e9672817b02f407c832701c603e600280bd01f20ffc0118cfc87ff03e400280bd07a30dec61a434780460c4e6288cf881f302f407c81a5017a03e41b4831300460d1a189c02307a202f407c8005111e0da41d58313077e328487587cd045a0c44a0390370ee6570c3fd8acf26ed0f462db80f9817a0dec07c8c2e82d704fc291816b0afa107c49d85a9117612fc92f40f986f602f407c8bc3183a0dec1b18b4f18620eac743819913b6306c8de83d087df472474394da81f30dec05e8bc30626307469f818b0ba6148c1bd88070bd20d8c0b48b4f144e28a44898c190f9a48ac533940702fe276c4f08c291df22acc9178961117e29dc92f80870d0e02d45198c2300de579428c80f887a30e546144343972e05f458f41a5804632ea05ec1a5017a060c58341a5817a038e1bd8b54817b038c1a181a5017a065c189892110d6001c0118bbe81c70d0c0d280e3017a0d8c18992bd031615ec2e68183032e300c55383d1236645d21a1c2a3034b02f40d28ad30627165c00291cf142e0bfc6ff83df111d0c268fe8afa841f3a9490741a58046001444580e3017a0694107837b257a062ca57877f05df362c7b4420f834a038c05e8363243a161495e85cd128a19741e841a59786064c0c18af681c7008c00280e3000a1e3205ec023017a0bbc37180bd817a083c1bd8309034a0c62151c18329b906961bd8363122234fc0c59679028317348cb89db237a4ef434f83a5101615ec3e689d709e21424a758c210bca060c0a08b4b2cce2a420a0d19713b645ac94c83ef245e22c44ee83a50f9a2f2c3c487790a46202c0b4822d193605dc0d28a770546021c0128141113d0c2600280e285fb347c07d420f817a001444780270f1a16dca588791101617341b187cd232e53ac4ed91bd1dd61dcc93a8183176a48fc99540bd817a083c177c37b03062d1a152c1831765083e37180bd800a02f41bd80e3295e0c641bd96790b0a071e8cb95ad13b9038e1bd9684817b001401385cd06c616dc3c68a9b13b646f4775921d0ab22e34637834280fb19744b74035828e32741798ab0800b008c002400f832e2652002cad3000a30946b782fd10fe330475e8d88800b2b4c0718005001e33e4528898a801f00145698add0b2e1f4443e95c3239a0bfc0078d6318aa262a007c00f1315001603e800515a6038c67c8597028e1f7401a91cf05fe0bc40e387fe80fb2b4c00281470fba2b742cb91cf142e0bc41dd81c7000a2b4c2cb81470fba1ffc17f91d2806b165c1dd8a16800b038c01a8cf90fa22b4c67d85ef070e4cac69f8cf50a463be45de817f194232ec1d1880b02c6176c2f5813f0b2e33dc5268a5106c600143ff877305fe4bec56f81571c1627244e982a5072e01bc91d890517324a1470a8ce700fa0d74343865f0afa3e04b47853102de0ffc78b8421062500166508bbd19760e8c00283bd0d82106c34b900c800b194c67a85230746202c0b185db0bd633dc5288363057e08fc177882b1392274427d8905173226a492f95f306ba021c34380b5054a08141078fbd11a6235c27088eb11561ce437084bf050a02f4322800485df294434e8539015a0bbc0ab8d4701e90bbe056950100d248eca3f847b0426033676984b2806b05446bd838715ba2b4c3e88597006a03343ff82ff05fa2b6c0ab40cd8836060c06641cf8386575a066c0df077a0bba01ac5cd1df234fc9958363006a) (ReplayFast.packedGroup 6 0x173c25785f727e22dcc3e68eaf045a275c592861989c253ac2788b7916fa01bc08ac4290cd604522fbcb87120e2e72257c59719a2051cb0387d5239e005c006801b021226bc412838187020752212c0a5084912b60c98a82884b060c2128f9688e7064c150890715e510960c58139110a10940c982a11aba1fe4145442582720fc61bf82a583262bb209cc57b032604e2052c18b13620294a5f8e9f1df2152400282a50b2e33442bd81830b9e2eb45d88a03100e007417e897323920f841c5885726f61bac5c583c916b90bf62f9920f09e22e8c3358ba6814b26c42cb8005031615ec05288852c1217dc62193f30f7e1f4c30c85a90b9e060c4f38a97154e1a7c1d28a9f028313f4a3b40a5936202942d48597000a15246688ef9030605a40c5857b0b9e30346038a2106de30845f18d1f02822fbc87f84ac8283202c2788a5516ae25cc4ba8905237a0f84415838b0d3a342a052c1831362165c002818b0b9e3be423980a515562a9c0a08a9d241e25cc8e4919726aa2a5c1e489088283060c2bd836f18422a7c00285cf05fa2a5c1d291970f1a050217ec4290bda165c0a387d52a6615dc549828f1c2d0296407818302d200140c585230b9e1794052897312ea25dc48291c9122a22c48de92b5232e0fc423582fd180a2864658836f25f6473c8d983c9101220ac3bc8111179e2dac98e8a7527d90bf68cb85491df2203c0c180050af6173c9aa82fd084a59e41f0838b066d0bf62f692f7182e265402f90ff0cbe140c64940a58b2e33442a48ef90306062c2bd85cf0be613840528a1b21fe00743358bcf09ee0bf45ee40a58b9e15ec2f984e10b2e33442a48ef9101e060c0b480050a461794a51850313ca276c4b0846b014a12bc0658df507ea03ec68f8bc6895f001452b414186de0502052c80f0b9e148c2f28169030615eca5185f30a0627944ed896108d645ac27085ed25ee473c60b91b3079248ec08890ff178e029454384af09b62d2c324936e93cb465c9aa899517222d6c8fe8b8e932b46cc1e48b6088e7060c002899515422a9c2788a5512e647248cb96bf152e0f24239499580c2203c0c181690af6148c2e785e50a9233444ca89db13c245ac8de896112f611ac4f28be9180a560ca7d801d06de2f745e780a510564e7434e8111095d27962e7857b0be613840308183241e528c2788bc917ae01bc8254995901e060c0029197132a2fa465883c916d60ea4a884995a32e060c0029355132a2d941e48b9293633a7c0c589b127ee27944c2819306de15ec0c18b0313e6308457d807788ee143ca398005122202b41f080fb01fe031406583c528b21f540d8951900ee00744d5964293634fdc0c580051362262a4f2c193190526c67cb82a309e229544b991c9132b0f841c596be9317064c0c18afc92df1984626494189ee53da49dc7d51c51248614d822c922f04b43d496b92d32467c1854913870a224c372490389fa13c46b98cea91f314943d09509088a1ffa475c7f31281130e261823c91af483c281865f22d9119e2708467147d234e2c295b48013002400986cc917705cc79648ad86c246ec01d94b2915705c40b98efe913f0e649f88ac490e31dcc76f47038e061bf445c486b8bae21862a38c2090bb21fc47a481786d632fa401c58514851fe6586836b16151c3e28e866f0e1e3a2c3af445f8b1e149417f8ca5136a177422f86932a5d1fb673984050e391ec68cf903a86ab02b41aa45b38b6647e2115c22b1b7d1b1600285fd03661b1466747a7869e106c3ab479782e63c223a2c0050e8a54a440145d18ee617423c8c80b265e1e364ed8765916248bc8de83368ec7001451645d185360c1a28bc5db17310d962e891a686930d241b243f787ee145a3aec005145d1d6e00292648c8319043fc44cd84ee133216ac2d51205024e002808480a7014c049473987be41b2215c59308551c3e3e787b08c571f3c4564629800a18a2183c005060d0c2e002830a860b00141824303800a0c0a1c4c00507110e0e0028382870b00141c244a9895218aa277c81709dd1b460028ab48d9b279409846b78bfa387a34fc8850d990b7e15f82de8d0f45e4656467d857e217205ec0bd260518e626f87648a2f104428b4635828e34b22d0c52b14bd16760178d688a0b220c7bd42f385e637ea22fc56d0c690f463e99292870f0edc3f643818fa63d421bec36f15bd0dee82f8a2e846706dc11942b38c1a0aca1acc36f249d07060e08a5c86ab1b4411e431786760c5a19bc807000a05a41b795f31dd64ef41ae829b0ee61a7410295f4864f55c420d805a863b00141f0430f91160bc600283ea85c719e4a26406d8b2a01b2059c5ed2b3e168428a83e7019615942d785c101f61b740594005804600120a8c65b1e81038e43c881505c621c2013c4770a1e55e4a398d1e800b00141be83811691001600280e3004e0c9a071c023000a009c0a84035990a481a013c0e3000b008c01a8005004e33f401a8005004e0f4201ac03505e2009c1a342ff8d9602b428d891682d715f40b542f186f6009c178969285f70d045fe42f186f600d40138bc3183a2d3c61883ab1d0e314c98689dd273a062c4b18c23257a4e2c60c4035804e0c3c0d28027061e00d418e80bd070e0bc40118bbd078e0bec2cb8d3f1df233d49958cd11c2a509c673857d06aa33c428a90f085e3)))) (q (q (ReplayFast.packedGroup 6 0x1c743628bdf0c76104c69c84f7221614545f544578abe048c8bc43f19f2e536c4c2816d87c20e2c9864087830602940c5816d010d0c3e2cb8a2d19a20e241458e150a663ef2043c889010e46ac0418701251e04e46b785c505170d8448f8156827312b428581b70309021e09c8c85010e05d40db8a95155a08ce4838a96810f04e464287270af60dbc1cc8b8916e63abc01a823f010d05d62fb8c0c810f05a42bd85cf0bca202c1cc8b8916e64dec4ed89e1245e46f464d897b06ba3bac4158683010e1e2422b940a82733e5c25681b7027105b63b180a5831608cc0b680a527ee060c5d68a9916ea2ebc08f89391bb22e2c2818174814b02940b680830466062c43f93f71ade165c7658d89231652fc3b9857b0b9e47ec0ab815f022215cc0a1939f0a76060c8b58bad12ea17cc90784e108c22e8a0b6c233014a062c145818315320c3c2a48a03175a173c5d8816d175e1dfc05e8b8b0f8e3bc45d1806f273a1654af2923f0222048c00e857314923244335865308cd0a2e9fb823383060a2c0528233031615ec1f88b83154e0e641b58c0510f6486c658893918063b2c3088d8887e30a2c11980a507e2183443d818b1aba2d0c3bc893916a51de690d8b448c1b062c51c860d18124f245c3460d8af6173c1cc92fb152a274c4bd92850be6483c67984e109e22de41fc8b9516f90fc614580a50466020c0c5887f1ade165c7658d89198221749c0876d0ee6462c1f8860d0ef218446ae836b16851de643f8a95152e1a7e14e833121691846041918b23f635740ab86e50c223af2306c0a50772020c8c587bb0c12183438f8aab170e47ec1b58cd10dca057c1c481431c2a51aa1f8c57b07324bec54a89d323f64a148a28156851708cc052828b0306062ca6c850b030a486c0c98af112722bca145c18310fe062c285818507e20a2c1b5819315e10a2e0c9828b15e1142e2bd819307322bc2119c0a5031608cc0c1816d1806142c1878cb10f8e357c602450ba43602f2119c183000a029411984d790f60faa17ec65d067643e2119c2fd046600140c5857b0a46173c2f2869f15522aac629877f06de308497d8a9f1392274c28b897b250a11ac2f9920f19e613842788a9d07f22a842ca842909ae1a1c0da850a8d3f173c05e869f173a30243e38b5504160c245e946c38e72438234fc18b017a00140b4857b0b9e0dbc4058c210d3e2f7c5a980ad04162f441f0920f071625cc4ba89051da91a7e405836f0af6173c62989f1273a274c4e7917512f6258c94f886685fb060c11980a505fa0c3e43d82f085fb062c05e818503262c1457982a58f8e357a119c0a502db21fc17840d38d3e08ca052c18301a602940c585cf175a2ebc5d98a990f8605b45ba878712723a8cb078b8b15ea05d68d98ba282db2ebc3e18a03175a062c2bd85cf000a4fdc2a4816d273a5794091801d05fa19ac4b98ba723921ba41e5885882db2ebc3e18bad1746483cb07897312ea25dc3bf9283239245ac95a8bb102da0aac5d38ba525162d1a069c0a50316034c0c182a5061e05d45c48aad180e047c49c8dd9173e140c25ed1b317a905d618787c302ea0e745c14175861e0a9425e877902ea4f2454a41758f8615ec2e786c3034e1ef408f893902ea37623decb7316fa3abc27894768ef31ef454a877915251ef610591b31b720de44ed916b24f22d0a25ec30f097a1fe4361c3b50f7a1b0c1e447f98f86203c2e787f92c1e53ac3c383a516e51fe65bc8939171d1ef69e48b42897b173c25e8b7916c21de693c895526a912f6b0785030f0e27dc5ac430f854a15ec2e78b851552302c32493f12366302410783c906fe2d4a152c18329ba53649e482a081a7060c06941c7888242640fd90ec81a70a9400280a50b9e034c6058aad180e0c3c0e38b9f0f8e2d5c1058bd506130cec0a841c78316173c8d983c917aa2dc4907865b0a0625cc4ba897712f24a0c8b592b513522d5c1558be30bc24a2c05686d317de08f437687bd102212f48cd899881a70a94052818b0af60c245548aa701a6071c54b40d395522a9c002818b028e2a441e487c3101e05a429185cf0bca2a4c9aa83a913ee276c98694eb09c213c427e8961187a2a745508a9f08d645bc8b093a50bc21b4c76380d28a630ed418e4309800a15ec2e783090c92295c3e18549101e00141f0838b06f251dc4ee84e112c61de450d8cb127162f3c2ca806f0a611de627087c329d61de42ca806f195614c6ad185308ef3569c5c74649901e173c6018b9b0f9a0e94a7584af97a2082c5a94309861e203c00285cf23660f2418483e10716083c3e19477095e2dac5e7963f09ee2fa49458bdc895f53ac27884fd17924a2c5e3420f98062db41078bd086132d445a987c3101e173c5a594eb07160c72152c1831f2e029415284ad031615ec324880f0b9e064c15184af16462bcc1d2947729d613c427e8af90612262a324c005079212be2e781930546536c57789f71222109627884fd13164a2c57d42a5814a222c6c682a4814b060c21280a5031615ec5ba8bb327e22ec44428d5d168d10960c18425014a062c2bd84af152a2ab49f88907155636b454b44af831615ec2578b89073230344428d5d16ad12be25788851b5a357432488cd170519264078597031615ec2e78619120e59e230ccb730f9a3abc30c89d6895f203c2cb818b0af6) (q (ReplayFast.packedGroup 6 0x173c0c982a1249a2a044e98af312f61f7490785f315f213c405581951315053e03b880b06de1f8404385cf03260a8c05e8af30f8e161432e833b162605447154103830601dc4c2810329ba1f8444582a11f2e1e0417741038fc2222c6c6891080ef021c03b814f0206098c0c18087029e01dc081827f1b3615841ba888118122db41b7880b2b322e6c17883911709040e44094312c76256c041928f020610446b78d89211e3af2081c9b50bba46ac2c788cb291a040a0a7c077029e09fc1318df303060c621a8c5ef028e36043ee8aa318ed0c66405836f010e17742e78c03155235cc5e88583241e140c4b9897512ee4a0c8de92b525f620ac3b98b530d3a594405683f92af22fac6a2843b0872017c394930701e909fe03b94d9029f021cb1d887f01064a3c0a78d892316021c20889b5048706f42e2414fa7ee060c0c28169010e58ec42e838b10fe020c94787d10b9e064c1508af310e22b8203bc077029e572c03b814f04c6021c03b814f0486366c20885dd030630245548d730a362f442c181bb170a241c5cd8147248e027c4ab812501f6399487f869d17d613ac1b641bb882216440028ba9025a4af492283e10d0e050c1e28a6d0375090e03b94d9029f053c13f82430b5109fe7cb814f829e090ca5f80870bba58d40c18a95120e321454b4243911200d4516838907d2096413f8ca4829f060c9fb8185095a1d8c2398087022622244da858f0b9e5004902862b2d0e1dcc97d89d312f6064c57c84210c1e53ec37e898a80ef01dcae580771116053c0c180870b9e2ebc5548d73041e57e4324414fa9b201de2e78087063201dc0a781830bba58d46038bb3181a2ab45c480ad1ae62f542c1920f0a060db44ba89770d3a46f495a957912d22fbc3b9841f15a21ed41fc931526ed053e7cb807783060c64043858f0bba173c03b8a9917622eb4056880727ee58d46b98b7517460ddc2c1920f0a0625cc4ba8977239246f495a917f277a1dcc34e8ad12af20fe45d3842b06a22e2a03bc319010e26d42c785dd0a4a173c40780772c6a10440a78aab180a287c0ba8d730faa051c9d1924701a62f4c4ab81bd00be04944b989770b06140c23d865f0486472495a843f257651fc9b28bec829f021c0a791e70ee64bec4e491c9232e16f41c78d73154d0e3e9aa837923662a4a0a7c08708221774b1a89b50b1e14940a78aa71706286c0568907071e32c20a7c36f010e10442ee9635101e05a44da858f0b9e053c4838407153a2a5c2c1920f0a06491c4ba897706da044445891bd256a1a740bb8969013a1dcc90683f90855101e208858f0bba02b466884070b06483c281897312ea25dc1b691c9237a4ad434e935512d255e49e5877323d62b4409283f908562d6c5c9947f2d7e0e2c143442b8faa46bc9d14407815a10442ee9635136a163c2928b8f14160e3e3ea8147248e255c0de812504860ed4a3f821314da18e4b3f82390a1e1a2438d4243aaea090c7508be4829f2a544ff8b790b06483c30c897312ea051c9d19247239246f44ab81bd024a119c9de821314da1a748024077830a0c6403b94dd095a02b404381130bba064c15084730faa053c57c840523ce10ac28c8795080d053e2ee85cf0b06483c281897512ee0db48de92b50d3a25a4abc8773029e262a03bc0870f52479c089880f0b9e064c1518a8315f201dc907898b063a25cc374952c86335a140c18b470a660e242e78a911f660c640c989072cf22bb48d98b4b0792483c8e5838e8b7b193c55c85391ae62a5a29cc147135d14ce04396991221119e2338b748a17004c92b446796b24d545c4441395ea2bbc584935516050fc61dc885c87bb30145ce95a718110e3e5a88b57168e4d545a04379900e36e41bc4087832e021a1bcc85726f61bac5ad430f8af64fc209cc36302ee027453280fa81a730149078bd2816704a40ab8031005e0c2a052c59701a5021e0c580a5010e060c2bd8a99140606dc5d880b31766220409c8b750106047c3c5928f273e2e2c8b589bb03262bd40b695a9175d05b604185ef036e1f448d585971ade36249f28e910e021d0c3a485a1061d04e6059816d176502ce0db8bb10af64fc45ba800501662ebc3bf83e10716564c0b88198816706dc5d8857b27e21d8c5ba4087830602941bc80b3010e02940c58a3902722204041928f0af60fc41c78b8712722e721c7c57b07e20e645b994991abd04e62bd8139152a227c55541398af604e41f8838f02ea0e645c48def16e50e3e2bd83dd0b9e46cc1e4836308262e1c606811f0f860e3a209c57b0b9e0e645c48a1116f10f762098b87181a0f745b7441387322e2459a8b5887e32e141cc8c088167060c052967701650de60db8fc7152102ce05280b302db220417840b3800a021c052818b07e202cc5568aa902da2aaa059c00503160f841c58413016630246068b9d143e4cc44ee896327162f4c6168980816700141f083c5071615ec2e7836f101602cc5cf8c0b0b7a1dfc3e3939d162619845ea40b386de173c1bc930d0a72276c4f0806f116248bc8de897b17a20cdca7d80b317d5104e00285cf23660f242098c09181a2f4c5b789f709ee2d5438e8be0882700141e4814723660f841c581690316173c1b7880b0826302c2de877f02ae3824936806305360cac1838deb03a9104e405836f000a4c345e88b6d295e) (ReplayFast.packedGroup 6 0x63e5c5939d27162e8a03fc07f114e0aa20a6cd810fba17bc0a391b314761c6463b409f810e14942c780d32c76020c43f88f507e21f44947809f03062e745d88b8716de06146c4876d231607649db409f81a6009c0c780872c76020c43f93810dc223d494783f1030605346b78d891d961dcc329918b034e256c04f41a7a5f627444d4838b06fa021c5928243032e24dc095958d153d05360c1880b010e58ec041887f11ea0e2c947814d034e064c5798af1242a21a4485897b053d06ee0c98afa834f202ca6e819305422bcc57d9215275e288a0c7c0d310fe021cb1d8083251e1f441f888f50b1e009c2928183174a280c5c58f311b121db404f918b0d162eb40ec86a921f6433c188903e81a7034c9a380d3010e163c013818f03764fdc0d388892d0e060c5d28bb314062e2c40387cd032e2a6451683e907120e2c387885517462784115c97b1281069e2e78183174a2ecc5c58bad16ea065c40386a907da0ddc54c882b04562e9c4e98b5d12f6069c9078ba28377021c69f80d327ed063e01380d30306021c2e78ba50376065c54c8f31236632140c78ba3175a2d7432f86a9051e36920ddc08729d24fda0d0c54f0a2d034e0c181a1187a06846068027010e173c4c28d3f02ea46cc64280d3180a063c4b98e4f16dd06860c18197004e06ec17787631112021c1a8876d06b2068434f8b9e8343021c01381bb0ec60bbc1a883591112163cb43880b0b9e241c5c88a97140228b4b23838907161c3c2e28b8f0516160c27b81a11dbd0d66444858f2d0e2dec54a89ff17122dcc516919707122784387897b12822de21a8c19308e62c22177c889010e163ca0092050ee64bec4e9897b0326321414fcafb12822be20ddc1bb06b20bbc1bc8193053e0d421bcccb1120e301a14fc36f02d20a7c1bc8be3155a21ac6108bef0b06069c5ea437986de241c5c88a9707da30845c98583034e2e3a14fc37917c62e7c5b88a23053a50dc14f4379920e0de45228b9086b31f540dd81931016021c2c7852506a2051c0c78359154e301c5ee8b6b23660ea45e795ef12822fa44b985ed120a368c5b3418f828e163c9d192470faa14941da818f0a722ae49d387ff0bfe539433a844b0b5659421acc36f0b9e0d642c1920f184225cc5f18e4f16c50d661ac84bd15590d660a380870a4a0d648d99295153e0fb45504359978e2d845fc8a2286a30dbc2f284ad29ba3e5c57d8c2114460fb42a3858313922bf428b8af9239211ac6fa841285df0dbc5bd8a9517062e246108a670b06161c5b98b7923662bc20ddc0870376064c69f8b0915e62bec5338b028377021c00294e903260a8c57d8a23079227248e48412804f065c01340ab8cc21a9a04fc8cb1add01de28d80ad00021b2c73989f908be1d7c82884052301009e0c18027010e01dc3f080ab1b3616142e78a99176235cc5d1809f175a146c0dd8b7506ee1e040818b8b10061f1c19a8bb318821fa444084eb0d3a167c5d34103ab3212245d9409f810e35cc5d185910bba173c907865b0a0625dc3f78963256a1724096834516e9009e0c1808700ee1f840558d9b0b0a17742e78027155635cc5e9810303762e1c04f8175173a17bc4408561066a0a745b7868f06b1027e28d8d7317a61f846cd84112b32491c04f8c0d024a03ec330834528fe56d45b741039ae62f4c2c885dd180a034c32d850312ee1fbc4b192b50b9204b41a28b86804f021c05580770bba040c17780271d8a2a5c97d8a8113922a548e48005232e44045564027810e1f846cd85cf037635cc1788351010e1f846cd81bb1ae60bc42c885dd0a4a2dcca4c8027171217bc440856116b20d6409288ad225e46821acc5910fc2149496485ff0c0a44bc33b8661198d009e405836f0b2216142ee85cf232e0e944ed819928ee46f43b984eb105647ac5be869d024a009a0ddc51b000a0fac44081ba85df040c04380ab00ee16142ee85cf248e04441778ec525f60d644e9809d12f617cc270838f153a0fdc701438fa9f62a8428686cb15210bbe0438585257a051c3f08d9b0b9e56648d9826305de0d469268781139e0c664b1957285df17744ab8e650d963eca131cb7909122f52081c0ab00ee021c2ee85cf04c6040c5538ec5152e2a043e38a951de204b43278a9c8207021c405836f0fc2366c2e782ef1ae60bc4081924d1502274c4068cb0820710442c885850fc217745c191772932483c2818b1312ee25e43b992b5135259448f583f9024a10e4081841f16f90bc65c78a8116f10bbe2c88005025a4914668864f028645d433c8d1f1d9d098e04380ab00ee17742e792bd04c62a9c76289911529098e0439247024a4af42c887e10bba14948d991750cf222b41a8888b21f23ffc0f790a2815702ac9fb414f91021cf2055c193130a060c0558077010e2a0c0a7826315e62a0457880050f8e021c0a78af90b0a177417782f110160dbc0b485cf232e0e944ed89d7116246f4275817710563a244c542ef95e62a04578800502220bbc178d1011f2d0bbe1b783a5045a17440cc427f8ee60c1a131caf9150627cc04385cf04c62bc492689c913a647244bd94fb1316567ca828aef1e4239f45844263800a0f243f68aec829f10147398aec815702ac9fb410388ee143c01390ff25ae136a055c183130a040c2f78077010e1774256814f010649fca6e8585010e))) (q (ReplayFast.packedGroup 6 0x62a038c027054a08240a385ef2b222c646c087dd110201c4aff808320be568438c8a65053e08ac5ff8ae71a9a34cc05c8ccc845708ac0bf83e5170108ae1ab8345157501c63ee8d810bde009c1158d430ab616440c5807102225894184c1bf095901c60a381571d9201c42858deb061659fa115cd812bca1654aa78c3704550a9601394bc853f112c33c428d86de314c0424209853e009c5cb8027053e08245fe425f8f1a465a104c33b004e0a7c12f820907160ee45ff8bab18020db42ed87911701082601395ff06220214b228bab17fe08245c0425f8676009c14f825f054a2a941c58bff16d20dbc14695f10d850a960138baa84bf009c5d58aa5004e0fa412f8b68853f0d04013829f054a5914996817f06f20c245738ae90aa7176c3c842a5804e0a941dc888b07d615361b18092854b009caff854c853f0d0415283c5063a0a7c0138546854b17bc01382a5110236342a64547868a50ea152c027052e009c152859102fe2afc2a38ab6854b009c0c5884f02fe2afc1528ae68a9b05fc18445478676343a29ccaab06ee2a52299c1831aa5143614592be8683060c1a044bd9ede055a257d5e527764582256c08717fd129e3e1877f2b2e4c62249c08718010db65fe8c0117560db45cb430986122b92245cb27167a2c0458f9469167511ce1b5808488cf21ec7cb444d804e5064226938e88bf4fdc5934439804e0c5a215cd4b297243345bf8733219d10862ea903c882702141b58c88823b17ac0b48f63101e3a1c1f7817d13ba27844dc8b1f167223fcad385532a624e2c2a38323162e1dcc59691e7165e176408e8965166211ac6fa4407810a0dac15043ff82a22e8a055cc71192e3354055965a87ef129ca3d43e987d22e5c1d38c3e87db1f1432843e987461faa1f3ccc51756312466a83dda3ae4e2a0d8c005001606c405486b8874b02141b58c8c871f02141b58b80865f203c197865d06fa16140c192ab074a2a5a1bec08506d62aea1bcd4bf15810db61d2940f0a9a3e1a1acccd71aaa32d46459515167908263c0820911290d5e5608abb15c61f14572425f851a070c12f4319992e0dbc65a425fa01a24941a78df92086424c12f8f3e862f0214188c31119ae0dac645431186ee0dbc638430995822b9c55d8aa528d22afa178c06b01ea03fc28986f685df00f43d8429785de2adc14b8c5e85df0a341478ae285530ddc042429f85520214177817f053d0bbe55d837715cd0aa62c285a9187a065c0c192c3152906b636c81ac853f2e041bb8bfe85230ddc150426383060a420d6c6f50359073e1d681ce848716442a194e502ad005600a8d588457051c2f787dd18ee36020ddc2b90591069e63d8c8f0cbe31f20d0c12d0b221ea40bac30b02ea0c1a0c7cec701e606161fa8e1482eb0bd4b254027810e1494013809f0206063c0c2818317c230240d38b8706d606842c881bb173a0cd414e81750bde16c45b783a1187a26045e984f7045623f4480922f11460d5c1028b6f173a44bc0e189e917da145480f422b87420a7418b41bb8342060c08181a7170e027c604802717c206142e7814f181a065c3e18aab23662f4c27b834512dd069e04f8103030630240138be1030a173c0d38b9d0f8e068461e898117a60cec33084f718990616081809f004e06140c18be1181230142c294a312ee258c1ee41858206027c0438525030630240d38b87030a16440cb8aab2366053433c917511160d1487c41a7810e4af40d0c103130905361db8083029a56820c7d3470207027c01381830206063c0c98197034e06ec11582430342098c54a8a81152d098e0cb8193037608ac12181a10b9e2604178894112ea25dc8de8963249a4e2c5b941a18b0a053c0d08263152a12245564263829e16144c082628343202c1b785cf128225cc4ba8977116246f495a81a11055090e1158193032e06ec2e78ec1153e49343c08981139e0c645e3422b8326065c0dd858506de173c1158c2117062a9c9268a8113a632c44bd91b312822f3a115c5cf1d8227ec5ee41bb8b0a0dbc2e781bb15e212b4610924d15022c0c4e489d315e647244bd814f053e45cc5848afd0f8601249f68aee834f021c04f94db032e060c554818f170a28740138bdf0206202c1b781a7180626045e88583128213dc4b9897512ee0db448288b1256a06845cd8907242a302c1d0856116d9068627b8583010e16441b781690b9e17949d1924700be04440bb84930916068421d41a79842160c257418f82060dbc0c1809f004e021c2e78193032e063c0d3822b025a090c1548a9706761f1c1b780051016261c870877311020c1c4908aac8553021c0968157000a164434380310b9e4e741f593e9233e220418e85af18660e2c1e2877307ce06641ff42438b0a00141218c2119622a9c9ce867922ea0cec86c424397ba2e4454f87c7273a0c245e3422b95f62bb41b7858518422c0c00285cf07c20fac1c588810f222c220d3c58503260dbc00280870b9e4af457d8c2116063a141f08b0907161e44488418f832e00140438bdf29b62aa42c8812d273a1a1c5e8919f128230cc4ba87732681040e0c1809f004e2e945d7818f16ea1e040c98af5032e2a640818b8b0f8e0cd46208d6d09ee2eb44c08ba28207161408189511759063e0c1809f175e009c5d2808727ee52fc09692bd273a063c5d1822b1385) (q (ReplayFast.packedGroup 6 0x19449aa961a86832cfc0be8492829314ac0a48a12865f0c9c0c5801507c20e2c05e83eb10fe165c77c939d0a92473c0ab868719a20f1402f834f004e0d0419784ad19ae345c6928d4d196a203c2be83fb0cbe13e48e0934d08810cbe0ab81850baa201c1978374830b03cc076818486eb334c664849b19890d066aa8a7b1c2a0d021a7c0bd002a0fac43f83e1239e0f14193859719a21a1c2a4939d1df2062c1c580270baa0d3c2568cd71a2e355465a8a79101e05ac536850f1a650d3e2ea80ad02ae148c1a0832f198a15f41a7432f82ae0dbc3b289db232e32c45238ca7247651fc197422d8f9a08b42e89406869f325c5258bab198a4ed4536841f0a1e332a1a0ca7b19b234646a7923b28fe0dbc197c65f04263b3c38a8970864f02f41a783ea863302f400a83eb10fe0f842cb91cf2b1a055c0ad83c5028609d407980ed06230fd47de4275a7ce084c139827509be48ea171c04309590a46148808485af38e40308513216109364ee92b5038d091e19d90ec838b154c9f7407180e22c9a05ec63d017a009c6a88cd506de536c6a580150416399c33c81c51a2902de65994e3016d02f612380bd05ae009c1a5824702fa36341f08e6717fe2eac432836f04990b5e01380151cce0b5c6588b1f063230fc32e820b051e3f7216bc247002a36341f088651cce009c19d82d7049a0dbc6a68b3d18c6082c171424d87c24374361824d064e406a126c0151236093433c820b2c350b5e00a8b2704160f9a0cac40d0329091e1f5888b2352222c12382a1004e32246348b81190e00541058e6705c6259a123c027048e11342454247804e0c4444585ef002a082c1f08e670716219443182470ee64ecc3db889922a614942c881d905ae35441ba8cb319aa176c57042d785ae32c461f8ca70cb6420c88e824d20510b5e19a86c321ba42ac86c901b053a1cb41268c4a848f00541f0820b004e0c4418282471aa20dd46308cb319aa202c1c84247848e32d46588c3f194e1e0432d8e6d2112449c88f824d00b240ba123c33521be1b0c86e878119ae2ffc63182471bd10b5644c920b056d0b0616582d505ae0b047a942fd88263352172cb2708e62c6a166c473190d0a4e1d28cd884c7175463885371989065e2c8850c812702141b58c38809711cc634401580960dfc6ab801480db21ec17282fc802b065c0498bfd032e024c0258fc717f606b40258fc7059a21441bf832f079200542f4819704c6024c5b486eb05262eac7958169101e0e3c99885072426276c4ef8bcd17e226a42ca95e500da148c2ea917912c2197436b812308d61cec2708501003a1a745ed80a708b10cbe0d682cd10a2065c049804b172e2eac1c79197242627745f889630afe569a166c1970126012c1bf84d718010a5e1669062832f065c131c26301262a92131c2630126012c1bf829707922a6454b8087120e064c54a921315050a5e025837f07d6098c049804b1f8e2aa45538a9315321f0c04385cf0752203c4fb94eb0dea138427884fd153a2a8454f84af25c5098e1f48aad0127012c30e834102fe060c0258fc715c6012c1bf82630792060c55b83e90096098c0c181631582024c1be82bf2426062c2ea857f0a460fa4025837f07922ba41d987c30dd621644ed8fc7002a17ac5608abb101e258423589ed13d60ecc3e186eb10b2277c4d489db22d6012c1bf8821052e197436b873b2a8e1384243869d0d021dcc30a877715b21ac42f08b1d0956263c40c83f912d64a6431b81110741098e0bf83e900963f1c21c804b035a0d04131865d067624ac1bc832f27be484c2bf818a8873060c57143e980960f9643d8d5c87c746648a543a186160c1c0d992f28727202c9f1436da04a55c476e435f995231fc6fe8bd886af151c644833119650d3e43f843886131cc48414305859201ec1704231a33612ac118938c80f30f1403c42fb91023632152c42f129d0a7e2ed811f0f1659b2146c11f0f160a346599625192d0a3649c8c61297233541d090c684d30c2c084830484bf3b7c0c541cf87c6020c9b4419991ba333a05cc3e917560fa462483ad192d02de0e78c6081272a2c0be8aa480f315341f04071967e154c59e404b835a01c40498d65017201c404992f71aca0f245168027062e0a5c00092bd00f2385c0b98d830096366405b836f061102de6248ac1016e2eaa03cd1cf25ee00bc3ea81470b2e31dc5b3807908960bd40f04093812630f40cc409384be009c1b1809304be00140388597249621fc1348d8884bf01c4146802707c20ee418b8d3f0726009c18b83e10716176c14f8bab04be124a14fc5db06be4dec4ed817f116248bc8de833715810a361468071145a176c14f8475054a30fc6588cb7192e0ea43c69354854b01c4146829f1a7e11d451682fb092636dc1e28bfb16d20a945d542fba0fa0d7c1e2817f156e2b0457182a58dd6070c1b79105069e409a14fc3170b2e492c43f966506220a2cb11428d80e2021c69f8a2d051a098c5fb428d87c20fac0c1819715262a54553853906620a3c39c422b8b8a08262cb828b0ff61ff4aea9376837f23aca0b407180e2009c17d40b986c6009c0494071841201c401394bd03320edc1c580b880e30824152802700e206fc2a683c8837f009c79580b9033306fc5ff40b986de02e40bf8c0103320a349238a0e81732ba4146930d248e) (ReplayFast.packedGroup 6 0x466c109891d0966375417b83010b86043a05ec113017a0a820a0c3e5000102f600080870bbe16143f0811306fe00546ae820b07c221ec1c58c6b0b9e049c1e2814b0256049405e818316ea2e0c0a08b7a817b000400a8d5d10f6044c1bf8a3d017a04bea3f818e82270004043811310a204bc107818304125094a6b420f825e044c428800106fe00540c182090792064c106c5cf15ea2bbc581842513ed082615f83511e6104be089800106fe00546ae83e1110a082c09781830b9e2ebc48395dd076a083a097c183010e00042ef80151aba221410582bf024e052c092837f07c20e2c2c88cd10226173c09782092746065c0c2823d05de20e4b2842098b0a1f0c5c58cb1171e069e2819476825f1f0c2e78907066a0ffc5d641138002357408984670001044e00080870bbe0afc1bf80151aba221443d820b024e04bc0a582ef2ca220e4089414b8b220054ac693e8825f164405493e9024a02f2093c01506fe177c05686d30227065c11e40bd8146060c51086cc80c31f540a3820d2d1637fa000c02700c2153400040ab841208ac6b391a080c300040558061004e2ffc0218005076e21746a88cd71916005458c829b20be05342c8818b068a5a52055c0610002001400a802717fe322c6a68cb519ae05f419883a3167a57c41478c6307e20ee46a8820b0cba4e6a030c001000a02ac1db885d00c2009ca0c82a108c62cec93883ec815701840008005015621fc3e8885d0716009c15080b78bb650640b480b715c20d0a05bc7730f16097a055c0610002001401394190542118c245408fa34255c485b4061800200140418015015621fc1f893810b2e3b2c6b78d8919a2191c8fd815702be15cc0a1853b011e08243d988db08c21a2c289823900c23852055c001000a020c2f7801501560edc39e8b191b02568482f814d0b2202dc05480ad0146178c93f80bd0396120c086801c817b0014325954f1d9212f205bc001000a00540558b1920be05342c887b7031615e404183b72b42360410580b704fa03d40aa8027017a2ff430f8c88817b00143db953f017a0e6430f8baa817b19e40028b81034e3d3a05bc0150c96299476480f48157005405b80bd0002001410580271a560ee4041867906ae049c088807b0156062c2c881250256044a093c1571c12018c43a871901a2190428f8d7f203e079c83840bd802a082c00080050cf202f41ef802706ae41ec87c81e703fe0db205ec001000a020ca718015041619e40f08e2d0da2088c8cf802706ae02e447840b7802a02dc9b980610772082c0008005010619e405e811100f602ac0c5859108220494089ccd128fe0a1a055c001000a009c1ab80ab2c4a2ff465994b9074642b205ec0ad000a055c704806310ea03440f08e2d044646ec14080f1096902de00a80ad041600040028083217e19e40f08e2d14b6088c14591bb07ee01a425a81bd0a1e17ec2fe871f017a062c05b83df10da1efc7048111004e0d5c2158a53015502de0008005016d02f62ee9650816f062c05b825d004e0a3461c40b781061dfc6238a39030602da023c28f10250066374833880030f840a583c9064e00641c580bd07d621fc00080d318ce011c1bc8f8a800300540a583c9017a0c9c000801906320fac05686bf046214942c78127025e1ea408989b5065e47dc07a87ff1b6606fa118c3e102960f241938019071602f41f5887f0316034c171414b817a0fac43f83e1064e00641c5814b01a6319c023834f1f15052e05e801507d621fc1f083c5064e000400c8319071602b40a5802706e9052e3ea85250b1e04bc3d481130bba26d44f78ad123ce19d44e386030c0a50b407f80f5103e052c24e8ea68037003400d81091049006618c80bd07d621fc00c812d01a60c5a0c7c01507c209d407a4019831e005405e83eb10fe034c18b85491df2000418c832f0462006403083f504f2143c2f18d768463005405e8ef90a920cbc1e480010b2e33441f58e15003a03d41098db3046a57b40d9830104624b3ca8685f48463084c35f847b23ee026c3ff85bf037d063e00a80bd07d621fc06983170a923be4000818b0b2e0c6408883e107160f143ea81472746305c8d9805f055e063c2568d4d18c6345c147865f1bc656946928d3321fe143c7de418f80be1754088818f046215f4169892f13b64c5c17a8555033e0fec4a9895d234a10ec48288b5139e13e419b8cd285eb3164690914b17b50b4e2ea916b0eca067c66442319a26341462b8cc5179a0f8c511418f99a200740c78147000211ec169945901e22c4411885ad16cd0b4e4038fbd09c2143c17a82d317f6317c6f88d2e85a7201c169885713b6277c3b2894d18922eac4398cca85eb1c846898c57179a3424169828f1e850abe18b8001022235546328cd91a9e34641b7828f0cbe385c8418de316ce50b469382f5055e0d52197c0cb13110c860b1959a86330f841c580bd07d621fc197858f0632034c18b800126361ea46338543060e0c2c8cf829b06420e449c794192be60de41b789051a4e5a5c6a7439196022cf459f8b27045a2c7a190c5250faa27bc190844486330cbc05e8d3f06310df65818af914622bca1a0cb3926aa2c5a197c32f064e062c1f0838b017a0fac43f802706ea0f24171c5d506820b8c1bcd4190eca276c8cb834286eb062c1a082e30baa0d3ea0c876513b6))))) (q (q (q (ReplayFast.packedGroup 6 0x3e000800e806b0edc18e40159222000600080350ec600d400280430792005400081b7011e012c65a804300fa35545ff8cd7075635440be9331167a277410589632716345a021c08f0096005400081b7008656646aa8cd7101e00d40d88c6317fe0ecc0b185e91aa229e4002817d26622cf44ed820b257a45ac68b871d031634942fc9023033e3e042358d3302221dcc28a80c5060e51cc9804043811e012c00a8001036e2ffc0478015000206dc0258043002a00040db808f009632d46318d5104160f7468b404b806a00140008a2d006a014c00283c9002a00040db8035011e014cacc8f2b009601c47c481c529b501c60388b3a809700040299599002a00d40478f2b03621b1410592bd009610640c580790bb600140498d231a2a33541fd857d0eca0dbc86a907f125e276c0fd81fd08de4c5a049d18d0aa641dc25340798bb6354c66c8d271a321dfc1b7899a80a700d40028001145a023c01a805300fa42bc0498079038a3e22049c035215e176c5fe8cd5196614cc300878d238101e600a8001036e00d4047805300fa42bc038820b00f2201c2a9932f192e33142da89dc80f30054105808f00a601f4a0a8035000a32dc66c8d1918a60dbc19d866114a61b6c86c818b0ee6306c1214053811e01e400082fb0069012e00280ad1c4a146c73986cb04b20ccc8cd823b00a6491201ac001006a012c8db808f002a0004025803507e206dc049829106b1024e000804b111202ac01ac08f002a000401a9599012500d605b8035054102de01a808f002a00040db80b7167a005400081b7271d02de01a808f052200d40478001009622243e880b9016d00d60258001002a02f401a40aba36e02aa05ec95b02d9012e047804b00fa02f400a411389c64c8c3798557289d031600b8515018a3ef2025c08f002a012c05ec001012706dc18b404b800222041c3808f06ae012c1f5408f802a00040db802680fb000444081ce80971c9c047907b0da2088c11791bb1e36415487d87a721de211c12090248003000430e809329b600041bf807d0792024c05e8651000201f4049921b02260474000807d017a486c79580930cba012c5808bab0b160d2c350404b8cba012c00087af0bbe005403e80bd24363cac049879b282605f41f789f5162e268c375828f0dae1cec270869d0c52170440c8f710366080c3ef81ab165e046ca678b31032a2cb208ec00100fa486c00a8093017a3cac08983230316197408e8b0117563a645b4411d8cba175429185e902c605f45938b17101e0d041f786eb051e1b5c4ed89a309c2258439d846b0d3a121c59780ad08b1044e05e8f8a81270054000837f00fa486c02580bd2426082c1f083c903160e2c33c80931a9633546a98bfd1a2a31849aa865f051e276c84195a522d605c4698819f2516348a049d213231a19e4049811319a62fec68993310cc2276caa3916b0ee60474a4b8d210ac6067c0b8910c8227484c0498113179a2da414786d71e7a13e45f3928b17b5044e32e81630bd2484c8c685d50a4635c4089880f2662551c4ed89dd0ee645ac4b092b508d604740938c590556315a093c28f0dae420c270864102e605c4a398f0d16663d9208ec0ad0da64d7c8cd823c8227312466286d7147e13e49458cc88127353c6328c011a32197414795a51a6a4a2ca4b95cf1a4d01f605e809328ca024c00080bd002a044c7268343023a04ec7c5811d00fa4fba08ed0af1602117c19d811c8127012c00080bd06fe00546ae92130a92082c1f0887b0316024c6a58cb31aa6335468a91970afa277495a83c5031e525c691867907f613e432f81c6812700041bf801507c20e2c02592130316357443d820b0a9202f48c68113031e024c9099497231a049c32e8679025e325c6538ca926620fec27c824c825f197419d95a7255626ec4e0880f22d624cc66482ab1989049e65b8d191a4e196c1fd8679048d044e000837f07c2577c6ae40939a9e334c6588d13101e5ac2025c0930002012c90d80bd080e4fbc1724093802a00041bf804b243602f410583e107920e2c089818b01260bf2089c015041600046ae837f0bbe1644923812719a24e8c0928197030a0bbc11e883927e9024e14987c3010a044c166836b071e024c9988c7913b627744ef916b256a253418d411384c6334a025c0bd0226519408980bd02820b94149804b067a34ec097807d18e104be05e95152831044e00080bd1aba21ec097811305f904be00a820b002a164466880010bbe02f41bf8d5d10f602141f083c5024e052c095812502d60dac51b812e82d7005400080bd06fe292c097ce15025d044e05e8001002a357443d837f00960a4c04283e10716082c0c5893902262e02025c04b192d044e2ea893918f231c4407933102d605c44ed89dd190245ac4b1928b033e0d7a05ec0bd0226000404381a72426536c3d785df06fe221453895090b1e1b3c1f995e6834f3574442831e817b064c0c1822b034e0054000837f017a0f24106422b800202f490d8f97034f000404385cf002a0dfc05e921b0b0a1f84089820b24260f841c58c4f0f86060c5ba8b83034e2de205ec22b0546000405e822b0282021c7cb87c30f5e173c2c2823127ee064c0c1880f28ee0df427e91e715f508c61bf83ca845702f4000820fa426021a0c7c0ad0bc21b4c9e59213015a1784369823d0476) (q (ReplayFast.packedGroup 6 0x2d2404380270126034c0078fb3022e060c1044093810e2fcc04f406d804e008c5a4806d011e021ca84809e811f023c0028023169211d4013408f804e008c5a48c1d10fe1f440418c150e7a21741f893811832304430d8b4f053a05f47218b0f0b2e36243b68647209e076480c867d04822dfa036c023169201b4043854d011e0246049802700462d2444280232d21023e0138023169201b40438c350a9a28a45a7891102fe3be42cb8ab3014a28b4668854916aa30bc00e808f18320f248d98c1d1822308c1b786eb051e197c84380e92105023e0118b4900da021c0138a2902fe2acc0528b55011e008c5a4806d010e30d41d8922b13c222fc19080b502c617a4029880713b6326c23591bd245e22c42ea822d06de299c1ae811102ee4ef46148205013a1a74066406d804e5424036809300f30684488406d804e542401180d3169100d632f95a4804f00d4013806d16aa024401a808300da2d542ed807902c6009c0118b49186230543c0837702fa2c3c04a805324f224e42bf811f12a625748b591a5183205fc4989283116a26ec4e783b7029e360455985a3104e568461791b3091a1b841f08c2302723254270850f0aaa13046154095804e01e4036803502fa2c3c0118b490a4a164404a8c19029a59a204acb5518623054a348c1c80db01e4013803500462d246188c1500da52d490d887b1c9a0e2c60c8c1d20f23fbc19a8939053a519c6f48053048a57c42a5406d804e00d40368c1481272d54048c2a9182901e60138b4e80db41e40424027806a008c5a48087001e52bc0c18b4516860cd4013806d16ae241c5a3406d96862d140118b49296a21ec726838b168e3fbc1b5829d0a9657c485a956d0482087c82a40278046009c5a44035806a52bc6184035922200d40369679183101b603c8023169201b4107802680db0cec0118b49000a01b40298591242604b45aa81750bb60dbc3b9947d21c21b6c4e4865d239230bc8cb8881186901b619d87c700462d24002857f14a62d540488c2f00da569c9128c348123008c5a487c70676294c5aa81b72d2501e60118b49011e2d549098078811f20840118b490206307203cc087183900d60118b49001e00146188a29183a05a40478b4f122217ac0bf8147257a2acc02983c9247e152429185d5182200d461183a7186a203c743930d13b627745aa916b12c24ad403c81b708d630ac61782ab18521784287938d09b251cc22b8d1e811f008c5a4800f183a023c5a78c11145230c40118b49000a0e9c46a817f257a051c5598053247e15242bf8c23006a30d474387c3261a27745aa896300f206dc6158c2f21fe196c18a810d024609fc3f24035804600d45a4408f804614c45a4407980462d2490d8c3507564cc40be89df161e25340118b4902fe2acc0db91b3079230bc6118873182101c68bd888c80a7008c0c58b4880a3111c22a8576802b010c2ef85250b2229bc3ee814700a63a4c00a805104f2023c29f4051a4364cac292859114de014c2ef8d97008601e400a809700e221940488e19017a594422187dd028e3a4c02880f6802b01e4038886507761f740a380531d2616446cb8043102a00542ef852514de17bc7df80990126231470c8095017a594402893a2815702ac05b84e70a5d02de0118cec8157008c48140938086177c0a38591024a14fc028815c80e32054ad087dd0bde014c45b81471d2614f42c88d97008601c490d80150bbe1494537809303021b9cb2891e7056601442218e19016e134c05540b7802a1f742f78053116e20546cb804300e2051c7498093030214f4ad086e705663864292859114de177cb28844300a22af490d94f90155024e40a95a10086484c2ef85ef0e3e0dec776405380f2164440a921b002a484c2ef852514de17bc04980b910ca132426785c71dda014c08680b680a717bc29288150bbe171c909812504f238648c493a72ca217fc8c385df0962103c02992b2817301e40498d970a4a16445378015008610c405c88150bbe17bc9238125003a36a470c847f0b8e025c05e96512cbe177c6cb804300f2024c292859114de005490d84310172491c092801d1c3217bc40a847f0b8e025c05e96511b5203542ff91870a1e4caa06ad21b002a14942c88a6f012610c46cb804300f202e49238125003a38642f788150bbe11fc2e38097017a21341c186b72ca2183c3198238817b1eac3cc88390902183a05cc0150a4a16445378431102a010c2ef8d9709aa132c2688dbd29f20244a9295c50a8222a49f4879910724a2c30782190d3502de8c48540815703dc99540938a4a16445378043086617bc3ee89bf274501f61a28c7480f320542ef87dd2582365c292859114de010c90d807101aa201403c85ef00fa1d740a38b66811f01440ab40798e3e10a403c407d8bbe212c42493d280f3164406a860f10921e641c1889d1d1901c640a921b10f255640718aeb0df60e0c364925080a7177c41c86d3082e5942025c7df0c0a4862021c1470b22484c2ef85250086193432281972129010e0a387df0c0a484c19593a7248d00562ef81471c79003e00a8027010e177ca1280430002484c0c8800f236606dc1e48fb30cf2060c8ba85a716a20a3c5a04043804e010c0db800e808700044718027010e000400294250b9e486c00791b31f66060c5ab8b5116a62d2c3e1834502a1) (ReplayFast.packedGroup 6 0x22642cb80ab063a1fc40ae83bd01be094416781531dee4cac91f8195072e02620cacdcf1c6e0b0c725409982a6165c2ce83d10b8e10cc0c08099099e1eb20aec15f000a0a2c03683850f3e20ec42187a10f26018444c8597063a06541df818d04a20b3c0a98ef702ba08540cc415f800a0a2c0368385106a20ec42187a100c222642cb93770ad2057c0ab91310ade050c0a28ef7118652ac2e38283032a0efc0c6963106723ee475b81e51f410a0e0558099047105760ca83bf031a05741414339863a0b0c80b81e320cd0b3e72e82ce84a338d472482c31b9906660ba8e832859057631f81811d061a4a030c597000a01b40a3815d070a1e4c3d0883b106a1e7c93b806d070a051c3ea80ab000a473c9d38f6f1cf63e94194956904da066413d950704720944030914682bb0d8448f815c845f3c041638f0483f307bc76840ab868202aa0aac06d265502ae05580b8826313e4673411d94fa0d2c0fc8fb481c7417c09c40ab845e0c74002806d108220dc13f883d05ce1ad4093905f274e01ec3ec8131028e05542bb835527ea3a3419c92950886047405580e286ab0c74420883d05ce001435a810906aa04d20aac2e702aa42da098c31d107a210435a82e7021200140988355805e42da1a9c023075e33d21a8c5ed2aad047608e90f4869f01b42db434b83fe29f21a1c3431592140412f434389fe13f4565434180da03541c2433d8306050219cc0d504f90cde5de8bb909e22efa09dc02302750cce5c6893917810cbe01180072aa5061e12f81870399094606a87d51106165c49d82192b8644c4b4385fd1032085437f87ad04a216ec93485a1231224a215dd05f0b2e462415d95c3022e17fc0df432d824a0072193c06f0b2e144c08a4323919e1704542431f8ba63baa18ec06d0639080e3848202863b001404a431b804632ec1b78cfa8633185c48741a78c0611e40d343158c4e1d62188c141030602da0e6c1cd16050c160f4900a839b060c12f41998faa13bc19581cd02e9009e0cc8026811f023c01342ffa1c6009a03bc077004d0bf6261802681f303e401342fb8e8a009a17bc2ff004d08f611e802685eb252401342efa012009a172c311004d0b8e657802685a70dcc01342cd9456009a162c6bf004d0b0689b802685734a2c01342af8e3a009a155d005004d0a8e73980268543337c013429b9c4a009a149d36b004d0a4631c8026836306c4013428d8d7a009a117c22f004d08961128026845308a401340af815e009a113c227004d088e1118026842b085401342138426009a10bc217004d029e0538026850f1b2c01342398472009a140c6cf004d06ce0d98026846b08d401340a38146009a054c0a9004d09fe3698026815b02b40134061828e473c91f806084fb01b413cc90d0306098a13ad495057217fc30287cf0cea045a131c02300da2efa12fc06d1219097610787fe84b319146c3424d8abe15cc2b88b668207040c7d58faf058e3eb2123c85f29a9091634a8174818b1f540d5832c811f023c0624243811e1c0a11ec08f14d908ee0478352846f023ca534231811e2092116c08f0d4908ae0478d1e843f023c45c4219811e1412107c08f23ed083604788e88417023c3664205811e4ac2101c08f2369077604790fe83b3023ca9e41cf811e252a0e3c08f0eb507160479272836f023c73f41b1811e38520d5c08f1355069e04793568343023ca444195811e4db20c8c08f12ad063e04792b88317023c8ed4185811e48ea0c0c08f1de505fe047922282ef023c8f94175811e183a00ec08f003905b613681d482d704c4099803d27e9053e19883451945053611e802682970afc182414180462eda000c48d0002008c2dc413b8812339c67884ed19ed02e605c8384824f049c72d41398272371c72b82d11c5d04e609c8dc31bb504e616182dd1c7d04be72d8de105863912093cde105ba3a6a08ecffb05ba44f208dc1470b6d045e2cb87fe821b043478c82d11e21043616182dd1e25040e081905305864132081c2dd05a2412207bc02319cd03a67e58ff9058e3f6a071c0e901c603dc27484f31a4103de4d080e991da03a427884f515b103a64768ad70a12346a071cd2f0efa13fc68e40d58d92009a069d435004d033616082c4817b08dc01340b980020e22052cff71ff220e47fd409f8bf6524a02ec4310192017204ac0232b29024e031800902ad00460368c748013023c0088008812302441ec83db21b5024684283d720e9023e03680231af9021e2c194a080f32764013406d8002009a029c23b004f009c043808f0122021403c8087004e2d3c0498053183205f497b8b0e80a7024c029808700462d24013806d011e15340488d5716aa2d3c0b18c35100e176c1fc96930762470448889db13c2165c0ab9377116245ac8de88bf022205dc94c8eeb064202742be8773016a308c22787fe8127021c0118b49004e01b4047854d012202145a783f32a0200cc0be8b0f0b2e024c4448c2f136633440378ef9231e308c9c98419264e347c32f8c1f0bf6436478188c903ba40a2049c087004e01b45a7817d161e00cca8087fb272601bcb494091810e024460a802700462d2460e836f1d3e2d52048c087011e153415f8090810f008c5a480270126021c2c7852500da0fcc06988850f42177c04a80052a2629c475685b30ada1a348fb40958046))) (q (ReplayFast.packedGroup 6 0xac01d800501c601b40e08653056e1f0430280170ce216942db4017800a0ad400b87c110f20cbc18e80230a9a08240c882c68087022c021403b80da4cac1a780230075010e04b82388077038c03681c10ca646cc33b8043058d00ae071803b00da070418e80b9107a20ec41f88330272026401582391e2a022c06f88792656046c0758e0d063a3c540d586908237053c18e40eb841a06ac19587710c8a05d206fc0b9106600ec41d883f005620f411c80e300da070418e809914e6012c08d85b680970014339867903360752015c03b017220ec419883f01c601b40e080eb01be1dc4025819d005605d20cec31d0c8a0c940a7c14f05b9012e06f8771063a29cc1df819d02ea191402594050b6d067610a83c081bf037c1df820d042a3e7206fc31d0056083406f402b863a026409c802b14e503ae18e80b9107600ec04c813914e620cc41f80e300da070443c80eb005605fa075d1f101d608a418e8099027229cc43a819d00571a6410b802a833b47c418e8099027229cc00281750c8616dc2ce86790b2a50b413b9626833716542c6813281c701b40718883070905ae04991d3021206c208dc31d1e2a073a071c7f70fea00ec036831d000a02e441f88770236038c0828545028e501415a80df85ba06340ce80df05863fca071c03b0fea038c08d80b90fe61fdc0e0831d000a066c04c816b03aa06fc8b78674833700ec3fa80e3023602e4419883f00da02ac3fb81c1000a04249d385450c0a066c99591fb0345066e9d386050cea18243f987f7037e23e422284491cf63bdc08c819a81c70c7400280e283ab0c740028605285a4e9c09c416b82d604cc006852b2a1223e44e5411b80da00ec3fa830b063a29cc002811a821b0da427e814080770014aea95d3007604320cdc4b5033615ac21494528237046c3e0410d80da246204cc10d0131070603681c10c4a188431385ff0bf6091c336833900460444002836301724e9ca84887702663dbc0428c9d162a07540c1826d17762ed411c931d265602b45db4339a39e16da163d32b065e0b1a123c5b700461894311800506c6194c1238385107e21e4b28808503060b1e5e0831d000a0d140ae424783820c743298891112600544a28247068a0b1a18ac559058f008caaa42478a5a0c740028023181e554c0ae41d7863a4cac1978023066507060368315063a188c31380050bfe0b1c8a488b30c4217ec0eb87f70fe619b419c82470381026604c8e30848f04e445981db202a2b3c0d1945e83830c744598339027200146e48fdf277240540e0950b110e091c2ce827d08661cac39a8fe106a23e8a19cc139033a043406f93b90586078c7d341d7862a224c18e86270c4600142ff82c7229222cc2fd8679029e14f40998f6f03ae4054995806f03810c5618e86270c4600142ff82c7229219a4036814f070a0c7443c82dd877e063472842c78c46189c2ff82c685a301b444942c7863a001415b8a72839b28345db8bb51776172c5de419d85ba0b1c1684187839a097c0c3819d177d0c0e00e8097812e460a13bc30304e709cc13b8526860703d499542d983060af206dc0232439003e07a80db0046003a14bc29705b20b1c8324297852e41b2134c93510b103360668303050506863b481a100861ee20ddc26903760a0a165c1771e5205fc436414f867e053a007c00f1599033606682ca860b3b34182906c8437086c119c6950d1202f2007c315001e0c7419c8232862b52fc18a400f801e293c19cc1830629003e007831590a21532089c3b302250c2e8e985b685533f9480187e31ffd09a6154826902120b2414142d181be3f0a167c12d2d6d080610084c685530c2c17082828517051c225428380da02520d3c4e525d9063e3018609031d04de54285c110fa1c1c28a813714fe25b40d3425190ee0bd2126c9a3135a4a0c4bd88110b36483a0c0c87727064a44323870d0301091601183ce847715ac126404b800a012a00dc017003508de15f8606845f576c11a421b843602f2107c06d000d08163b783d480bb018c02e41c98e9213320d3c23b046d0666aa49379272e05320c7c205031e212a0cac2bf0551057e151919b053505765e0882d181e2dda09ec62d0629040e13f84b48113022402a801c81d718fc12240e9828e1f542cb889681cf1f5408b40df82ba29040558fcf01ce037c11488b301d61cd4074810303f63ac2081c06d05564caa075ca4101ce037c1148103116605747e980ab1f9e18540fe8fcd03c60cfc0fd8f9b1d6219140e48ec901d208fc09e80eb053104f634188df11c246544bf8a630d5e04f479940e7948202ac04e823902ba29040558fcf1166057c0ca8fd103fa3f340cc820f132e239c07381a6841f19fc7e9861514e61abc879848509223f2497e80e8834f0a640f182531f361acc799419987b622ca0cac8b302ba06540fe8fcc832b1ad40af874704f9057e52088b302ba02ac7e7872b0e663f447e681e303f63e6c3d28eb082bb0b0c16e81ef20d1043608682dd05863902086cddd058e371206fc10d045d026672c82d11b910186030815f01be2b3c04c40df82be0014145806d070a1e7c41a883b10861e840308597015644c49c285670ada382410783bf031a3bdc34981a70b8e226c995869908fa11941558755027644b204cc15f000a0a2c0368385106a20ec42187a100c2) (q (ReplayFast.packedGroup 6 0x4141834025800a421403d80f101de3b8c029804f03920092027c00500f603c477180ef00a6053484280031cd239ac02780eb00fa0794815407d84de016203dc005222a013c842872f224600148428a6500c3436c0f1902a809f000c13e404b80963b8a012c1ff2235000e00280031dc60094842404b800a00960fd90da80070014001908500fa448c0788f4904a601b4122800500c2000c28e804f01e60534b568031009601ec88780f11e9201b4029908504da084c881801d07a605e40a1819106cd000e002807d00c2013c02580d9222a1d6432294e52ad22b3c887830d00063c8c0a68053091e0094018813d2baa05b4359821502ea0a4415f82ad1e921d84080807f2179000e0028061009e01f43ac9569047e191488a9123210a1c9c06c80ed1e9212ec048816d22060f4c0bc829911ca000a048c0051e9208fc891908520ae267c04888d080fb00148428061009e012c532954f1e9209ec138870b2206014c079911502f20f4c0368bb9176e13941b4407b800a03cca8b814c80e7001488d81e721090186002902b210a078c86d404b800a0a6c02580050a3602b415182f708060184039911b2a021774314834f1cca58d48598f79025a043c0c24073800a018484280ad00a6146c329875903ce42ec8154061800a421405680531dc64fe400281e503fe40ac359911a809700141604043800a449201dcc6d040e049a014c0051c0d005e002814c8027001402940098b2252140e74007823a005a002c06d018201b4011800f188a003c00386d100da0554004831d0b9e16142db80ff09c217cc4ba916b24f2012c00280b90bbe065a007c02300da5552003c009000e42da004c15500da003c004807b005a001c18e8005015a028c105810702121ad42db83110ee601840378cb9065e28d402585cb06d1002603685b700f6001c18e800f001203cc7c780ad05ce01b4030832f021a024a004c00900da01f2004c007063a01ec3ba82e7001e00140048fe520f6462400981f325ca00ec87c4009815601ec003831d0012400416d8f94801301b4090838500f6001c7ae800f1f82377c0048fb1063a0b9c3ba8a61015600b44108843106a0bcc02180b1090a127c2508f8f1fea00a430b8319131e264c8ca919114c6100479b8435086e01cc7ff803b80c200ea090c007063a0b6c0f78f6680fb04840c4407b8da2003e0078007000a3c6c03d95d51e1e07f4797407b801201ea007c005013a01b42db806100fa0024003800520f64154055823921f600c4aea90f90e6606f48dd85fb21de211c120823f1d924092004c009001d04c62ef89c4801f04d4114806d027204c4512800e80130d3c03082230012078485d8130826b04d409c822303c104d6853813482730d3c0308223001104d600380b9102a547443687db04461712098c0ab000e1d5c13e8131228644fc39590a2826334a485287290e6642a2097c39522d2528a03ec0232aaa01f404ac023012a060c1a28bc0824f0ddc40b411f92be05d208dc879054d024e036932b0b6e018401d800501262464055800703c209f43af8757055609c4aa740c18b6e018603080071bfe001418e95c30ff61f3c704922d22921ad205fc179177d000e05f80030181046608c8735061104668898733210103ae842911b0e5a448a071d0db03fa446a070d0411046411a06fc26d0461036e2118e948153008c6508369048a1b0434b80bb075a09ac190402b8e1653d2003c0070171005e76d8dc11d65001e01180a9045201b441d8005002e0c741b185b72656001c04285cf03062e8415e8907171a039c5e088910f86509c5da839d009615040958125068a1984626802b09c208f2003c06d2656001c2db40a981b6008c1a7809d00da20cc41f883b002e026499580a30152073c07180df10ee038206fc017107601b406d809d00460d3c04c932b014620fc41980a9039e038c18e832f0666037a071d32b063a0d8c073832f1782327c06fc1910095036e01180df107a08e40d4806d107e20ec1a780e310ee21e4189831d06c6173c37180eb01b616140c18333177e2e344168335053a1f1cb28815105d228d447b840512f6528c5db40eb863a051c00a9555128a0c546ec8bbf2656140c91f8a3481c701b441e883f1076005c0028363010a0384073889105b20d8c00280850dc600141b180850b9e060c4078bc10b0a1f0c071897513b617cc1a6885281c7001418e916b24f2065c02540e1800a0d8c042831d03060dc45d040df907604441a7854100da0c7408f804a800f01b443b8879000d022e27e8130809720b4011882e801708ac07d40079126002c4488015002e0c740119555000e098c1b48b8d0b9e0cd43e38151146a26dcb528bb88017008c3ce9555063a251418a811f139a0da2004c31d002e01b4045804b15724cac00585b7025e188c0028009065e025c41687b903ae14a43b3828b2189002e05c804b106a02ac00b831d01162ae40978843000a002cae8804280f702ac11c404b80da4cac0458017063a1ad40848005017202ac9d3876f108a177c09a802f00f604cc0a381190c0a17fc0938239009619dc28e8fe6813305a4070409782560cb2045c017063a0b9c01dc06d0076188c002876b056e1ee492385b68077005c3ba831c8057008c2a68183057a2d7c5e088d31741005e03683850056001401d807b02aa) (ReplayFast.packedGroup 6 0x9c00785850f02024c94e93b300ca45cc0438bb90162071431189b680cb01b43c08975237a51f45d0404580da060c1bb85d9061e201c5dd8065008a02c428e80bf09ca17c45dc85110cde1224007404580da0ddc0558807140e28140a785d909ee160c04380bf12e625d428a9283127e46f45dc882b1052560c9c88e111eb21a8c355877b02ce0594378804507f90196036805f00de02c427b8583010e02fc4b9897512ee145407880f3250646f495a8bb90122030403f882b272203742164029850602f41bb802900c902f6036824880cb01b413c80850522060c03782bd160e02c42c1812e805301b413c808300ca0a44034806f0162022c32f80bf017a03cc8c58fbb0051049e0f481fb201d042627593fc80d71634035934481ef201c09f93b50f9a216a030c06d01aa1c24a9192c1036e515c03087db0b5e08340ba8215059503ae125819c81cb383486286450c4e05d2071c0eb04ca082a06fcef90039034e37684eb008e235c4d1859b25062042062c177045a020443740b1804601b42cc80b08173145444180d5048649a2058c06d01ed0286036891281031f44432870d0e26062a01dc9d5004d00c621a848507f608a40f0402d805a00c400b401f80da00344418027050600ec1a7801f25ee020200fc06d069e0a0c013800d110600ec04091cf005e051c3ea932b003e005c01280a302d6037c050401f80da0d3c0068283265601bc0138883007602048e7802f0222007c3a8874d2c9a08f40848125024e0a2c0588369160e184c1c9882c8163060c18b40a1828e1f5419480c5274e2ae410281cb0565020603683bf031a090200fc06d05364caa006c06d003e198c0068283004602841bb80810491028603f819b03de02c2040c0d501a6085410f401f80da020406a803b001a01fc05e81f30335003600f800d01031d5c38286ff043e020412c87fa810301b4138803b00fe02f40f380b8801b01b400f82830cc6098c91695d3042a003410f803b04ad007e03680d500764b6c018801f2376089c356807f0182038c0f080ab0102039409987430e9e06ac05f8685091e0282099c0ab03fe02f2032c06d0075012e10980648053574c00b4027805221f43e891ab1ca61bec9c387fd0e86009a014c04b10fa00a2025c04b050621f42c7859700da04cc01d8b2902d9012e06a8f6d0095049e0a680d7052e0b0c093836102390aae0368ce109fa140c290413b80da04ea153c06d0ab100e6230803905e107b60f681e503fe40e20f6d09b03da403a0c5c18b2b8506e63fd88010fa6062a002c0050371038600280e08233001408c4297800a0a5a066c0050199086e002821a837700140dd4251800a09420afc00502bd06660028198831f00140c742a3800a0aba14dc0050535034e00280d28543001416a4027800a009a11bc005046d052e002814a8527001417e4243800a090a148c0050dc90a2e002899c84f7001448d405b800a016a0fac00503e901d6002807484ef00147674275800a0bd2137c005084d09ae00292b684c700141694259800a0b3212bc00505bd091e00282c4843f001410f4241800a2bfa117c005045d08d60028256846700141504231800a47120dbc005036d08a6002941e844700141494221800a0f3210bc0051931083600293f2841700147cf4209800a40a2103c0051fd507c6002902683c7001486a41e1800a44420efc00520fd075e002910a83ab001472f41cf800a21320e4c005054d07060029116837f001484341b5800a3b920d5c0052251068e0028f4a833b0014816419b800a3fc20c4c0051fad061e0028e3282f30014731416d800a3e0a0a8c0052155053e0028e6e829b0014832413d800a444a09cc005210504d600290d8824f00148444121800a402a08ec0051f6d046e00290808217001478f4107800a3ce2082c0052035040600290d681df001478540eb800a3cd2071c00520b5035e002906c8183001479340bf800a446205ec005224102e600290308163001487040ab800a3b9a049c005225502460028f4c80ff0014845407d8b26199c493407b88ee269a039c00505c20b2408481332c0e09d2032c0050469018640d87d680b300141824053800a23ba027c00503bd012e002811a8087050c0ad4025800a02f2001c06d2656001484280e3000a42140308005004a42140018e691cd6191476480591dc607c47f64025800a013c891908500863fb40a680250e5e445407981f11dc500960028043017a3fb484280251e92000c0ed902b04da01f2021c005210a0184002804f2246421400180430e5e03ac88a86d508b6012a021c005210a000c02186d501c5010e002804300a609b4842804b000a000c03783e1030d010e002908501c600dc00182590c4e191433a80a3008600142c990851cd239ac03d404f800a42140018e691cd6013c815806500e6016412c82710e2a014c2c980370146010c03dc7f321b6517c0fd81ab11d63b8a039c00522360014032804f2056192c84280251e92000c039805300f603cc764911504f61cdc03ec06d22060f4c05f407b800a42140ff8ee280e7192c138845301ae3b24a354065800a013c81580bd029a023411982710441013e0029085009e076c7f6404f800a421402781e51dc5013e00280730c4e00940018e691cd6575438a878300ca11740da80fb008606c43fa81bf0216)))) (q (q (ReplayFast.packedGroup 6 0x46cc13e81830072146c14382a3015a100caac41ed84fa07b411882a7007107b605e834f04fa083c064803903da02644bb85b5016107b610785cd04fa0d3c04c80b129f6042c9b982a2813301bc177406d80da02620f4c06d06a5079e036865683c301b418841d780da09ca0e6c06d0489069603681a4828301b40a041cb80da0da20e3c06d068507160368336837b01b418d40b780da02da0dbc06d078d06ae03682bc834f01b4583419b80da0d220c6c06d0d2d05de03686c082eb01b4332416d80da149a0b5c06d2339059e0368a8c82cb01b4b27415d80da231a0a6c06d140d04ce0368a04825f01b4677412b80da33b2086c06d158d042e0368bb881f301b467840f180da33d2077c06d16550396036888c81c301b444740dd80da224206dc06d078103660368bbc819301b45c640c180da2eea05cc06d174102ae0368bc4815301b45bb409580da2bda047c06d0785022e03683be810f01b467e407f80da328203cc0e5050901c63e1877f0ba6201c6c7935280d7009c3db404982aa220c06a81c90f3e01e400680b9002e06f448f905c80833ea4a884039805201b41b485cf265616dc01e80390b2a01bc9d18b8d0082012428e86530cde003c19d806b0d8e01b4038406b80da16dc995806f0b2a4e8c5c695a306d2173c0968df7250e01ac363801d09ca19ac5dc404180da00e403f85b70b2a4cac03795a304f20a44086817100822eec0968df7036222aa020c06d0b6e4cac037836914aa021c4ba800f22d6455c91e92748073022c03685b71a7e0d9c4169497007a0da405884f700824c7413c8171038e00e40f0408b80da16dc0459213015602f2045c06d0162003c330803d06d213dc99585b7105a0d9c2108bb900824c7413c816f02e21454085813d2ca6075a043c06d00de16549d18b8d0af629544bb89632b4e4a7c13c8653009101fe036803906d2173c054808b001d0106036882d14aa25dc95a857b01620d9c98e81110cbe4df4220402980da0da499585b7007a56540148039008209e4047810d00fe02a45c680b125ee473c32f8583010e017c0888977263a4ad45dd844107f25422020c06d0052173c4418879001e025415e87c3073a2eec2ef8041189a194c33080490161010603684e509ee2ee405889b700de01043a38e0f05ad023e036803d0b6e4cac014803904f2043404740a980da00e499585b710ee02a2047c06d04f20da42e785b7001e0254448865d0d8e057400a8b8c811701b42db932b00de16541b4803d24264e8c5c68349011609e40868d10811701b42ca806f27460d245c680490ca61b1c038c4e501f21b7c5dc40498a3a095201cc06d06d24cac2db803d0bb202f4045808f001e2234055859500de147406095a327462e341a480391772139436380f90ca6036a01cc06d0a3a01c4024842900720b5a060c06d0b6e4cac037859506d2003c2c29595012a4e741bb8781022203048b98bb925de19ac534865302ba032404b40c192ea25dc479896305da1f9c0d4865303e902ae036800f06d216dc01e80b1039a25044bb896327162e3495e95950f0255ca047c06d01164cac2db803b011e02a4058408f80da02f404585b700760af4403859706d24cac01e85d9128202ac4ba91bd071a20ac3b9869d011e03045dc8ef9016612e4668801d137a06c41098012818301b4aca877b007a1aac351877326560da44a08973250616dc01d82bd100e1c9c06c8a07140a023c5dc84b91cee38444de86f10dde007c4c1896b11ce23648dd899312460a644cf81df237203846d880ee811f01b4995803d06d216dc01d80a9016213dc2f68515011e030469f86352b2a2e341988100818301b40cc836703ad02ae036837702e20a0c98e8d3f1775022e03680bd06d24cac2db803d04f2223c4498a8d011602ac19380b11742160c4be40ab80da00f45dc87d10bde157405e8369265616dc06e806d007a11b42ae80bd06d2176405584991286274406040ab80da17940b980ab17410376036846d0bb224f44b989c9034e126452a808707f202740b98bbb01625ae441388b700de1dcc07a8e0f0a8608cc095801c8183288c04840ab90c2145a054c06d177a01b401e806f25ee2e34193807f1772223c272866f0a3a0bac45788a103d9026e036953880ff01b443b953b00da00f4186888304f2022c43b818d00fd022e036808b09fa139c1938cf080ff01b43e685e9007a1764441827900fe11b43748cdb10b253bc2a789db177a058c4b0880f012101fe036807f1772060c678407f80da220c13c807f2b2a241c048c06d286501fe3e688771106165c77c87a30166334419381dd003a02c423f865f036201fc04d826b0d3a0a04146826904ba1b8415291ee80ff01b418683bf0426249412281c30dd640d445e9032807b01b419e8cec805301b4141802906d600f40d2406580da09e412286ed015100f6036828300520dac371402980da00a4242828300ca060c04882bd015602c403f80c1001e54243d091ff007a4f1c0e440c1810e25dc4b187c31cf102461418083012202ae0378290812301b424280b10b06021c4bb896300fe00547468bf3171a1dcc73a800e80ff00c4416406580da00a40428bbd0ab2003c5f9829119ea00c4022c06f016100a60368283017a0ddc0148045010a009c1a3404580da00a414180bd06ee17640c18045178a) (q (ReplayFast.packedGroup 6 0x7b409b800e80d7008c02b406580ba10d4032806a80e70ae40aa406b804608fc02d827d00720a8c0aa406580b609f41a78183036e05541d988510a2a0194028922b032a0a9c14189e1001e3be445f8321016a0b92032c00d009d0176014818303f5016e03c818300f201cc393823f004606340bb82a7001e016c43b81d280b701ac03c816300460a9c007813f075a0194095935900520554039805b00ea004411f834f0b2619ac289806f136e01f420d866d2b460174062801d0fea02ca03ac06b00f204fc0b183ad00ca008c09593590052016c0aa805102fa25440778327001d016e39380650002014411f802302ee063403c80730bde01ac058805b0cbe1d044d189a511f624fc8b591bd2b5e0d3c007859700ea149448b912f00220ddc0018209259e47ba03ac0b1004604ac0788175033e05c424a406580d601e40398727047e0a9c007818302aa0d3c011818d02ee0194014850f2abe0744011825100a201d400883770662041203ac50f2abe3be4115807481131e5c0f840218bc209fc010407981ae072c035823f02aa0a3c0e1807b015a01e407d407b851e143c28c81fb01a602c203ccdf900eb04840b98f0680e701ac0118073035600e401181cb1b7e27844bd8193012a05542e7920f016201bc2ca8727090a35cc28c81e914aa04540e24073847e023c03587270046058c09f83ad00e601d46df89e1117e060c0aa817b016a02ec014847722c2143ca3984db016201eca1f80cf0cea05dc32f903280eb008c04d40738046026c6df86eb13be25344d4818303c20d3c0aa94cd00520a9c00783270162016c023406b836e060c02a4067869e4de4909803f0c663afc0cb404981460552004c033069e002431993791d7e484c0cb4009869e539401980490ee6226c317930f1d7e0844037845108aa019c004869d01aa20e403580890149019e8ff9213034220c415080cc8013019c0ad85250ade00240a18303047101261a780330092484c20a901100f101261a794e500ea0a3414080d52022593429285410b2201bc228815300e6003c03580490552022687a81f7227101260b2804901b901d61a7803300ea01e6037829280eb00cc20b85ff046e0a0a039c7a104b901ae011810c80b702c415584f9016d0136011804c80b313ec8e4885710aa1b842ab855102f60e7c48a401b8702006a028c023017901260bf8050801b035402c805b0092220c3d1800d28b642dc10d80f324d1016e02480d500b21e8c441805b0bc20964a2d808d28c242da02dc88300b21e7c0c782190359016644180d50391015e04d81aa800f001c1008a7d03f23aea02ac0230191014e77c859719a20072027c2a7001d01360c18038806f060c0db402d83da003a015c1dd09b500a601180f8804b17840e74021902a073a00fc0f502a900160aa834f009a015400f802101da03cc03181cd000a00943a3954f00a6087411a40258eb206fc0d1956901d50016370875900ea55a4112800501c6076c12981068043016c00f8055009a0554012821d005a0d3c3a98263084603f40568029003a0774044814500ae455c007820f03f600842ca8e05025a37da010c141035202c427180208053048c0ab40258052009200fc155009a01540278025003e00a60fa8753006d007e0aa8055009e028c056834f009a03b4079806f030a02c400f800f041e19840148141027a00ac27181fa803f3be400f4029a9ca1d1c03780b1030a00943f0820f218a050402c806b04da0884014406b85060d14107814100de02c42c481850286018c144838b00d638840d587c31f0e367c0d3882d0b22025c098406b8376022c43c819100d501660a087470ca6016414480730336022c43c81a7039600e42e684f70d8e496a039c12322f20ab49854059959e09b425f404f82aa02b40168055069e0134112804f0ea61d1c131823d1df2003c107805901da01bc03c405982821d2cad18e0f03f601cc0cc882d042e02c2027c05b009a055402a802b044a028c056802d069e03cc0378063030a1d64058822300b2516c027800f041e19840fd81cb09d604f2027c0e701a2013a02cc7090dfe1c1417d8ef902460ac4072810f03b209aa027c11b04f604bc02c8208806f013c35980fc805b013402a802d006e07d402780250ea61acc36e405983fa07ac090404d82aa09f402680550006016c0798118809b09f402a8003009a02843fb810100b2013c1a792f719a2230a02cc7150daa016439581b503ca0672080c34f22ae579408040a1809a09f402a93c1001e083c06e80a1102a04740e787731b96188c0bf816d0716251c0568038823b083c2f080d7804600e2039c595069d013606b804d0fea0d3c031806f014606c40c88ef92baa01cc141404d809a0d3c080c1430361035e33c806f069d008608081270041015602a813502aa03f408e84a501ae1ab402781af0c8a1fdc8f7834f27465794ac4411d823a04d61a7805501ae1ab413e815501e601bc05884a9026a18848fd88a50c8619147d184dd027504d632f811b027a0a5427c80ad007901560aa80ed0d5a04740278055118606bc97b834e823b1ab40fa40d78e9a04d4356811d027207dc06b41358e9a04d43a686ad040e07f40c4413583de07cc09a412f83c6040421b81348237046c09c843703bd04360e3812b021a142409741fb8046042a0f6c1ed069e) (ReplayFast.packedGroup 6 0xeec6ad8e550c422b52039c05d004601fc00883770106001c0b4829d1016288c15b89c9030e24142eb816101f20e2c9e8404f805a484c09681bd009e000400191ad00ca1f44a7487a91a7a5884183404fad320192016c1cb005a484c0708c13009d01c6011806901e201c469f806480e3008c008806500df001c0068203032a0142034c02300d216440c180c080d3060c416804d00871044003805700d200d4037801d012e010a037c0570bba1044109802f002608bc02d84a3059d01a67078069003e00bc00e406b8c6600a2030c87900c10096012806a8067015c08140278066009a035c05700c5017602e8183034901a601b801e80c703fc0aa405b81f6055202cc0fd02a9009601281548037006c0aa4045808a055202bc0ad02a9015628d815480a7143c0aa40418196055201bc0c702a900d60318154806301a40aa402f81860552015c52d0061001e00381cc805310d420c4027886a1052012c5190161006e28980b0801710bc38b40078046006c05c802500a200a4011801b001602a406c8193012a001c0078781254a055402689cf1ae6258cab980b0800f00a400d8023001603640c98095006e001c0fd85ed047e1f54013801b004603640c980950052149400381fb0bda00dc11f80db01d100a601280230036002c054882d01b215ec028839901210096012801b000e01cc0fd40258046006c01c400b869e008c00d80d9000e07ec2f68037047e051c00587dd017205540268075247e143c23b82b90e4e02c4028850306de02fc0bc816705a201040a493a300d200aa005c01b004a20b40d5800b0abe165c00780230036036400381fb02aa013428793090dc20ae402888070caa4cf2005c0370046006c06c800703f6055402693a322f23344287802f024607740054025a57a00da00dc037069e051c00d924502aa006c0118183004a021c1a780290bda00dc11f87dd041e003c013c0270069006e0aa8023030603c401b8025010e1f741a78147005208fc107800f0b2e00ec0c091cf25ee334491f825f0222017c01780b10cbe378c095850f00363be402981dd1b522a1c2b280408037473c2cb801b2c0d01062f6808101d100d60a3840b0a4a473c97b8125057608ea012c023030600dc1a78147009e009401a94e901e215f4058923f02a900d64288183005b008c016402590a2060c0118025005b0044042836b0349009601b834f009e165c3ea83b310a2008c0c18147005217b40b1823f29d203c42ea8035001a014402a895300821dcc6ff80e70ea6198c3348747005a009450a4055900e17ac02c80478a2a0552020c037009e008c0c1834f028e53a407885d518ba14d201ac183069e013c01b885104fa00d402880e1229637fc4ed8773237a4bec0d2403582aa013c01b834f0f46039c32982e30046060ca7480f10b2e00a415c86df006a04aa014c007030600a201ac6f9016100b606d8896804b170423e811e800f0554016804d005a001c13e84f10dda00dc1a7802500a2011c0a3806f0b2a35cc97b8159128a003c0888a48804b00b41a784b7000e08fc0208785013e00d413e818309e200dc40a827504a209fc00a80ad004a05ac00787b91dda1c8c17c807b0cba2a3a020c00704fa00b427886ed00aa0104023c0b1049a011a02ac04d005900d6016800704fa13c437684b7047e1c8401a80b1009a010628c80ad1176070201ac00704fa00b40c181ab096e08fc3908023029a04cc27885cf0dda3a5c20f94fb02120934b1f89730f961f2494191c91b3a36ac238824f04ce1cfc32c8983132600d407090a8806b2084358402d80460364003827d006e08fc1a78147247e063401a80b0800f008c003802d01b20a9c020800e805b001c3938023005a010601d834e800f01ac02b85cf000e02c4a7d897323924a0c275841f096e1bcc2628d9d250202ec2d181410082146c02a4057800e02c4011808701b2058c153800f001a01440ca88070506044c02d815f0255001e02b800700a20034032c00f054e072a02bc0230326060c04a82ff00990156127825b04c242748228725201d001e0118057104200dc003894500aa0654141807101ca008c03b812b08da06f403240718cde27ba032c8070bb620842f3800f01ca42e40a789db12c205a40d2405b806e4af41a74055900e1bcc0c184b9028235cc1a74007806e008c03580550cde016c2c0857b01de06540a3806f22e2039c1418301000d016e3378593100e1bcc01b8c1f0ee6016c42b92d10752017601180b880b7176c4ed916b237a14d40b8831e80ab1bcc410800f01ca15fc3bf87c3217201c44ee869d12c64dc4aa8403782aa00dc02a81c3004601e402d807d001e07b401b80550f8e01e42e7806500ba0d3ca1b81ab0aea58fc0a08099016101f6032803700f2173c02a805d069e08fc01d808f286e06ac3e6898d2c7e050405882eb08d202b40444079839600de0b1803700ca0d3c011818300ba0eb405d813f02f623044f1807900fa021a03cc6f32cc1019602d827c80bb016c13e8065016201e402e834f011a0a9c045800e811b0d3c2ca823f004601540e1808f286e3a0404580e502aa0ae401c408b88520bac0aa407980ca02c403c86bb01ae0c8c027407980b601d4014406580ca01ac1a7805b004601e406c825f00fb00ec027407980ca01ac02d8075804609f40c1815503f6))) (q (ReplayFast.packedGroup 5 0xa0c05780a7006a037a005c00503960a9c0078023001a00f40048051069e001c393801101f211dc029800b266a44d426c819501c21c442b8818b05050046011800d007a004402b801e8023107c276800503960a9c0078023001a00f4001857d001201441a7800700be00d4018865f087e24b44978ce922d646f4043829f0fa20a0c77c801d014e016c00881170ee64bec02e40119df2007402581b30f1e1e0c1098284800b008c006803d001201441a780030baa001c0c1800501560c3c4038283002209f4070920f12ea25dc8b591bd256a485c00780570b2e091c00f805b0372017c02986532576042a008c023001a00f402a805700b500161a7800900a2060c011800d007a000c008827d00ea00ec02a84eb001e016c5248171000a02fa008c0030baa008c9078977256a015c00f805b00be014c87e810a801b1214026800900a20d3c00180070046072c153800f001a021c101827d0936202c02e400d869e072c153800f0b2e058c00183fb090a15f400480510baa14b42918023100e4fc424d828304fa057400681470faa473c9d181bd0222017c01381d503c64a640ef857712b207f420e89330879003640388510bd601fc0f3922b276a276c20f896101f211ac02380f6801300840e5801700460084008812b0026021c1a78007054e003c006827d00124bdc00c807f0082458c07c4009802e008c010801102560a9c007800d04fa13e4001805f0012197c1b28dd70ee604440b8816f005600141374019802e008c010801102560a9c007800d04fa13e400183fb0026021c1a785d525ee007c03f81e7013a1f3424b8b20802f008c01080110256004c043834f0006001c0e582a7001e0114006827d002e03e41ad805c802f010400d805880230d3c00a827f0046004c0108087069e000c2ea852d0a46015c008805d002e09f40b4880f2042015c2f0827f006612cc270805308d6006407c402180260d3c00185d50a5a148c01185e503060134055827f0bc2015c02e806d002e203c008827d002a483c4b9891508d612cc40e806a802b0114012401184fe015c00b801100aa18cc01f806300520112009c34f000e018413e8015001e00b4026827f004209d402b8013002e091c318817f03ae007c02d80450cf60d8432d8efd04ed00b60328015800e0d3c9c1887714d5004602a803280070d3c011806901e201c4016804f0022000c00a8bf300fe010c3cc800f066a017415b836b053a0542021c59100424fd4033814a800700b402780010b22010a000c023002201441bb8001000601cc00782d1252e1e0404940738046004402883770002000c8d6812b010609f400387d100e6) (q (ReplayFast.packedGroup 3 0xc0048051069e0014141800b030601bc0ca8015000100160078003069e011400280070019003e00782a70017000c1a78023002a00e2003c007005e012400f4005828a00d48ab4003800615f40048051069e001c0118005016a00bc02080370016003c00880f9001a0a0c14f893100de254c2d1827d25060e6a008c00b001e001c0028037008200bc0048051069e000c2ea80230306042ca7d897522d60a7c141800d9df20074094803102ad002e0038005008202d400480510006175401182a70396042ca7d897312ea4a0c8b591bd0c16527a002c023000a003401e834f03960a9c007800b04fa01bc02a805b00b2) (ReplayFast.packedGroup 0 0x1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40122 : (runProg 6 (evenMask 217) (s40122,get4 s40122 0) p40122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6369 := (m.poolC false [18, 30] [40] 0 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 54] [40] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h22 h64 h78 h79 h81 h88 h92 h93 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u84 := (R u20 Z989 20)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40122 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3103 u92 92),(R Z7485 u64 64),(R u1 Z5 1)⟩,⟨(R u20 Z1009 20),(R Z4208 u79 79),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1754,(R (R Z5306 u79 79) u112 112),Z1754,Z1754⟩,⟨(R u113 Z2509 113),(R Z6412 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3299,(R Z7654 u88 88),(R u1 Z200 1)⟩,⟨(R Z1195 u88 88),Z4732,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1936 109),(R Z5633 u112 112),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2687 49),(R Z6626 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z406,Z3578,Z7770,Z406⟩,⟨Z1353,(R (R Z4932 u79 79) u112 112),Z1353,Z1353⟩,⟨Z2065,Z5786,Z2065,Z2065⟩,⟨Z2818,Z6935,Z2818,Z2818⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z3767,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1563,(R (R Z5242 u79 79) u112 112),Z1563,Z1563⟩,⟨(R u43 Z2246 43),Z6052,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2959,Z7263,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3158,(R Z7526 u92 92),(R u1 Z40 1)⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z4252 u79 79),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R u43 Z1792 43),(R Z5473 u22 22),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2549 113),(R Z6472 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3328,(R Z7680 u88 88),(R Z270 u22 22)⟩,⟨Z1261,(R Z4777 u79 79),Z1261,Z1261⟩,⟨Z1976,(R Z5667 u112 112),Z1976,Z1976⟩,⟨Z2737,Z6725,Z2737,Z2737⟩⟩,⟨⟨Z483,Z3620,(R Z7790 u64 64),Z483⟩,⟨Z1398,Z4999,Z1398,Z1398⟩,⟨(R Z2100 u112 112),(R Z5828 u112 112),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2837,Z7004,Z2837,Z2837⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3825,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1583,(R (R Z5258 u79 79) u93 93),Z1583,Z1583⟩,⟨(R u45 Z2307 45),Z6152,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2984,Z7403,Z2984,Z2984⟩⟩⟩,⟨⟨⟨Z87,Z3202,(R Z7569 u88 88),Z87⟩,⟨Z1149,Z4484,Z1149,Z1149⟩,⟨Z1863,Z5529,Z1863,Z1863⟩,⟨(R u113 Z2603 113),Z6528,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z325,Z3467,Z7703,Z325⟩,⟨Z1308,(R (R Z4854 u93 93) u112 112),Z1308,Z1308⟩,⟨Z2017,(R Z5716 u93 93),Z2017,Z2017⟩,⟨Z2771,(R Z6796 u92 92),Z2771,Z2771⟩⟩,⟨⟨(R u43 Z532 43),Z3674,Z7846,(R u43 Z532 43)⟩,⟨Z1426,(R (R Z5208 u22 22) u79 79),Z1426,Z1426⟩,⟨Z2204,(R Z5856 u112 112),Z2204,Z2204⟩,⟨(R Z2866 u64 64),(R Z7113 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z936,Z3862,Z936,Z936⟩,⟨(R (R Z1622 u79 79) u93 93),(R Z5274 u79 79),(R (R Z1622 u79 79) u93 93),(R (R Z1622 u79 79) u93 93)⟩,⟨(R u109 Z2325 109),(R Z6304 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3002 43),(R (R Z7433 u64 64) u88 88),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3241,Z7630,(R u20 Z151 20)⟩,⟨Z1165,Z4628,Z1165,Z1165⟩,⟨Z1885,(R Z5578 u112 112),Z1885,Z1885⟩,⟨(R u20 Z2648 20),Z6577,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R u16 Z361 16),Z3546,(R (R Z7740 u64 64) u92 92),(R u16 Z361 16)⟩,⟨Z1324,(R Z4889 u112 112),Z1324,Z1324⟩,⟨Z2049,Z5753,Z2049,Z2049⟩,⟨Z2787,Z6851,Z2787,Z2787⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3718,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1492,(R Z5226 u79 79),Z1492,Z1492⟩,⟨(R u107 Z2229 107),Z5980,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2893,(R (R Z7228 u88 88) u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u20 Z993 20),Z3885,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z5290 u79 79),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u109 Z2363 109),(R Z6348 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3052,(R Z7450 u92 92),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 Z3113 45),(R (R Z7502 u88 88) u92 92),(R u65 Z19 65)⟩,⟨Z1057,(R Z4216 u79 79),Z1057,Z1057⟩,⟨Z1770,(R Z5310 u79 79),Z1770,Z1770⟩,⟨(R u113 Z2515 113),Z6436,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3308,(R Z7658 u88 88),(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),Z4741,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1949,(R Z5644 u112 112),Z1949,Z1949⟩,⟨(R u113 Z2708 113),Z6657,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3593,(R Z7775 u64 64),(R u65 Z440 65)⟩,⟨(R Z1357 u92 92),(R Z4936 u79 79),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2069,(R Z5797 u112 112),Z2069,Z2069⟩,⟨Z2822,Z6951,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z785 16),Z3774,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z5246 u79 79),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u43 Z2250 43),(R Z6064 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2963,(R Z7271 u64 64),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3181 u64 64),Z7534,(R u1 Z44 1)⟩,⟨Z1129,(R (R Z4352 u22 22) u112 112),Z1129,Z1129⟩,⟨(R u107 Z1815 107),(R (R Z5483 u22 22) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),(R Z6484 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z285,Z3380,(R (R Z7686 u64 64) u88 88),Z285⟩,⟨Z1278,(R Z4781 u79 79),Z1278,Z1278⟩,⟨Z1988,(R Z5682 u112 112),Z1988,Z1988⟩,⟨Z2748,(R Z6754 u92 92),Z2748,Z2748⟩⟩,⟨⟨Z499,Z3639,(R Z7795 u64 64),Z499⟩,⟨(R Z1409 u92 92),Z5015,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5832,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2841,Z7017,Z2841,Z2841⟩⟩,⟨⟨Z883,Z3829,Z883,Z883⟩,⟨Z1587,(R (R Z5262 u79 79) u93 93),Z1587,Z1587⟩,⟨(R u45 Z2312 45),Z6176,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2988,(R Z7410 u64 64),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3207,(R Z7578 u92 92),(R u1 Z101 1)⟩,⟨Z1153,(R Z4516 u93 93),Z1153,Z1153⟩,⟨Z1869,(R (R Z5537 u93 93) u112 112),Z1869,Z1869⟩,⟨(R u113 Z2613 113),(R Z6538 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z333,Z3501,(R Z7711 u64 64),Z333⟩,⟨Z1312,(R Z4863 u112 112),Z1312,Z1312⟩,⟨Z2028,(R (R Z5727 u93 93) u112 112),Z2028,Z2028⟩,⟨Z2775,Z6812,Z2775,Z2775⟩⟩,⟨⟨(R u107 Z554 107),Z3682,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u20 Z1431 20),(R (R Z5212 u22 22) u79 79),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u43 Z2212 43),Z5862,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2872,Z7141,Z2872,Z2872⟩⟩,⟨⟨Z962,Z3873,Z962,Z962⟩,⟨Z1626,(R Z5278 u79 79),Z1626,Z1626⟩,⟨(R u45 Z2330 45),(R Z6312 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3011 43),Z7437,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨Z178,Z3252,(R Z7641 u88 88),Z178⟩,⟨Z1172,(R Z4673 u112 112),Z1172,Z1172⟩,⟨Z1889,(R Z5593 u112 112),Z1889,Z1889⟩,⟨Z2665,Z6586,Z2665,Z2665⟩⟩,⟨⟨(R u16 Z370 16),Z3553,(R Z7746 u92 92),(R u16 Z370 16)⟩,⟨Z1328,(R Z4897 u112 112),Z1328,Z1328⟩,⟨Z2053,Z5757,Z2053,Z2053⟩,⟨Z2795,Z6857,Z2795,Z2795⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z3733,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1523,(R (R Z5230 u79 79) u112 112),Z1523,Z1523⟩,⟨(R u107 Z2234 107),Z5996,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2924 113),(R Z7238 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u20 Z997 20),Z4012,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5294 u79 79),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6364 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3075 u64 64),Z7454,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 Z3124 45),(R Z7507 u88 88),(R u65 Z24 65)⟩,⟨(R Z1067 u22 22),(R Z4232 u79 79),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1775,(R (R Z5426 u22 22) u112 112),Z1775,Z1775⟩,⟨Z2522,(R (R Z6454 u88 88) u92 92),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z231 65),(R Z3315 u112 112),(R Z7663 u88 88),(R u65 Z231 65)⟩,⟨Z1210,(R (R Z4769 u22 22) u79 79),Z1210,Z1210⟩,⟨Z1959,Z5648,Z1959,Z1959⟩,⟨(R u113 Z2718 113),(R Z6688 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z459,Z3602,(R Z7781 u64 64),Z459⟩,⟨Z1362,Z4967,Z1362,Z1362⟩,⟨Z2081,Z5806,Z2081,Z2081⟩,⟨Z2829,(R Z6982 u92 92),Z2829,Z2829⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z3811,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1575,(R Z5250 u79 79),Z1575,Z1575⟩,⟨(R u107 Z2272 107),Z6092,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2971,Z7285,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3185,(R Z7538 u64 64),(R u65 Z64 65)⟩,⟨Z1140,Z4448,Z1140,Z1140⟩,⟨(R u107 Z1828 107),(R (R Z5500 u22 22) u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),(R Z6496 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3452,(R Z7694 u92 92),(R Z295 u78 78)⟩,⟨Z1290,(R Z4805 u22 22),Z1290,Z1290⟩,⟨Z1993,(R Z5698 u112 112),Z1993,Z1993⟩,⟨(R Z2759 u22 22),Z6782,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R Z506 u78 78),Z3654,Z7815,(R Z506 u78 78)⟩,⟨(R u20 Z1415 20),(R Z5037 u112 112),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2176,(R Z5844 u112 112),Z2176,Z2176⟩,⟨Z2852,Z7051,Z2852,Z2852⟩⟩,⟨⟨Z926,Z3845,Z926,Z926⟩,⟨Z1591,(R (R Z5266 u79 79) u93 93),Z1591,Z1591⟩,⟨(R u109 Z2316 109),Z6192,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2992,(R Z7422 u64 64),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3211,(R Z7589 u92 92),(R u65 Z118 65)⟩,⟨Z1157,(R Z4572 u112 112),Z1157,Z1157⟩,⟨Z1876,(R Z5541 u93 93),Z1876,Z1876⟩,⟨Z2626,(R Z6552 u92 92),Z2626,Z2626⟩⟩,⟨⟨(R Z348 u79 79),Z3519,(R Z7732 u64 64),(R Z348 u79 79)⟩,⟨Z1316,Z4869,Z1316,Z1316⟩,⟨Z2035,(R (R Z5738 u93 93) u112 112),Z2035,Z2035⟩,⟨Z2779,(R Z6824 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u16 Z577 16),Z3688,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1471,(R (R Z5218 u22 22) u79 79),Z1471,Z1471⟩,⟨(R u43 Z2217 43),(R Z5866 u112 112),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2880,(R Z7171 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z3877,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u16 Z1631 16),(R Z5282 u79 79),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 Z2334 45),Z6324,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3031 107),Z7441,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3261,(R (R Z7646 u88 88) u92 92),(R Z188 u84 84)⟩,⟨Z1187,Z4688,Z1187,Z1187⟩,⟨(R u45 Z1904 45),(R (R Z5603 u93 93) u112 112),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2675,(R Z6600 u64 64),Z2675,Z2675⟩⟩,⟨⟨Z386,Z3563,(R Z7754 u92 92),Z386⟩,⟨Z1339,(R Z4924 u79 79),Z1339,Z1339⟩,⟨Z2057,(R Z5769 u112 112),Z2057,Z2057⟩,⟨Z2804,Z6871,Z2804,Z2804⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z3756,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u14 Z1531 14),(R Z5234 u79 79),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u107 Z2238 107),Z6020,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2942,(R Z7247 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u20 Z1001 20),Z4044,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5298 u79 79) u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u16 Z2453 16),Z6380,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3080,(R Z7460 u64 64),Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u109 Z3139 109),(R Z7521 u64 64),(R u65 Z30 65)⟩,⟨(R (R Z1089 u81 81) u93 93),(R Z4237 u79 79),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1781,(R (R Z5449 u22 22) u112 112),Z1781,Z1781⟩,⟨(R u49 Z2529 49),(R Z6460 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3322,(R Z7668 u88 88),(R u65 Z239 65)⟩,⟨(R Z1225 u22 22),(R (R Z4773 u79 79) u93 93),(R Z1225 u22 22),(R Z1225 u22 22)⟩,⟨Z1967,(R Z5659 u93 93),Z1967,Z1967⟩,⟨(R u113 Z2726 113),Z6704,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z475,Z3615,(R Z7786 u64 64),Z475⟩,⟨Z1382,Z4977,Z1382,Z1382⟩,⟨Z2088,(R Z5810 u112 112),Z2088,Z2088⟩,⟨Z2833,(R Z6999 u92 92),Z2833,Z2833⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z3818,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1579,(R Z5254 u79 79),Z1579,Z1579⟩,⟨(R Z2294 u112 112),(R Z6122 u88 88),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z2978,(R Z7399 u88 88),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3195,Z7552,(R u65 Z68 65)⟩,⟨(R Z1144 u88 88),Z4460,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1858,(R Z5516 u112 112),Z1858,Z1858⟩,⟨(R u49 Z2576 49),Z6508,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z309,Z3462,Z7699,Z309⟩,⟨(R Z1304 u81 81),Z4830,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1999,Z5707,Z1999,Z1999⟩,⟨Z2764,Z6787,Z2764,Z2764⟩⟩,⟨⟨Z512,Z3665,(R Z7836 u64 64),Z512⟩,⟨Z1420,(R Z5047 u112 112),Z1420,Z1420⟩,⟨Z2200,Z5850,Z2200,Z2200⟩,⟨(R Z2861 u64 64),Z7086,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z3858,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1607,(R Z5270 u79 79),Z1607,Z1607⟩,⟨(R u109 Z2321 109),Z6216,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2996,(R Z7426 u88 88),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3236 u64 64),Z7602,(R u65 Z128 65)⟩,⟨Z1161,(R Z4604 u112 112),Z1161,Z1161⟩,⟨Z1880,(R Z5561 u112 112),Z1880,Z1880⟩,⟨Z2640,(R Z6564 u92 92),Z2640,Z2640⟩⟩,⟨⟨Z353,Z3525,(R Z7736 u92 92),Z353⟩,⟨Z1320,(R Z4878 u112 112),Z1320,Z1320⟩,⟨Z2044,(R (R Z5746 u93 93) u112 112),Z2044,Z2044⟩,⟨Z2783,(R Z6842 u92 92),Z2783,Z2783⟩⟩,⟨⟨(R Z613 u80 80),Z3712,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1488,(R Z5222 u79 79),Z1488,Z1488⟩,⟨(R u43 Z2225 43),Z5956,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2889 u88 88),Z7194,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z988 u81 81),Z3881,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u16 Z1639 16),(R Z5286 u79 79),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6340,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u107 Z3041 107),(R Z7445 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3292,(R (R Z7650 u88 88) u92 92),(R Z192 u84 84)⟩,⟨Z1191,(R Z4704 u112 112),Z1191,Z1191⟩,⟨(R u109 Z1924 109),(R Z5620 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2679 u84 84),Z6613,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z402 u88 88),Z3570,(R (R Z7762 u64 64) u92 92),(R Z402 u88 88)⟩,⟨Z1343,(R Z4928 u79 79),Z1343,Z1343⟩,⟨Z2061,(R Z5780 u112 112),Z2061,Z2061⟩,⟨Z2813,(R Z6889 u88 88),Z2813,Z2813⟩⟩,⟨⟨(R u16 Z732 16),Z3761,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1541 u22 22),(R Z5238 u79 79),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨Z2242,Z6032,Z2242,Z2242⟩,⟨Z2952,(R Z7255 u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u20 Z1005 20),(R Z4200 u79 79),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1731,(R Z5302 u79 79),Z1731,Z1731⟩,⟨(R u49 Z2505 49),Z6396,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3099,Z7477,Z3099,Z3099⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3104 u92 92),(R Z7488 u64 64),(R u1 Z8 1)⟩,⟨(R u20 Z1014 20),(R (R Z4212 u79 79) u93 93),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1756,(R Z5307 u79 79),Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z6420,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3301,(R Z7655 u88 88),(R u1 Z201 1)⟩,⟨(R Z1196 u88 88),(R Z4734 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1939,(R Z5638 u112 112),Z1939,Z1939⟩,⟨(R u49 Z2688 49),(R Z6628 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3579,Z7772,(R u1 Z414 1)⟩,⟨(R Z1354 u92 92),(R Z4933 u79 79),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2066,Z5789,Z2066,Z2066⟩,⟨Z2819,Z6941,Z2819,Z2819⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z3769,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z5243 u79 79),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u43 Z2247 43),(R Z6054 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2960,(R Z7264 u64 64),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3176,(R Z7529 u92 92),(R u1 Z41 1)⟩,⟨Z1126,(R Z4340 u22 22),Z1126,Z1126⟩,⟨(R u43 Z1801 43),(R (R Z5476 u22 22) u112 112),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2550 113),(R Z6476 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z276,Z3337,(R (R Z7681 u64 64) u88 88),Z276⟩,⟨Z1266,(R Z4778 u79 79),Z1266,Z1266⟩,⟨Z1981,Z5669,Z1981,Z1981⟩,⟨Z2742,(R Z6736 u88 88),Z2742,Z2742⟩⟩,⟨⟨Z488,Z3632,Z7791,Z488⟩,⟨Z1400,Z5001,Z1400,Z1400⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5829 u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2838,Z7005,Z2838,Z2838⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3826,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1584,(R (R Z5259 u79 79) u93 93),Z1584,Z1584⟩,⟨(R u45 Z2309 45),Z6156,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2985,Z7405,Z2985,Z2985⟩⟩⟩,⟨⟨⟨Z88,Z3203,(R Z7570 u88 88),Z88⟩,⟨Z1150,(R Z4493 u112 112),Z1150,Z1150⟩,⟨Z1864,Z5530,Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R Z6530 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z329,Z3488,(R Z7704 u64 64),Z329⟩,⟨Z1309,(R Z4855 u93 93),Z1309,Z1309⟩,⟨Z2018,(R Z5718 u93 93),Z2018,Z2018⟩,⟨Z2772,Z6797,Z2772,Z2772⟩⟩,⟨⟨(R u107 Z542 107),Z3675,(R Z7847 u64 64),(R u107 Z542 107)⟩,⟨(R u20 Z1427 20),(R (R Z5209 u22 22) u79 79),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2205,Z5857,Z2205,Z2205⟩,⟨Z2867,(R Z7115 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u20 Z941 20),Z3863,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1623 u79 79),(R Z5275 u79 79),(R Z1623 u79 79),(R Z1623 u79 79)⟩,⟨(R u109 Z2326 109),Z6306,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3005 43),(R Z7434 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨Z172,Z3244,(R (R Z7633 u88 88) u92 92),Z172⟩,⟨Z1166,(R Z4632 u112 112),Z1166,Z1166⟩,⟨Z1886,(R Z5579 u112 112),Z1886,Z1886⟩,⟨Z2659,Z6578,Z2659,Z2659⟩⟩,⟨⟨(R u16 Z364 16),Z3548,(R Z7741 u92 92),(R u16 Z364 16)⟩,⟨Z1325,(R Z4894 u112 112),Z1325,Z1325⟩,⟨Z2050,Z5754,Z2050,Z2050⟩,⟨Z2790,Z6852,Z2790,Z2790⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z3719,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1519,(R Z5227 u79 79),Z1519,Z1519⟩,⟨(R u107 Z2230 107),(R Z5984 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2902 49),(R Z7230 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u20 Z994 20),Z3886,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R Z1673 u88 88) u92 92),(R Z5291 u79 79),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6352,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3067,(R Z7451 u92 92),Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 Z3115 45),(R Z7503 u88 88),(R u65 Z20 65)⟩,⟨(R Z1063 u22 22),(R Z4220 u79 79),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1771,(R Z5311 u79 79),Z1771,Z1771⟩,⟨(R u113 Z2516 113),Z6440,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3311 u112 112),(R (R Z7659 u64 64) u88 88),(R u65 Z225 65)⟩,⟨(R u20 Z1206 20),(R Z4746 u112 112),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1953,(R Z5645 u112 112),Z1953,Z1953⟩,⟨(R u113 Z2712 113),Z6676,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3595,Z7776,(R u65 Z446 65)⟩,⟨(R Z1359 u92 92),(R Z4953 u22 22),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2076,Z5798,Z2076,Z2076⟩,⟨Z2823,(R Z6973 u88 88),Z2823,Z2823⟩⟩,⟨⟨(R u16 Z786 16),Z3787,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1572,(R (R Z5247 u79 79) u93 93),Z1572,Z1572⟩,⟨(R u43 Z2252 43),Z6070,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2965,Z7278,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3182 u64 64),Z7535,(R u1 Z45 1)⟩,⟨Z1130,(R Z4356 u22 22),Z1130,Z1130⟩,⟨(R u107 Z1818 107),(R (R Z5489 u22 22) u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),(R Z6488 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z286,Z3388,(R Z7688 u92 92),Z286⟩,⟨Z1279,(R Z4782 u79 79),Z1279,Z1279⟩,⟨Z1990,Z5685,Z1990,Z1990⟩,⟨Z2751,Z6758,Z2751,Z2751⟩⟩,⟨⟨Z500,Z3651,(R Z7796 u64 64),Z500⟩,⟨(R Z1410 u92 92),(R Z5016 u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5835,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2844,Z7022,Z2844,Z2844⟩⟩,⟨⟨(R u20 Z897 20),Z3830,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1588,(R (R (R Z5263 u79 79) u93 93) u112 112),Z1588,Z1588⟩,⟨(R u109 Z2313 109),Z6180,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2989,Z7412,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3208,Z7579,(R u65 Z115 65)⟩,⟨Z1154,(R (R Z4536 u93 93) u112 112),Z1154,Z1154⟩,⟨Z1873,(R Z5538 u93 93),Z1873,Z1873⟩,⟨(R u113 Z2614 113),(R Z6540 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z336,Z3510,Z7721,Z336⟩,⟨Z1313,Z4864,Z1313,Z1313⟩,⟨Z2029,(R (R Z5733 u93 93) u112 112),Z2029,Z2029⟩,⟨Z2776,(R (R Z6819 u88 88) u92 92),Z2776,Z2776⟩⟩,⟨⟨(R u107 Z558 107),Z3683,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u20 Z1433 20),(R (R Z5213 u22 22) u79 79),(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨(R u43 Z2213 43),(R Z5863 u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2874,Z7142,Z2874,Z2874⟩⟩,⟨⟨Z979,Z3874,Z979,Z979⟩,⟨Z1627,(R Z5279 u79 79),Z1627,Z1627⟩,⟨(R u45 Z2331 45),Z6316,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 Z3016 43),Z7438,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨Z180,Z3255,(R (R Z7642 u64 64) u88 88),Z180⟩,⟨Z1173,(R Z4675 u112 112),Z1173,Z1173⟩,⟨Z1890,Z5597,Z1890,Z1890⟩,⟨Z2666,Z6588,Z2666,Z2666⟩⟩,⟨⟨(R u16 Z373 16),Z3557,(R (R Z7747 u64 64) u92 92),(R u16 Z373 16)⟩,⟨Z1330,Z4900,Z1330,Z1330⟩,⟨Z2054,Z5761,Z2054,Z2054⟩,⟨Z2796,Z6863,Z2796,Z2796⟩⟩,⟨⟨(R u45 Z634 45),Z3735,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u14 Z1525 14),(R Z5231 u79 79),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u107 Z2235 107),Z6000,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2928 113),Z7239,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u20 Z998 20),(R Z4029 u112 112),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R Z5295 u79 79),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6368,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3076,Z7456,Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 Z3125 45),(R (R Z7511 u64 64) u88 88),(R u65 Z25 65)⟩,⟨Z1071,(R (R Z4233 u79 79) u112 112),Z1071,Z1071⟩,⟨Z1778,(R Z5435 u22 22),Z1778,Z1778⟩,⟨(R u49 Z2523 49),(R (R Z6455 u88 88) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3316 u112 112),(R Z7664 u88 88),(R u65 Z232 65)⟩,⟨Z1211,(R Z4770 u79 79),Z1211,Z1211⟩,⟨Z1962,(R Z5653 u93 93),Z1962,Z1962⟩,⟨(R u113 Z2719 113),Z6692,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z466 14),Z3604,Z7782,(R u14 Z466 14)⟩,⟨Z1364,(R Z4968 u93 93),Z1364,Z1364⟩,⟨Z2082,(R Z5807 u112 112),Z2082,Z2082⟩,⟨Z2830,Z6990,Z2830,Z2830⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z3813,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1576,(R Z5251 u79 79),Z1576,Z1576⟩,⟨(R u107 Z2276 107),Z6096,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2973,(R Z7286 u64 64),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3188,Z7541,(R u65 Z65 65)⟩,⟨Z1141,(R Z4449 u112 112),Z1141,Z1141⟩,⟨Z1833,(R (R Z5501 u22 22) u112 112),Z1833,Z1833⟩,⟨(R u113 Z2558 113),Z6497,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3456,(R Z7695 u92 92),(R Z298 u78 78)⟩,⟨Z1296,(R (R Z4808 u22 22) u112 112),Z1296,Z1296⟩,⟨Z1994,(R Z5699 u112 112),Z1994,Z1994⟩,⟨(R Z2760 u22 22),(R Z6783 u92 92),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R Z508 u78 78),Z3656,Z7818,(R Z508 u78 78)⟩,⟨Z1416,(R Z5042 u112 112),Z1416,Z1416⟩,⟨Z2177,(R Z5845 u112 112),Z2177,Z2177⟩,⟨Z2853,Z7071,Z2853,Z2853⟩⟩,⟨⟨Z927,Z3847,Z927,Z927⟩,⟨Z1592,(R (R Z5267 u79 79) u93 93),Z1592,Z1592⟩,⟨(R u109 Z2317 109),(R Z6196 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2993,(R Z7423 u88 88),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3232 u64 64),(R Z7595 u92 92),(R u65 Z125 65)⟩,⟨Z1158,Z4580,Z1158,Z1158⟩,⟨Z1877,(R Z5546 u112 112),Z1877,Z1877⟩,⟨Z2628,(R Z6556 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R Z350 u79 79),Z3521,(R Z7733 u92 92),(R Z350 u79 79)⟩,⟨Z1317,(R Z4871 u112 112),Z1317,Z1317⟩,⟨Z2038,(R (R Z5743 u93 93) u112 112),Z2038,Z2038⟩,⟨Z2780,(R (R Z6828 u64 64) u88 88),Z2780,Z2780⟩⟩,⟨⟨Z593,Z3707,Z593,Z593⟩,⟨Z1477,(R (R Z5219 u22 22) u79 79),Z1477,Z1477⟩,⟨(R u43 Z2218 43),(R Z5867 u112 112),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2883,Z7191,Z2883,Z2883⟩⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z3878,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u16 Z1633 16),(R Z5283 u79 79),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u45 Z2335 45),Z6328,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3033 107),Z7442,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z189,Z3262,(R (R Z7647 u88 88) u92 92),Z189⟩,⟨Z1188,Z4692,Z1188,Z1188⟩,⟨(R u45 Z1905 45),(R Z5606 u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2676 u84 84),Z6604,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z392,Z3564,(R Z7757 u92 92),Z392⟩,⟨Z1340,(R Z4925 u79 79),Z1340,Z1340⟩,⟨Z2058,Z5770,Z2058,Z2058⟩,⟨Z2807,Z6872,Z2807,Z2807⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z3758,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1532,(R Z5235 u79 79),Z1532,Z1532⟩,⟨(R u107 Z2239 107),Z6024,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2946,(R Z7248 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4056 u79 79),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5299 u79 79),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2456 u64 64),Z6384,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3083,Z7466,Z3083,Z3083⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u109 Z3143 109),(R Z7522 u92 92),(R u65 Z32 65)⟩,⟨(R (R Z1090 u81 81) u93 93),(R Z4240 u79 79),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1782,(R Z5451 u22 22),Z1782,Z1782⟩,⟨(R u49 Z2530 49),(R Z6464 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3324,(R Z7673 u88 88),Z244⟩,⟨Z1254,(R Z4774 u79 79),Z1254,Z1254⟩,⟨Z1969,(R Z5660 u93 93),Z1969,Z1969⟩,⟨Z2731,(R Z6712 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u14 Z476 14),Z3616,Z7787,(R u14 Z476 14)⟩,⟨Z1383,(R Z4986 u112 112),Z1383,Z1383⟩,⟨Z2091,(R Z5818 u112 112),Z2091,Z2091⟩,⟨Z2834,(R (R Z7000 u64 64) u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z795 16),Z3820,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1580,(R Z5255 u79 79),Z1580,Z1580⟩,⟨(R u45 Z2299 45),(R Z6124 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2979,Z7400,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3197,(R Z7556 u64 64),(R u65 Z69 65)⟩,⟨(R Z1145 u88 88),Z4464,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1859,(R Z5521 u93 93),Z1859,Z1859⟩,⟨(R u49 Z2588 49),Z6516,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z320,Z3463,Z7700,Z320⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z4833 u112 112),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2006,(R (R Z5712 u93 93) u112 112),Z2006,Z2006⟩,⟨Z2768,Z6788,Z2768,Z2768⟩⟩,⟨⟨(R u43 Z522 43),Z3668,(R Z7839 u64 64),(R u43 Z522 43)⟩,⟨(R u20 Z1422 20),(R Z5048 u112 112),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2201,(R Z5853 u112 112),Z2201,Z2201⟩,⟨(R Z2862 u64 64),Z7098,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z3859,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1616,(R Z5271 u79 79),Z1616,Z1616⟩,⟨(R u109 Z2322 109),Z6220,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2997,(R Z7428 u88 88),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3237,(R Z7604 u64 64),(R u65 Z130 65)⟩,⟨Z1162,Z4608,Z1162,Z1162⟩,⟨Z1882,(R Z5567 u112 112),Z1882,Z1882⟩,⟨Z2645,(R (R Z6568 u64 64) u92 92),Z2645,Z2645⟩⟩,⟨⟨(R u16 Z355 16),Z3536,(R Z7737 u92 92),(R u16 Z355 16)⟩,⟨Z1321,Z4879,Z1321,Z1321⟩,⟨Z2046,(R Z5747 u93 93),Z2046,Z2046⟩,⟨Z2784,(R Z6843 u92 92),Z2784,Z2784⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3713,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1489,(R Z5223 u79 79),Z1489,Z1489⟩,⟨(R u107 Z2226 107),Z5960,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2890 u88 88),Z7200,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u20 Z990 20),Z3882,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u16 Z1642 16),(R (R Z5287 u79 79) u112 112),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6342,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u107 Z3042 107),(R Z7447 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R Z193 u84 84),Z3294,(R (R (R Z7651 u64 64) u88 88) u92 92),(R Z193 u84 84)⟩,⟨Z1192,(R Z4708 u112 112),Z1192,Z1192⟩,⟨(R u109 Z1925 109),Z5621,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2680 u84 84),Z6616,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3572,(R (R Z7765 u64 64) u92 92),(R (R Z403 u80 80) u88 88)⟩,⟨Z1350,(R Z4929 u79 79),Z1350,Z1350⟩,⟨Z2062,(R Z5781 u112 112),Z2062,Z2062⟩,⟨Z2815,Z6908,Z2815,Z2815⟩⟩,⟨⟨Z750,Z3762,Z750,Z750⟩,⟨Z1556,(R Z5239 u79 79),Z1556,Z1556⟩,⟨(R u43 Z2243 43),Z6036,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2953,(R (R Z7256 u64 64) u92 92),Z2953,Z2953⟩⟩,⟨⟨(R u20 Z1006 20),(R Z4201 u79 79),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1742,(R (R Z5303 u79 79) u112 112),Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R Z6397 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3100 u92 92),(R Z7478 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3105,(R Z7489 u88 88),(R u1 Z9 1)⟩,⟨Z1042,(R Z4213 u79 79),Z1042,Z1042⟩,⟨Z1768,(R Z5308 u79 79),Z1768,Z1768⟩,⟨(R u113 Z2512 113),Z6424,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3303,(R Z7656 u88 88),(R u1 Z206 1)⟩,⟨(R Z1197 u88 88),Z4739,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1943,Z5639,Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z6632,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3589,Z7773,(R u65 Z434 65)⟩,⟨(R Z1355 u92 92),(R Z4934 u79 79),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2067,(R Z5791 u112 112),Z2067,Z2067⟩,⟨Z2820,Z6944,Z2820,Z2820⟩⟩,⟨⟨(R u16 Z782 16),Z3771,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5244 u79 79),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u43 Z2248 43),(R Z6056 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2961,Z7267,Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3179 u64 64),(R (R Z7530 u64 64) u92 92),(R u1 Z42 1)⟩,⟨Z1127,(R Z4348 u22 22),Z1127,Z1127⟩,⟨(R u43 Z1804 43),(R Z5477 u22 22),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2551 113),(R Z6480 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z277,Z3372,(R (R Z7684 u64 64) u88 88),Z277⟩,⟨Z1267,(R (R Z4779 u79 79) u112 112),Z1267,Z1267⟩,⟨Z1982,Z5671,Z1982,Z1982⟩,⟨Z2745,Z6742,Z2745,Z2745⟩⟩,⟨⟨Z489,Z3635,(R Z7793 u64 64),Z489⟩,⟨(R Z1407 u92 92),(R Z5005 u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5830 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2839,Z7007,Z2839,Z2839⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3827,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1585,(R (R Z5260 u79 79) u93 93),Z1585,Z1585⟩,⟨(R u45 Z2310 45),Z6160,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2986,Z7406,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3205,(R Z7572 u88 88),(R u1 Z89 1)⟩,⟨Z1151,(R Z4495 u112 112),Z1151,Z1151⟩,⟨Z1866,Z5531,Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R Z6532 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z330,Z3491,Z7707,Z330⟩,⟨Z1310,(R Z4858 u93 93),Z1310,Z1310⟩,⟨Z2020,(R (R Z5720 u93 93) u112 112),Z2020,Z2020⟩,⟨Z2773,Z6800,Z2773,Z2773⟩⟩,⟨⟨(R u107 Z547 107),Z3677,(R Z7850 u64 64),(R u107 Z547 107)⟩,⟨(R u20 Z1428 20),(R (R Z5210 u22 22) u79 79),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2206,Z5858,Z2206,Z2206⟩,⟨Z2868,(R (R Z7117 u64 64) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u20 Z945 20),Z3866,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R (R Z1624 u79 79) u93 93),(R Z5276 u79 79),(R (R Z1624 u79 79) u93 93),(R (R Z1624 u79 79) u93 93)⟩,⟨(R u109 Z2327 109),Z6308,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3007 43),Z7435,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨Z174,Z3246,(R Z7634 u88 88),Z174⟩,⟨Z1167,Z4648,Z1167,Z1167⟩,⟨Z1887,(R Z5580 u112 112),Z1887,Z1887⟩,⟨Z2660,Z6582,Z2660,Z2660⟩⟩,⟨⟨Z365,Z3550,(R Z7743 u92 92),Z365⟩,⟨Z1326,(R Z4895 u112 112),Z1326,Z1326⟩,⟨Z2051,Z5755,Z2051,Z2051⟩,⟨Z2792,Z6853,Z2792,Z2792⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z3721,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1520,(R Z5228 u79 79),Z1520,Z1520⟩,⟨(R u107 Z2232 107),Z5988,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2908 49),(R Z7233 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u20 Z995 20),(R Z3954 u112 112),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z1674 u80 80) u92 92),(R Z5292 u79 79),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6356 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3073 u64 64),(R (R Z7452 u64 64) u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 Z3119 45),(R Z7504 u88 88),(R u65 Z21 65)⟩,⟨(R Z1064 u22 22),(R Z4224 u79 79),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1772,(R Z5312 u79 79),Z1772,Z1772⟩,⟨(R u113 Z2518 113),Z6444,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3313 u112 112),(R Z7660 u88 88),(R u65 Z226 65)⟩,⟨(R u20 Z1207 20),Z4747,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1955,(R Z5646 u112 112),Z1955,Z1955⟩,⟨(R u113 Z2713 113),Z6680,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3596,Z7777,(R u65 Z449 65)⟩,⟨Z1360,(R (R Z4955 u22 22) u93 93),Z1360,Z1360⟩,⟨Z2078,(R Z5802 u112 112),Z2078,Z2078⟩,⟨Z2827,(R Z6977 u88 88),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z787 16),Z3789,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1573,(R Z5248 u79 79),Z1573,Z1573⟩,⟨(R u107 Z2270 107),Z6072,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2968,Z7281,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3183,Z7536,(R u65 Z62 65)⟩,⟨Z1138,(R Z4364 u22 22),Z1138,Z1138⟩,⟨(R u107 Z1819 107),(R (R Z5494 u22 22) u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z289,Z3412,(R Z7689 u92 92),Z289⟩,⟨Z1283,(R Z4783 u79 79),Z1283,Z1283⟩,⟨Z1991,(R Z5688 u112 112),Z1991,Z1991⟩,⟨(R Z2756 u22 22),Z6779,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z501,Z3652,(R Z7807 u64 64),Z501⟩,⟨(R Z1411 u92 92),(R Z5024 u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2155,(R Z5838 u112 112),Z2155,Z2155⟩,⟨Z2847,Z7024,Z2847,Z2847⟩⟩,⟨⟨(R u20 Z898 20),Z3831,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1589,(R (R Z5264 u79 79) u93 93),Z1589,Z1589⟩,⟨(R u109 Z2314 109),Z6184,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2990,(R Z7413 u92 92),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3209,Z7586,(R u65 Z116 65)⟩,⟨Z1155,(R Z4569 u112 112),Z1155,Z1155⟩,⟨Z1874,(R Z5539 u93 93),Z1874,Z1874⟩,⟨(R u113 Z2616 113),(R Z6544 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z342,Z3512,(R Z7726 u64 64),Z342⟩,⟨Z1314,Z4867,Z1314,Z1314⟩,⟨Z2032,(R Z5734 u93 93),Z2032,Z2032⟩,⟨Z2777,(R Z6820 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R Z559 u79 79),Z3684,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1467,(R (R Z5216 u22 22) u79 79),Z1467,Z1467⟩,⟨(R u43 Z2214 43),(R Z5864 u112 112),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2877,(R Z7144 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z980,Z3875,Z980,Z980⟩,⟨(R u16 Z1628 16),(R (R Z5280 u79 79) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 Z2332 45),Z6318,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u43 Z3018 43),Z7439,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z182,Z3258,(R (R Z7643 u88 88) u92 92),Z182⟩,⟨Z1185,(R Z4676 u112 112),Z1185,Z1185⟩,⟨(R u45 Z1892 45),(R Z5598 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2668,Z6594,Z2668,Z2668⟩⟩,⟨⟨Z380,Z3559,(R Z7749 u92 92),Z380⟩,⟨Z1333,(R (R Z4922 u22 22) u79 79),Z1333,Z1333⟩,⟨Z2055,(R Z5763 u112 112),Z2055,Z2055⟩,⟨Z2797,Z6869,Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),Z3737,(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨Z1526,(R Z5232 u79 79),Z1526,Z1526⟩,⟨(R u107 Z2236 107),Z6012,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2934 113),Z7240,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u20 Z999 20),(R Z4031 u112 112),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1678,(R Z5296 u79 79),Z1678,Z1678⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6369,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3077 u64 64),Z7457,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 Z3134 109),(R Z7512 u92 92),(R u65 Z27 65)⟩,⟨Z1072,(R (R Z4235 u79 79) u112 112),Z1072,Z1072⟩,⟨Z1779,(R (R Z5438 u22 22) u112 112),Z1779,Z1779⟩,⟨(R u49 Z2527 49),(R (R Z6456 u88 88) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3318,(R Z7665 u88 88),(R u65 Z233 65)⟩,⟨(R u20 Z1219 20),(R Z4771 u79 79),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1964,(R Z5656 u93 93),Z1964,Z1964⟩,⟨(R u113 Z2720 113),Z6696,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 Z471 14),Z3613,Z7783,(R u14 Z471 14)⟩,⟨Z1365,Z4969,Z1365,Z1365⟩,⟨Z2085,(R Z5808 u112 112),Z2085,Z2085⟩,⟨Z2831,(R Z6993 u92 92),Z2831,Z2831⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z3814,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1577,(R Z5252 u79 79),Z1577,Z1577⟩,⟨(R u107 Z2277 107),Z6112,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2975,(R Z7289 u64 64),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3191,Z7543,(R u65 Z66 65)⟩,⟨(R Z1142 u88 88),(R Z4451 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1837,(R (R Z5502 u22 22) u112 112),Z1837,Z1837⟩,⟨Z2574,Z6502,Z2574,Z2574⟩⟩,⟨⟨Z300,Z3458,(R (R Z7696 u64 64) u92 92),Z300⟩,⟨(R (R Z1301 u81 81) u93 93),Z4813,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z1995,(R Z5700 u112 112),Z1995,Z1995⟩,⟨Z2762,Z6784,Z2762,Z2762⟩⟩,⟨⟨(R Z510 u78 78),Z3658,(R Z7826 u64 64),(R Z510 u78 78)⟩,⟨Z1417,Z5043,Z1417,Z1417⟩,⟨Z2178,(R Z5846 u112 112),Z2178,Z2178⟩,⟨Z2856,Z7073,Z2856,Z2856⟩⟩,⟨⟨Z928,Z3849,Z928,Z928⟩,⟨Z1603,(R Z5268 u79 79),Z1603,Z1603⟩,⟨(R u109 Z2319 109),Z6204,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2994,(R (R Z7424 u88 88) u92 92),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3234 u64 64),(R (R Z7596 u64 64) u92 92),(R u65 Z126 65)⟩,⟨Z1159,Z4588,Z1159,Z1159⟩,⟨Z1878,Z5550,Z1878,Z1878⟩,⟨Z2633,(R Z6560 u92 92),Z2633,Z2633⟩⟩,⟨⟨(R Z351 u79 79),Z3522,(R Z7734 u92 92),(R Z351 u79 79)⟩,⟨Z1318,Z4872,Z1318,Z1318⟩,⟨Z2041,(R (R Z5744 u93 93) u112 112),Z2041,Z2041⟩,⟨Z2781,Z6833,Z2781,Z2781⟩⟩,⟨⟨Z606,Z3708,Z606,Z606⟩,⟨Z1484,(R (R Z5220 u22 22) u79 79),Z1484,Z1484⟩,⟨(R u43 Z2222 43),(R Z5868 u112 112),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2887,(R Z7192 u92 92),Z2887,Z2887⟩⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z3879,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1636,(R Z5284 u79 79),Z1636,Z1636⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6332,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u107 Z3035 107),(R Z7443 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3263,(R (R Z7648 u88 88) u92 92),(R Z190 u84 84)⟩,⟨Z1189,(R Z4696 u112 112),Z1189,Z1189⟩,⟨Z1913,(R Z5612 u112 112),Z1913,Z1913⟩,⟨(R Z2677 u84 84),Z6608,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3566,(R (R Z7758 u64 64) u92 92),(R (R Z400 u80 80) u88 88)⟩,⟨Z1341,(R (R Z4926 u79 79) u93 93),Z1341,Z1341⟩,⟨Z2059,(R Z5774 u112 112),Z2059,Z2059⟩,⟨Z2809,(R Z6873 u64 64),Z2809,Z2809⟩⟩,⟨⟨(R u14 Z688 14),Z3759,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u14 Z1535 14),(R (R Z5236 u79 79) u93 93),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u107 Z2240 107),(R Z6025 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2947,(R Z7249 u92 92),Z2947,Z2947⟩⟩,⟨⟨(R u20 Z1003 20),(R Z4104 u112 112),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5300 u79 79),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2492 49),Z6388,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3089,(R Z7473 u64 64),Z3089,Z3089⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u109 Z3145 109),(R Z7523 u92 92),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1091 u81 81),(R Z4244 u79 79),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1784,(R (R (R Z5459 u22 22) u93 93) u112 112),Z1784,Z1784⟩,⟨(R u49 Z2531 49),(R Z6466 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3325,(R Z7675 u88 88),Z247⟩,⟨Z1255,(R Z4775 u79 79),Z1255,Z1255⟩,⟨Z1970,(R Z5661 u93 93),Z1970,Z1970⟩,⟨Z2734,Z6713,Z2734,Z2734⟩⟩,⟨⟨(R u14 Z477 14),Z3617,Z7788,(R u14 Z477 14)⟩,⟨Z1385,Z4996,Z1385,Z1385⟩,⟨Z2094,Z5819,Z2094,Z2094⟩,⟨Z2835,Z7002,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z796 16),Z3821,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1581,(R Z5256 u79 79),Z1581,Z1581⟩,⟨(R u45 Z2300 45),(R Z6132 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2982,(R Z7401 u92 92),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3199,(R Z7560 u64 64),(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),Z4468,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1861,Z5522,Z1861,Z1861⟩,⟨Z2600,Z6520,Z2600,Z2600⟩⟩,⟨⟨Z323,Z3464,Z7701,Z323⟩,⟨(R (R Z1306 u81 81) u93 93),Z4834,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2009,(R Z5714 u93 93),Z2009,Z2009⟩,⟨Z2769,(R Z6792 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u43 Z528 43),Z3671,(R Z7842 u64 64),(R u43 Z528 43)⟩,⟨Z1423,(R Z5049 u112 112),Z1423,Z1423⟩,⟨Z2202,(R Z5854 u112 112),Z2202,Z2202⟩,⟨(R Z2864 u64 64),(R Z7109 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z3860,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R (R Z1619 u79 79) u93 93),(R (R Z5272 u79 79) u112 112),(R (R Z1619 u79 79) u93 93),(R (R Z1619 u79 79) u93 93)⟩,⟨(R u109 Z2323 109),Z6296,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2998,(R Z7429 u88 88),Z2998,Z2998⟩⟩⟩,⟨⟨⟨Z139,Z3238,Z7610,Z139⟩,⟨Z1163,Z4616,Z1163,Z1163⟩,⟨Z1883,(R Z5572 u112 112),Z1883,Z1883⟩,⟨(R u20 Z2646 20),Z6572,(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨Z356,Z3540,(R Z7738 u92 92),Z356⟩,⟨Z1322,(R Z4884 u112 112),Z1322,Z1322⟩,⟨Z2047,(R Z5751 u93 93),Z2047,Z2047⟩,⟨Z2785,(R (R Z6847 u64 64) u92 92),Z2785,Z2785⟩⟩,⟨⟨(R Z615 u92 92),Z3715,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1490,(R (R Z5224 u79 79) u93 93),Z1490,Z1490⟩,⟨(R u107 Z2227 107),Z5972,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2891 u88 88),(R Z7201 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u20 Z991 20),Z3883,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1647 u64 64),(R Z5288 u79 79),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 Z2360 109),Z6344,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u107 Z3044 107),(R Z7448 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z194,Z3295,(R Z7652 u88 88),Z194⟩,⟨Z1193,Z4720,Z1193,Z1193⟩,⟨(R u109 Z1930 109),Z5622,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,Z6620,Z2681,Z2681⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3574,(R (R Z7768 u64 64) u92 92),(R (R Z404 u80 80) u88 88)⟩,⟨Z1351,(R Z4930 u79 79),Z1351,Z1351⟩,⟨Z2063,(R Z5782 u112 112),Z2063,Z2063⟩,⟨Z2816,Z6912,Z2816,Z2816⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z3763,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1558,(R Z5240 u79 79),Z1558,Z1558⟩,⟨(R u43 Z2244 43),Z6044,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2957,Z7257,Z2957,Z2957⟩⟩,⟨⟨(R u20 Z1007 20),(R Z4203 u79 79),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1744,(R (R Z5304 u79 79) u112 112),Z1744,Z1744⟩,⟨(R u113 Z2507 113),(R Z6400 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3101 u92 92),Z7481,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u45 Z3108 45),Z7492,(R u1 Z18 1)⟩,⟨Z1056,(R Z4215 u79 79),Z1056,Z1056⟩,⟨Z1769,(R Z5309 u79 79),Z1769,Z1769⟩,⟨(R u113 Z2513 113),Z6432,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3305,(R Z7657 u88 88),(R u1 Z213 1)⟩,⟨(R Z1198 u88 88),(R Z4740 u93 93),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1946,(R Z5643 u112 112),Z1946,Z1946⟩,⟨(R u49 Z2700 49),Z6648,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3591,Z7774,(R u65 Z437 65)⟩,⟨(R Z1356 u92 92),(R Z4935 u79 79),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2068,Z5792,Z2068,Z2068⟩,⟨Z2821,(R Z6947 u88 88),Z2821,Z2821⟩⟩,⟨⟨(R u16 Z784 16),Z3773,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5245 u79 79),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u43 Z2249 43),Z6060,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2962,Z7270,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3180 u64 64),Z7531,(R u1 Z43 1)⟩,⟨Z1128,(R (R Z4349 u22 22) u112 112),Z1128,Z1128⟩,⟨Z1807,(R Z5478 u22 22),Z1807,Z1807⟩,⟨(R u113 Z2552 113),(R Z6481 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z283,Z3378,(R Z7685 u88 88),Z283⟩,⟨Z1275,(R Z4780 u79 79),Z1275,Z1275⟩,⟨Z1984,(R Z5675 u112 112),Z1984,Z1984⟩,⟨Z2746,(R Z6747 u64 64),Z2746,Z2746⟩⟩,⟨⟨Z495,Z3637,Z7794,Z495⟩,⟨(R Z1408 u92 92),(R (R Z5007 u93 93) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5831 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2840,(R Z7008 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3828,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1586,(R (R Z5261 u79 79) u93 93),Z1586,Z1586⟩,⟨(R u45 Z2311 45),(R Z6165 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2987,Z7409,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3206,(R Z7576 u88 88),(R u1 Z100 1)⟩,⟨Z1152,(R Z4496 u112 112),Z1152,Z1152⟩,⟨Z1867,(R Z5532 u93 93),Z1867,Z1867⟩,⟨(R u113 Z2612 113),(R Z6536 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z332,Z3498,Z7710,Z332⟩,⟨Z1311,Z4860,Z1311,Z1311⟩,⟨Z2021,(R Z5721 u93 93),Z2021,Z2021⟩,⟨Z2774,Z6801,Z2774,Z2774⟩⟩,⟨⟨(R u107 Z548 107),Z3680,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1429,(R (R (R Z5211 u22 22) u79 79) u93 93),Z1429,Z1429⟩,⟨(R u43 Z2210 43),Z5860,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2871,Z7119,Z2871,Z2871⟩⟩,⟨⟨Z954,Z3868,Z954,Z954⟩,⟨Z1625,(R Z5277 u79 79),Z1625,Z1625⟩,⟨(R u109 Z2328 109),(R Z6310 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u43 Z3009 43),Z7436,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z176,Z3250,(R Z7635 u88 88),Z176⟩,⟨Z1168,(R Z4656 u112 112),Z1168,Z1168⟩,⟨Z1888,Z5584,Z1888,Z1888⟩,⟨Z2662,Z6584,Z2662,Z2662⟩⟩,⟨⟨(R u16 Z367 16),Z3551,(R Z7744 u92 92),(R u16 Z367 16)⟩,⟨Z1327,(R Z4896 u112 112),Z1327,Z1327⟩,⟨Z2052,(R Z5756 u112 112),Z2052,Z2052⟩,⟨Z2793,(R Z6855 u64 64),Z2793,Z2793⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z3722,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u14 Z1522 14),(R Z5229 u79 79),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u107 Z2233 107),(R Z5992 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2921 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u20 Z996 20),(R Z3984 u79 79),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R Z5293 u79 79) u112 112),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6360,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3074 u64 64),Z7453,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 Z3121 45),(R Z7506 u88 88),(R u65 Z23 65)⟩,⟨(R Z1065 u22 22),(R Z4228 u79 79),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1774,(R Z5423 u22 22),Z1774,Z1774⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6452 u88 88),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3314 u112 112),(R Z7661 u88 88),(R u65 Z227 65)⟩,⟨(R u20 Z1208 20),Z4748,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1956,Z5647,Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z6684,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,Z3598,Z7778,Z455⟩,⟨Z1361,(R (R Z4961 u22 22) u112 112),Z1361,Z1361⟩,⟨Z2079,Z5804,Z2079,Z2079⟩,⟨Z2828,(R (R Z6981 u64 64) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z3810,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1574,(R Z5249 u79 79),Z1574,Z1574⟩,⟨(R u107 Z2271 107),Z6084,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2970,(R Z7282 u64 64),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3184 u64 64),Z7537,(R u65 Z63 65)⟩,⟨Z1139,(R Z4404 u112 112),Z1139,Z1139⟩,⟨(R u107 Z1827 107),(R (R Z5499 u22 22) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),(R Z6494 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z292,Z3417,(R Z7692 u92 92),Z292⟩,⟨Z1284,(R Z4804 u22 22),Z1284,Z1284⟩,⟨Z1992,(R Z5693 u112 112),Z1992,Z1992⟩,⟨(R Z2757 u22 22),(R Z6781 u88 88),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z505,Z3653,Z7810,Z505⟩,⟨Z1414,(R Z5031 u112 112),Z1414,Z1414⟩,⟨Z2175,(R Z5843 u112 112),Z2175,Z2175⟩,⟨Z2850,(R Z7030 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R Z908 u22 22),Z3842,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1590,(R (R Z5265 u79 79) u93 93),Z1590,Z1590⟩,⟨(R u109 Z2315 109),(R Z6188 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2991,Z7421,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3210,(R Z7587 u64 64),(R u65 Z117 65)⟩,⟨Z1156,(R Z4571 u112 112),Z1156,Z1156⟩,⟨Z1875,(R Z5540 u93 93),Z1875,Z1875⟩,⟨(R u113 Z2617 113),(R Z6548 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3517,(R Z7729 u64 64),(R Z347 u79 79)⟩,⟨Z1315,Z4868,Z1315,Z1315⟩,⟨Z2034,(R Z5736 u93 93),Z2034,Z2034⟩,⟨Z2778,(R Z6823 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z565,Z3686,Z565,Z565⟩,⟨Z1468,(R (R (R Z5217 u22 22) u79 79) u112 112),Z1468,Z1468⟩,⟨(R u43 Z2216 43),(R Z5865 u112 112),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2878,Z7165,Z2878,Z2878⟩⟩,⟨⟨Z981,Z3876,Z981,Z981⟩,⟨Z1630,(R Z5281 u79 79),Z1630,Z1630⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6320,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u107 Z3028 107),Z7440,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z185,Z3260,(R (R Z7644 u88 88) u92 92),Z185⟩,⟨Z1186,Z4684,Z1186,Z1186⟩,⟨(R u45 Z1899 45),(R Z5600 u93 93),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2671,(R Z6597 u64 64),Z2671,Z2671⟩⟩,⟨⟨Z383,Z3560,(R (R Z7753 u64 64) u92 92),Z383⟩,⟨Z1338,(R Z4923 u79 79),Z1338,Z1338⟩,⟨Z2056,Z5764,Z2056,Z2056⟩,⟨Z2801,Z6870,Z2801,Z2801⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z3739,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u14 Z1529 14),(R Z5233 u79 79),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u107 Z2237 107),Z6016,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2937 113),Z7246,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4032 u112 112),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5297 u79 79),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6372,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3078 u64 64),Z7459,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 Z3137 109),Z7514,(R u65 Z28 65)⟩,⟨Z1078,(R (R Z4236 u79 79) u112 112),Z1078,Z1078⟩,⟨Z1780,(R (R Z5443 u22 22) u93 93),Z1780,Z1780⟩,⟨(R u49 Z2528 49),(R Z6458 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3321,(R Z7667 u88 88),(R u65 Z237 65)⟩,⟨(R u20 Z1220 20),(R Z4772 u79 79),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1965,(R (R Z5658 u93 93) u112 112),Z1965,Z1965⟩,⟨(R u113 Z2725 113),(R Z6700 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u14 Z472 14),Z3614,Z7784,(R u14 Z472 14)⟩,⟨Z1381,(R Z4974 u112 112),Z1381,Z1381⟩,⟨Z2087,(R Z5809 u112 112),Z2087,Z2087⟩,⟨Z2832,(R Z6996 u92 92),Z2832,Z2832⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z3817,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1578,(R (R Z5253 u79 79) u112 112),Z1578,Z1578⟩,⟨(R u107 Z2278 107),Z6116,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2976,(R Z7292 u64 64),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3193,(R Z7545 u64 64),(R u65 Z67 65)⟩,⟨(R Z1143 u88 88),(R Z4452 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1849,(R Z5503 u22 22),Z1849,Z1849⟩,⟨Z2575,Z6504,Z2575,Z2575⟩⟩,⟨⟨Z308,Z3460,Z7697,Z308⟩,⟨(R (R Z1302 u81 81) u93 93),(R Z4821 u112 112),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z1996,(R Z5701 u112 112),Z1996,Z1996⟩,⟨Z2763,Z6785,Z2763,Z2763⟩⟩,⟨⟨(R Z511 u78 78),Z3661,Z7834,(R Z511 u78 78)⟩,⟨(R u20 Z1418 20),Z5044,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2180,Z5847,Z2180,Z2180⟩,⟨Z2859,(R Z7081 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z3854,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1605,(R Z5269 u79 79),Z1605,Z1605⟩,⟨(R u109 Z2320 109),Z6208,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2995,(R Z7425 u88 88),Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3235 u64 64),Z7601,(R u65 Z127 65)⟩,⟨Z1160,Z4600,Z1160,Z1160⟩,⟨Z1879,(R Z5554 u112 112),Z1879,Z1879⟩,⟨(R u20 Z2635 20),(R Z6562 u92 92),(R u20 Z2635 20),(R u20 Z2635 20)⟩⟩,⟨⟨(R Z352 u79 79),Z3524,(R Z7735 u92 92),(R Z352 u79 79)⟩,⟨Z1319,Z4876,Z1319,Z1319⟩,⟨Z2043,(R (R Z5745 u93 93) u112 112),Z2043,Z2043⟩,⟨Z2782,(R Z6839 u92 92),Z2782,Z2782⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3710,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1487,(R (R Z5221 u22 22) u79 79),Z1487,Z1487⟩,⟨(R u43 Z2224 43),Z5869,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2888 u88 88),Z7193,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z3880,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u16 Z1637 16),(R Z5285 u79 79),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u45 Z2337 45),Z6336,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3037 107),(R Z7444 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3291,(R (R Z7649 u88 88) u92 92),(R Z191 u84 84)⟩,⟨Z1190,(R Z4700 u112 112),Z1190,Z1190⟩,⟨(R u109 Z1918 109),Z5615,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2678 u84 84),Z6612,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z401 u80 80),Z3569,(R Z7761 u92 92),(R Z401 u80 80)⟩,⟨Z1342,(R Z4927 u79 79),Z1342,Z1342⟩,⟨Z2060,(R Z5779 u112 112),Z2060,Z2060⟩,⟨Z2810,(R Z6882 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u14 Z696 14),Z3760,(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u14 Z1538 14),(R Z5237 u79 79),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u107 Z2241 107),(R Z6028 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2949,(R Z7252 u92 92),Z2949,Z2949⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4196 u22 22) u79 79),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5301 u79 79),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2496 49),Z6392,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3095,Z7475,Z3095,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3153 u93 93),(R Z7525 u92 92),Z35⟩,⟨(R (R Z1093 u81 81) u93 93),(R Z4248 u79 79),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R u43 Z1789 43),(R (R Z5468 u22 22) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),(R Z6468 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3327,(R Z7679 u88 88),(R u14 Z262 14)⟩,⟨Z1258,(R Z4776 u79 79),Z1258,Z1258⟩,⟨Z1973,(R Z5662 u93 93),Z1973,Z1973⟩,⟨Z2736,(R Z6719 u88 88),Z2736,Z2736⟩⟩,⟨⟨(R u14 Z478 14),Z3619,Z7789,(R u14 Z478 14)⟩,⟨Z1397,(R Z4997 u112 112),Z1397,Z1397⟩,⟨(R Z2096 u112 112),(R Z5823 u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2836,Z7003,Z2836,Z2836⟩⟩,⟨⟨(R u16 Z797 16),Z3823,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1582,(R Z5257 u79 79),Z1582,Z1582⟩,⟨(R u45 Z2301 45),Z6140,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2983,Z7402,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3200,(R Z7563 u64 64),(R u65 Z71 65)⟩,⟨Z1148,Z4480,Z1148,Z1148⟩,⟨Z1862,(R Z5527 u112 112),Z1862,Z1862⟩,⟨(R u113 Z2602 113),Z6526,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z324,Z3465,Z7702,Z324⟩,⟨Z1307,(R Z4844 u112 112),Z1307,Z1307⟩,⟨Z2012,(R Z5715 u93 93),Z2012,Z2012⟩,⟨Z2770,(R Z6794 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u43 Z531 43),Z3672,(R Z7845 u64 64),(R u43 Z531 43)⟩,⟨(R u20 Z1424 20),(R Z5050 u112 112),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2203,(R Z5855 u112 112),Z2203,Z2203⟩,⟨(R Z2865 u64 64),(R Z7110 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z934 u81 81),Z3861,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1621 u79 79) u93 93),(R Z5273 u79 79),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u109 Z2324 109),Z6300,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2999,(R Z7432 u88 88),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z141,Z3239,(R Z7629 u64 64),Z141⟩,⟨Z1164,Z4620,Z1164,Z1164⟩,⟨Z1884,(R Z5577 u112 112),Z1884,Z1884⟩,⟨(R u20 Z2647 20),Z6574,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u16 Z358 16),Z3545,(R Z7739 u92 92),(R u16 Z358 16)⟩,⟨Z1323,Z4885,Z1323,Z1323⟩,⟨Z2048,(R Z5752 u93 93),Z2048,Z2048⟩,⟨Z2786,Z6850,Z2786,Z2786⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3716,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1491,(R Z5225 u79 79),Z1491,Z1491⟩,⟨(R u107 Z2228 107),Z5976,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2892 u88 88),Z7207,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u20 Z992 20),Z3884,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1655,(R Z5289 u79 79),Z1655,Z1655⟩,⟨(R u109 Z2361 109),(R Z6346 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u107 Z3045 107),(R Z7449 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3297,(R Z7653 u88 88),(R u1 Z195 1)⟩,⟨Z1194,Z4724,Z1194,Z1194⟩,⟨(R u109 Z1931 109),(R Z5627 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),Z6624,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3575,Z7769,(R (R Z405 u80 80) u88 88)⟩,⟨Z1352,(R Z4931 u79 79),Z1352,Z1352⟩,⟨Z2064,Z5783,Z2064,Z2064⟩,⟨Z2817,(R Z6916 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z3765,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1560,(R Z5241 u79 79),Z1560,Z1560⟩,⟨(R u43 Z2245 43),Z6048,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2958,Z7260,Z2958,Z2958⟩⟩,⟨⟨(R u20 Z1008 20),(R Z4204 u79 79),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1745,(R (R Z5305 u79 79) u112 112),Z1745,Z1745⟩,⟨(R u113 Z2508 113),(R Z6404 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3102 u92 92),(R Z7482 u64 64),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40122 ok40122)
