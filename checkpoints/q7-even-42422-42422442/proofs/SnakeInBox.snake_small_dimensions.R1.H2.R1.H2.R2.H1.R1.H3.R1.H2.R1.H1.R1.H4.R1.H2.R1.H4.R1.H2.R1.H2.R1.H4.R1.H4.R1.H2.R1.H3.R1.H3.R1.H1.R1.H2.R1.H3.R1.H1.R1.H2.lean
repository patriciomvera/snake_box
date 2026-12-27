import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s33423 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3424565) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 112160789856286) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 1152998479011184652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15503777959)) (node (node (lf 92918464454789) (lf 3309941) (lf 92918464454789) (lf 92918464454789)) (node (lf 105015105872015) (lf 136351522422836) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886822541) (lf 9445588731040941719572) (lf 130305886822541) (lf 130305886822541)) (lf 132507192058063)) (node (node (lf 1187857) (lf 16644595832) (lf 1187857) (lf 1187857)) (node (lf 34638441930791) (lf 1062965519932293132) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307415701) (lf 107763548586026) (lf 119311307415701) (lf 119311307415701)) (lf 136905641074869)) (node (node (lf 31337759285257) (lf 810734797835190300) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311901) (lf 8707493781512778776584) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827019) (lf 936853181466918968) (lf 1827019) (lf 1827019)) (lf 9408965512754617893054))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 7822284270745919422504) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503843527) (lf 114358739402766) (lf 15503843527) (lf 15503843527)) (lf 16711753897)) (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 133602945179827) (lf 112163071557696) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858267791) (lf 107763145932836) (lf 114912858267791) (lf 114912858267791)) (lf 9372026984762097385646)) (node (node (lf 936828446616682632) (lf 105562780467216) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524279136309) (lf 1004406082002976804) (lf 66524279136309) (lf 66524279136309)) (node (lf 974919) (lf 9445795908718429044778) (lf 974919) (lf 974919)) (lf 17114783987)) (node (node (lf 1302683) (lf 864790088797028380) (lf 1302683) (lf 1302683)) (node (lf 69823216672799) (lf 846751500763332616) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832804045) (lf 9003074060844199149628) (lf 14832804045) (lf 14832804045)) (lf 141304291852528))) (node (node (node (lf 11074117765) (lf 3359055) (lf 11074117765) (lf 11074117765)) (node (lf 15771984011) (lf 1144006672785571880) (lf 15771984011) (lf 15771984011)) (node (lf 14027399305) (lf 9002749779680795328532) (lf 14027399305) (lf 14027399305)) (lf 16846250155)) (node (node (lf 918813498284261508) (lf 13087473688) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 29140480991253) (lf 13422788680) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843418185) (lf 1098968476816965668) (lf 62127843418185) (lf 62127843418185)) (lf 16175194321)) (node (node (lf 83417800140907063963435012) (lf 86871619387416) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279021593) (lf 14161576004) (lf 66524279021593) (lf 66524279021593)) (node (lf 1630359) (lf 114361826410556) (lf 1630359) (lf 1630359)) (lf 17249018101)) (node (node (lf 999903581552427150) (lf 13422362652) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325175) (lf 90169349013516) (lf 17114325175) (lf 17114325175)) (lf 1990887) (lf 3277077))) (node (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 7527091336166825705524) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 6936777493816350752788) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1080994218402152652)) (node (node (lf 96217938927759) (lf 13087703092) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915996995733) (lf 136355548954736) (lf 103915996995733) (lf 103915996995733)) (node (lf 941365585509941392) (lf 129753513033766) (lf 941365585509941392) (lf 941365585509941392)) (lf 2007157)) (node (node (lf 2080579607) (lf 9150449835259330035736) (lf 2080579607) (lf 2080579607)) (node (lf 12819194011) (lf 140752454680632) (lf 12819194011) (lf 12819194011)) (node (lf 1117012018828214424) (lf 140753461313646) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 114852675792889672121417788)) (node (node (lf 1351843) (lf 95668115193886) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601592) (lf 103363488743436) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1876165) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 96218610196615) (lf 954849990743326750) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377215173) (lf 8707718963693170966540) (lf 125908377215173) (lf 125908377215173)) (lf 16711999689)) (node (node (lf 92919001391241) (lf 3424633) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071961176664260774) (lf 9150449851752004452406) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707800064226900869260) (lf 91270471270436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507191861423)) (node (node (lf 1140973577) (lf 17046986878) (lf 1140973577) (lf 1140973577)) (node (lf 105015642841255) (lf 14966439950) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 134151828045866) (lf 134704470204565) (lf 134704470204565)) (lf 1117027414004367540)) (node (node (lf 119307280490633) (lf 86869740339228) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107741) (lf 8707529810309797806088) (lf 8389107741) (lf 8389107741)) (node (lf 2056403) (lf 1153025966801928248) (lf 2056403) (lf 2056403)) (lf 70927023841345))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 1333088032240467976) (lf 9371810772940340330536) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535120437257) (lf 8781451897892126474254) (lf 44535120437257) (lf 44535120437257)) (lf 1117019166727536808)) (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 9150539929242110165056) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125297862) (lf 134151425392676) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856946257)) (node (node (lf 114358941221000) (lf 113259361976336) (lf 114358941221000) (lf 114358941221000)) (node (lf 31339772715033) (lf 14161330214) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777875) (lf 134152364916786) (lf 1777875) (lf 1777875)) (lf 16577781943)) (node (node (lf 1946329101) (lf 864791188308672540) (lf 1946329101) (lf 1946329101)) (node (lf 12953575607) (lf 8707709954294892953608) (lf 12953575607) (lf 12953575607)) (node (lf 778271) (lf 9445795929609149972560) (lf 778271) (lf 778271)) (lf 141303889133760))) (node (node (node (lf 13221798021) (lf 3244369) (lf 13221798021) (lf 13221798021)) (node (lf 7315218469) (lf 7600923345159537033262) (lf 7315218469) (lf 7315218469)) (node (lf 99740291179273090748661770) (lf 6567806583544469602324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 68727060930667)) (node (node (lf 112159850864772) (lf 1335324) (lf 112159850864772) (lf 112159850864772)) (node (lf 33538930286613) (lf 136353133035596) (lf 33538930286613) (lf 33538930286613)) (node (lf 12396716465226540220432) (lf 9445579732637779984420) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 141303419347153)) (node (node (lf 117108257235091) (lf 95667712540696) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819341491) (lf 15839518828) (lf 12819341491) (lf 12819341491)) (node (lf 5973385289) (lf 140750105870396) (lf 5973385289) (lf 5973385289)) (lf 8523849851)) (node (node (lf 4362330141) (lf 1144027563506122780) (lf 4362330141) (lf 4362330141)) (node (lf 105015642808479) (lf 7231862344203410636812) (lf 105015642808479) (lf 105015642808479)) (lf 1925315) (lf 3375389))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 61027123585067) (lf 7600923348458071916596) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912724082829) (lf 9445534687845413175316) (lf 114912724082829) (lf 114912724082829)) (lf 1957999)) (node (node (lf 113810124955787) (lf 12886237248) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915996881045) (lf 139654620758136) (lf 103915996881045) (lf 103915996881045)) (node (lf 696403) (lf 855775192826708006) (lf 696403) (lf 696403)) (lf 68727597867061)) (node (node (lf 10671562903) (lf 8855355973274968883224) (lf 10671562903) (lf 10671562903)) (node (lf 855787295240175770) (lf 1098994320172548156) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761883) (lf 936846584397103154) (lf 761883) (lf 761883)) (lf 115457138711704186634747998)) (node (node (lf 1351717) (lf 810734802667208734) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 129751768203276) (lf 140750441922748) (lf 140750441922748)) (lf 15906676901) (lf 3326247)))) (node (node (node (node (lf 1204359) (lf 3162431) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 139648580960286) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 9445831921022773657612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175112393)) (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1466419) (lf 113261912113206) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 6936741473815424745508) (lf 1695823) (lf 1695823)) (lf 140203773452495)) (node (node (lf 44531361882121) (lf 9663905808) (lf 44531361882121) (lf 44531361882121)) (node (lf 855784546461073558) (lf 950362885400789012) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9002984002601856041108) (lf 9445534699940041080874) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023543)) (node (node (lf 972861642219094152) (lf 11274616860) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356211759) (lf 91268592222216) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056347) (lf 1153052355081388088) (lf 2056347) (lf 2056347)) (lf 70926889590897))) (node (node (node (lf 4630618117) (lf 3424585) (lf 4630618117) (lf 4630618117)) (node (lf 11342766245) (lf 8855364989270316662824) (lf 11342766245) (lf 11342766245)) (node (lf 12101460473106039078920) (lf 90169885884436) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 7449960491)) (node (node (lf 1155085) (lf 878285499884830736) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 12885917760) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 7674647265562168016932) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1657395039200723052)) (node (node (lf 10403094675) (lf 9664692240) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542169) (lf 14161428530) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777815) (lf 13153894456) (lf 1777815) (lf 1777815)) (lf 13872528070710259515480)) (node (node (lf 85837127663780156267462668) (lf 100063880069148) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115691372719) (lf 6936615359831718608908) (lf 106115691372719) (lf 106115691372719)) (lf 942183) (lf 3514795))) (node (node (node (lf 2617368583) (lf 3473749) (lf 2617368583) (lf 2617368583)) (node (lf 4093943821) (lf 116559910174766) (lf 4093943821) (lf 4093943821)) (node (lf 15772278987) (lf 97866467393556) (lf 15772278987) (lf 15772278987)) (lf 68727060930637)) (node (node (lf 25840603750411) (lf 10940039198) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325255864341) (lf 131955220676686) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178595529) (lf 9445795905419894161444) (lf 132505178595529) (lf 132505178595529)) (lf 7852679219)) (node (node (lf 117110136316053) (lf 98966247473176) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685041835) (lf 17181597824) (lf 12685041835) (lf 12685041835)) (node (lf 5973286937) (lf 140750642741316) (lf 5973286937) (lf 5973286937)) (lf 2056435)) (node (node (lf 1946361873) (lf 16643981340) (lf 1946361873) (lf 1946361873)) (node (lf 9371810785588483047582) (lf 8707610877302113878028) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1597603) (lf 3490077))) (node (node (node (lf 79791760605864921497911300) (lf 3342703) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11142328850567594852366) (lf 864790092823658548) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510062301381) (lf 1062930883168108564) (lf 121510062301381) (lf 121510062301381)) (lf 62129856700463)) (node (node (lf 113811198697607) (lf 13691805772) (lf 113811198697607) (lf 113811198697607)) (node (lf 846776247694688404) (lf 14966390792) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728659) (lf 7010609516003201613862) (lf 1728659) (lf 1728659)) (lf 68727329169461)) (node (node (lf 12282159251) (lf 954846692208443416) (lf 12282159251) (lf 12282159251)) (node (lf 1126003272882405530) (lf 1098994320709419076) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 614427) (lf 8707709977384637136946) (lf 614427) (lf 614427)) (lf 115457101795695841518534718)) (node (node (lf 125906229469349) (lf 9371765731446508404766) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 6936777489418304241676) (lf 565315) (lf 565315)) (lf 7449927719) (lf 3391789)))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 8855220874082240544808) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302198343) (lf 8781397854696597929998) (lf 5302198343) (lf 5302198343)) (lf 15369576617)) (node (node (lf 7379454317793767399556) (lf 3416479) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11289920812058490978322) (lf 12214829110) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 100949364644900102929465358) (lf 97867541135396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9372026984762366017742)) (node (node (lf 114908697059469) (lf 92368640737296) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974220062870) (lf 14966620196) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 974937) (lf 8707709972986590625834) (lf 974937) (lf 974937)) (lf 16712130803)) (node (node (lf 2080612379) (lf 927837185984806940) (lf 2080612379) (lf 2080612379)) (node (lf 69823350956079) (lf 103363220307976) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241820701) (lf 9002866895261339729980) (lf 6241820701) (lf 6241820701)) (lf 141304358969585))) (node (node (node (lf 10000343173) (lf 3391821) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 136350717116456) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 7010501419716539875348) (lf 14027399365) (lf 14027399365)) (lf 15906726059)) (node (node (lf 81000833945388945089052676) (lf 13087408144) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325255864371) (lf 112163608428616) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523155985) (lf 846766893926121508) (lf 44535523155985) (lf 44535523155985)) (lf 16175194349)) (node (node (lf 29139004497941) (lf 864774695634042904) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119897) (lf 14161510460) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827015) (lf 16375513144) (lf 1827015) (lf 1827015)) (lf 13872528070710259286072)) (node (node (lf 105014032031887) (lf 1080969471201902620) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200686117039) (lf 9002677717688710758412) (lf 140200686117039) (lf 140200686117039)) (lf 1990885) (lf 3293449))) (node (node (node (lf 11208302727) (lf 3408215) (lf 11208302727) (lf 11208302727)) (node (lf 1351112876378849292) (lf 139649654702126) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 1679437) (lf 130851816718356) (lf 1679437) (lf 1679437)) (lf 132507057873101)) (node (node (lf 113809185431691) (lf 13087604776) (lf 113809185431691) (lf 113809185431691)) (node (lf 64324987297813) (lf 131955623329876) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724066449) (lf 11140530214) (lf 114912724066449) (lf 114912724066449)) (lf 16846348531)) (node (node (lf 954862087250813074) (lf 9150404799263056248856) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16845873323) (lf 1099000916571226162) (lf 16845873323) (lf 16845873323)) (node (lf 14564368537) (lf 130857722298476) (lf 14564368537) (lf 14564368537)) (lf 68727329366077)) (node (node (lf 303139) (lf 1144046255204073500) (lf 303139) (lf 303139)) (node (lf 4362575929) (lf 7010528436916257636364) (lf 4362575929) (lf 4362575929)) (lf 7852564549) (lf 3440927))) (node (node (node (lf 110510650499207) (lf 3457393) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403384971431) (lf 113261777895476) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510062301325) (lf 8707709960891962720276) (lf 121510062301325) (lf 121510062301325)) (lf 140203907735787)) (node (node (lf 7600842263877932630150) (lf 14228676692) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098981675319459988) (lf 14161117196) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 102762089264516544363790356) (lf 97867943788586) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905641320629)) (node (node (lf 6715326495144419672198) (lf 139648178307096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738221977629) (lf 6272523563778688778248) (lf 35738221977629) (lf 35738221977629)) (node (lf 1810643) (lf 9445831941913494585394) (lf 1810643) (lf 1810643)) (lf 9445881521099734106334)) (node (node (lf 8412526037914533249156) (lf 9150449838557864919070) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 846753699786588172) (lf 1663171) (lf 1663171)) (lf 1892519) (lf 3506479))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 113260301500446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 8707709956493916209164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16712081639)) (node (node (lf 110510650499205) (lf 3252619) (lf 110510650499205) (lf 110510650499205)) (node (lf 131404458746023) (lf 12080611380) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629901) (lf 8707800032884510294036) (lf 130306960629901) (lf 130306960629901)) (lf 132507192058031)) (node (node (lf 9346855575561) (lf 1335420) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638307680295) (lf 1098994316951322636) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771093) (lf 114360618450986) (lf 134704738771093) (lf 134704738771093)) (lf 134705544077493)) (node (node (lf 3825410057) (lf 864777994168942620) (lf 3825410057) (lf 3825410057)) (node (lf 4094074909) (lf 78074452492296) (lf 4094074909) (lf 4094074909)) (node (lf 2056415) (lf 1062953972912341048) (lf 2056415) (lf 2056415)) (lf 2105473))) (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 105564391079976) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893165191) (lf 129751902421006) (lf 13893165191) (lf 13893165191)) (lf 1117024664420122824)) (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 113262583201856) (lf 12148170899) (lf 12148170899)) (node (lf 131405666967695) (lf 114360215797796) (lf 131405666967695) (lf 131405666967695)) (lf 9372022478413690945710)) (node (node (lf 936828446616682632) (lf 109960827043856) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953558569) (lf 1062972118612672548) (lf 35737953558569) (lf 35737953558569)) (node (lf 581655) (lf 11945836594) (lf 581655) (lf 581655)) (lf 16577880247)) (node (node (lf 1269907) (lf 954862082686615580) (lf 1269907) (lf 1269907)) (node (lf 69823216607263) (lf 1062924286098341896) (lf 69823216607263) (lf 69823216607263)) (node (lf 14832795852) (lf 9445795918614033694780) (lf 14832795852) (lf 14832795852)) (lf 141304291852480))) (node (node (node (lf 13221601413) (lf 3440975) (lf 13221601413) (lf 13221601413)) (node (lf 1053937981793255562) (lf 7822230230848925761582) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7969930299079227113608) (lf 9445471637450629873684) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15772246187)) (node (node (lf 918813498284261508) (lf 83571205759000) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987412517) (lf 139651399532616) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535388905489) (lf 1153011673150717988) (lf 44535388905489) (lf 44535388905489)) (lf 141303419363537)) (node (node (lf 83418980840614172431630340) (lf 92369177608216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94298575369917379513745432) (lf 14161674320) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2023575) (lf 129754989428796) (lf 2023575) (lf 2023575)) (lf 16712114393)) (node (node (lf 8191210140077751713934) (lf 13690830876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 738667308461096972) (lf 12819226783) (lf 12819226783)) (lf 1892547) (lf 3293461))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (node (lf 34637770743847) (lf 100067638165556) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114897932) (lf 7674647256766074994708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 131957302051020)) (node (node (lf 113810124972175) (lf 12215148598) (lf 113810124972175) (lf 113810124972175)) (node (lf 99517816152213) (lf 16107143280) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080978823360118928) (lf 130853024677926) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 66528306159701)) (node (node (lf 3691192343) (lf 864774699660869656) (lf 3691192343) (lf 3691192343)) (node (lf 16845889707) (lf 855787288863948860) (lf 16845889707) (lf 16845889707)) (node (lf 761939) (lf 140753863966836) (lf 761939) (lf 761939)) (lf 114852675792886373586534460)) (node (node (lf 1368227) (lf 7822230222052832739358) (lf 1368227) (lf 1368227)) (node (lf 141300197744829) (lf 104463000387596) (lf 141300197744829) (lf 141300197744829)) (lf 1876133) (lf 3162407)))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 131951999451166) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111478853765) (lf 9445669791436188024844) (lf 117111478853765) (lf 117111478853765)) (lf 16711999657)) (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071952929991475342) (lf 864791192335286326) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854109071898132620) (lf 6936723459416915230756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140203773485263)) (node (node (lf 44531361898505) (lf 17047249022) (lf 44531361898505) (lf 44531361898505)) (node (lf 100617327796375) (lf 1062972117136277518) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406084) (lf 140748897910826) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9150688575524852891828)) (node (node (lf 84122707067016) (lf 1144001175226662940) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559221) (lf 90169080578056) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 1062963868517138488) (lf 1728667) (lf 1728667)) (lf 70927023808625))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 1333096278779019272) (lf 109962437656616) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 12101460473106039095364) (lf 1071934784022183950) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1117024664419893416)) (node (node (lf 11476885643) (lf 3473791) (lf 11476885643) (lf 11476885643)) (node (lf 16308953267) (lf 954868682440998976) (lf 16308953267) (lf 16308953267)) (node (lf 8191291231262545068174) (lf 140748495257636) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 70926084202577)) (node (node (lf 1204243) (lf 116557896908816) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 14966636582) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827033) (lf 140749434781746) (lf 1827033) (lf 1827033)) (lf 9372063017957968363702)) (node (node (lf 4093878293) (lf 954863182198259740) (lf 4093878293) (lf 4093878293)) (node (lf 12953575599) (lf 9445579717244617195528) (lf 12953575599) (lf 12953575599)) (node (lf 1827023) (lf 9445831958406169002064) (lf 1827023) (lf 1827023)) (lf 3162371))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4093992973) (lf 105564793733166) (lf 4093992973) (lf 4093992973)) (node (lf 13893214411) (lf 765693304271880212) (lf 13893214411) (lf 13893214411)) (lf 8389501035)) (node (node (lf 1171471) (lf 548892) (lf 1171471) (lf 1171471)) (node (lf 64325524332597) (lf 13691224140) (lf 64325524332597) (lf 64325524332597)) (node (lf 114912858317001) (lf 8707718976887310499876) (lf 114912858317001) (lf 114912858317001)) (lf 17248952529)) (node (node (lf 117110136283283) (lf 783709906368053272) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819341483) (lf 15973638254) (lf 12819341483) (lf 12819341483)) (node (lf 8120901717) (lf 129755123646526) (lf 8120901717) (lf 8120901717)) (lf 17114816755)) (node (node (lf 2080579601) (lf 14227767324) (lf 2080579601) (lf 2080579601)) (node (lf 140200551833775) (lf 8707601870102859120652) (lf 140200551833775) (lf 140200551833775)) (lf 1925283) (lf 3391773))) (node (node (node (lf 40134926016521) (lf 3228003) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049810447) (lf 7822284277342989189172) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886871749) (lf 846758097833099284) (lf 130305886871749) (lf 130305886871749)) (lf 69826572574827)) (node (node (lf 113811198697611) (lf 13087801408) (lf 113811198697611) (lf 113811198697611)) (node (lf 134702859460773) (lf 17046683772) (lf 134702859460773) (lf 134702859460773)) (node (lf 1745107) (lf 936839987327336486) (lf 1745107) (lf 1745107)) (lf 66528306045013)) (node (node (lf 10268893319) (lf 918817895189413912) (lf 10268893319) (lf 10268893319)) (node (lf 1126004373065187498) (lf 1153044112770859068) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 680011) (lf 1062947375842525234) (lf 680011) (lf 680011)) (lf 115457138711704186634616894)) (node (node (lf 3557105701) (lf 7084369466302363254814) (lf 3557105701) (lf 3557105701)) (node (lf 140750441922748) (lf 130851279847436) (lf 140750441922748) (lf 140750441922748)) (lf 16443547845) (lf 3424553)))) (node (node (node (node (lf 1335431) (lf 3211583) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 1116979577328959518) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 90169483231246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175112361)) (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 63225610018867) (lf 116560447045686) (lf 63225610018867) (lf 63225610018867)) (node (lf 61028331806735) (lf 7010528450110397169700) (lf 61028331806735) (lf 61028331806735)) (lf 140203773452463)) (node (node (lf 5435957261) (lf 1116971880478375952) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220161190) (lf 1062965520469164052) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002017000365523092) (lf 1098971775351849002) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523817079)) (node (node (lf 118757524684936) (lf 1116985074618007580) (lf 118757524684936) (lf 118757524684936)) (node (lf 35738356211743) (lf 6936723444023752441864) (lf 35738356211743) (lf 35738356211743)) (node (lf 9224371956932425629850) (lf 1153055653616320568) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 70926889590849))) (node (node (node (lf 4630683653) (lf 3457353) (lf 4630683653) (lf 4630683653)) (node (lf 11342766217) (lf 9371873823335123632168) (lf 11342766217) (lf 11342766217)) (node (lf 13490512069) (lf 6567779561946705330196) (lf 13490512069) (lf 13490512069)) (lf 16040960235)) (node (node (lf 1946296333) (lf 107212047613968) (lf 1946296333) (lf 1946296333)) (node (lf 33538930286643) (lf 139650862661696) (lf 33538930286643) (lf 33538930286643)) (node (lf 1712209) (lf 8707664933691781955620) (lf 1712209) (lf 1712209)) (lf 13577380161132323242064)) (node (node (lf 12013707411) (lf 139647641436176) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023605) (lf 14966734898) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728711) (lf 13959299128) (lf 1728711) (lf 1728711)) (lf 13872528070710259515448)) (node (node (lf 1302559) (lf 927847081589604380) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 81373255860236) (lf 106115691372703) (lf 106115691372703)) (lf 106994141370981130044981282) (lf 3178761))) (node (node (node (lf 4765048839) (lf 3490133) (lf 4765048839) (lf 4765048839)) (node (lf 7315365925) (lf 131953073193006) (lf 7315365925) (lf 7315365925)) (node (lf 13893197963) (lf 9932570644) (lf 13893197963) (lf 13893197963)) (lf 8389533805)) (node (node (lf 43433863667727) (lf 13087522846) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538661720085) (lf 136353267253326) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858284177) (lf 9445831934216913190948) (lf 114912858284177) (lf 114912858284177)) (lf 16577896691)) (node (node (lf 117110136283269) (lf 9150395792063801491480) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685041819) (lf 17181696128) (lf 12685041819) (lf 12685041819)) (node (lf 8120901657) (lf 129756331606096) (lf 8120901657) (lf 8120901657)) (lf 2056427)) (node (node (lf 4362313753) (lf 1015836) (lf 4362313753) (lf 4362313753)) (node (lf 1581121) (lf 8781397853597086302220) (lf 1581121) (lf 1581121)) (lf 8929278100447367282850) (lf 3522845))) (node (node (node (lf 79791760605869319544422404) (lf 3375473) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11142328850567594819598) (lf 109963242962996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323589) (lf 1098959680723943444) (lf 130306155323589) (lf 130306155323589)) (lf 69826438324303)) (node (node (lf 113811198828687) (lf 13825761358) (lf 113811198828687) (lf 113811198828687)) (node (lf 1098981675319574692) (lf 950362884595482632) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1744981) (lf 8707709970787567370278) (lf 1744981) (lf 1744981)) (lf 112434528969722038816768052)) (node (node (lf 10671546503) (lf 131951596797976) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372394033306) (lf 1099008065611399276) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1007643) (lf 9002857882564526833714) (lf 1007643) (lf 1007643)) (lf 141304358953151)) (node (node (lf 810740302977712260) (lf 7527136360068471586846) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 614467) (lf 7010564465713276665868) (lf 614467) (lf 614467)) (lf 1958119) (lf 3457325)))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 9371729708147047514152) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6912811079) (lf 93468018163726) (lf 6912811079) (lf 6912811079)) (lf 16712081609)) (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 11289920813158002606098) (lf 139650191573046) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 100949364644900102929432590) (lf 11006312484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9372026984762366017710)) (node (node (lf 114908697059465) (lf 95667175669776) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737953558581) (lf 1004400584444756004) (lf 35737953558581) (lf 35737953558581)) (node (lf 729111) (lf 8781496949281563050026) (lf 729111) (lf 729111)) (lf 17114800375)) (node (node (lf 1946378251) (lf 11677319196) (lf 1946378251) (lf 1946378251)) (node (lf 69823350956063) (lf 114358336749576) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369933) (lf 9445615774628938547260) (lf 8389369933) (lf 8389369933)) (lf 141304358969537))) (node (node (node (lf 11074084997) (lf 3440973) (lf 11074084997) (lf 11074084997)) (node (lf 10994736874783047434250) (lf 11275305000) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14564270277) (lf 7674584206371291693076) (lf 14564270277) (lf 14564270277)) (lf 16846282987)) (node (node (lf 112709673787531) (lf 107212584484888) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538661834789) (lf 113263120072776) (lf 33538661834789) (lf 33538661834789)) (node (lf 62127843434569) (lf 855774093315080228) (lf 62127843434569) (lf 62127843434569)) (lf 141303419363565)) (node (node (lf 46731190542357) (lf 954846689523630104) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953443865) (lf 14966816828) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023647) (lf 17180917816) (lf 2023647) (lf 2023647)) (lf 13872528070710125068344)) (node (node (lf 999886538786652302) (lf 1116998268757737500) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200686117023) (lf 9445399575458545303564) (lf 140200686117023) (lf 140200686117023)) (lf 1876163) (lf 3326217))) (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (node (lf 1351139265865924620) (lf 1080959576402952238) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 59928551661581) (lf 134150351650836) (lf 59928551661581) (lf 59928551661581)) (lf 132507057823949)) (node (node (lf 87420906365063) (lf 11678277678) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593337364) (lf 136353669906516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178579089) (lf 103365233573926) (lf 132505178579089) (lf 132505178579089)) (lf 16577880243)) (node (node (lf 7822230218758660702340) (lf 819738703387082776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819259563) (lf 1153044112099770418) (lf 12819259563) (lf 12819259563)) (node (lf 16711885001) (lf 134156257230956) (lf 16711885001) (lf 16711885001)) (lf 114852675792889672658419804)) (node (node (lf 319523) (lf 6715371534432717832222) (lf 319523) (lf 319523)) (node (lf 70922862567481) (lf 8707628891700623392780) (lf 70922862567481) (lf 70922862567481)) (lf 6778560549) (lf 3473695))) (node (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (node (lf 105015105904783) (lf 927840487606960180) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306155323533) (lf 9002857866071852417044) (lf 130306155323533) (lf 130306155323533)) (lf 132507192090831)) (node (node (lf 7600842271574581174410) (lf 16107462768) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1499191) (lf 14966423564) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 11408965674) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 134706483601589)) (node (node (lf 1253401) (lf 1080947481775046680) (lf 1253401) (lf 1253401)) (node (lf 68723839311925) (lf 76974940848136) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810635) (lf 1062952873400696888) (lf 1810635) (lf 1810635)) (lf 9445881521099733975230)) (node (node (lf 1026919682161262724) (lf 864777998195752990) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 855760899175546892) (lf 1613893) (lf 1613893)) (lf 16040911047) (lf 3162419))))) (node (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 116558836432926) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 9002857861673805905932) (lf 117111747322053) (lf 117111747322053)) (lf 16175128777)) (node (node (lf 92919001325701) (lf 3375481) (lf 92919001325701) (lf 92919001325701)) (node (lf 131403384938639) (lf 139650057355316) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 9003074038853966594068) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203907735759)) (node (node (lf 1140973581) (lf 1597564) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 1153044109549633548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 129753781469226) (lf 121510330671253) (lf 121510330671253)) (lf 1117027414004498644)) (node (node (lf 84628054252196339615170568) (lf 918821190502694940) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8389107765) (lf 6936615357632695353352) (lf 8389107765) (lf 8389107765)) (node (lf 1826971) (lf 1071961172301299768) (lf 1826971) (lf 1826971)) (lf 70927023841401))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 9150449844055423057960) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486430125394151096454) (lf 130851414065166) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1117024664420122792)) (node (node (lf 10403045515) (lf 3383707) (lf 10403045515) (lf 10403045515)) (node (lf 16308936883) (lf 927847084676726848) (lf 16308936883) (lf 16308936883)) (node (lf 113813078204559) (lf 129753378816036) (lf 113813078204559) (lf 113813078204559)) (lf 1974385)) (node (node (lf 114358941237388) (lf 112159850332176) (lf 114358941237388) (lf 114358941237388)) (node (lf 35737953558553) (lf 1099000915631702052) (lf 35737953558553) (lf 35737953558553)) (node (lf 974871) (lf 103366038880306) (lf 974871) (lf 974871)) (lf 17114783975)) (node (node (lf 1269899) (lf 12080021532) (lf 1269899) (lf 1269899)) (node (lf 11732417495893667069982) (lf 1152996279987929096) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 778319) (lf 9445804925813288452156) (lf 778319) (lf 778319)) (lf 141304291786944))) (node (node (node (lf 11074183301) (lf 3457359) (lf 11074183301) (lf 11074183301)) (node (lf 4093992997) (lf 98967723868206) (lf 4093992997) (lf 4093992997)) (node (lf 1663051) (lf 91269397528596) (lf 1663051) (lf 1663051)) (lf 9224444023324234301610)) (node (node (lf 112159850864778) (lf 107215269134364) (lf 112159850864778) (lf 112159850864778)) (node (lf 64324987412501) (lf 116561923440716) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843418129) (lf 8707709969688055742500) (lf 62127843418129) (lf 62127843418129)) (lf 17248952557)) (node (node (lf 83418980840616371656237060) (lf 6641611576436974796824) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 94300641436780481776877592) (lf 14966980688) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 9076798002143725928598) (lf 130854501072956) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17249018073)) (node (node (lf 2080612377) (lf 1117004865827602460) (lf 2080612377) (lf 2080612377)) (node (lf 17114325167) (lf 6936714439023520940044) (lf 17114325167) (lf 17114325167)) (lf 1892515) (lf 3424537))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 9150404814656219037748) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082885) (lf 8707664924895688933396) (lf 114912724082885) (lf 114912724082885)) (lf 130307833233612)) (node (node (lf 113811198713999) (lf 13087719478) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702322573477) (lf 139654083887216) (lf 134702322573477) (lf 134702322573477)) (node (lf 1080978823360086160) (lf 140748629475366) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 68727329415253)) (node (node (lf 3691241495) (lf 109961363914776) (lf 3691241495) (lf 3691241495)) (node (lf 12013887643) (lf 950367286131720252) (lf 12013887643) (lf 12013887643)) (node (lf 761931) (lf 846774590507515954) (lf 761931) (lf 761931)) (lf 2089087)) (node (node (lf 1400995) (lf 98966650126366) (lf 1400995) (lf 1400995)) (node (lf 12953567420) (lf 107761535320076) (lf 12953567420) (lf 12953567420)) (lf 16443613413) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3178809) (lf 1597573) (lf 1597573)) (node (lf 100616656707719) (lf 136350046027806) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377247941) (lf 8781713105571002810380) (lf 125908377247941) (lf 125908377247941)) (lf 15503794345)) (node (node (lf 110512261177481) (lf 3473785) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176664260750) (lf 109963377180726) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854107422429315212) (lf 9002758795676143108132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203773485231)) (node (node (lf 5435957263) (lf 83572547584016) (lf 5435957263) (lf 5435957263)) (node (lf 105015642742935) (lf 1071979316391034894) (lf 105015642742935) (lf 105015642742935)) (node (lf 8117540287063797563540) (lf 801734195918815274) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1103514964915290292)) (node (node (lf 972861642219094152) (lf 819747494782369820) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12886450356) (lf 6936714436824497684488) (lf 12886450356) (lf 12886450356)) (node (lf 2056395) (lf 1099008059235991608) (lf 2056395) (lf 2056395)) (lf 70927023808577))) (node (node (node (lf 1409392645) (lf 3375433) (lf 1409392645) (lf 1409392645)) (node (lf 1333096278779002888) (lf 112161460944936) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 99135164195684672269221896) (lf 8707709957593427836942) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1117024664285675688)) (node (node (lf 13624500363) (lf 3506559) (lf 13624500363) (lf 13624500363)) (node (lf 16308920467) (lf 131954281152576) (lf 16308920467) (lf 16308920467)) (node (lf 8781650092566125297806) (lf 801730897383931940) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 70926084186193)) (node (node (lf 3422724115) (lf 131951059927056) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 14161362986) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777863) (lf 12616958008) (lf 1777863) (lf 1777863)) (lf 2039929)) (node (node (lf 4093878285) (lf 12214255644) (lf 4093878285) (lf 4093878285)) (node (lf 12953575583) (lf 9445669789237164769288) (lf 12953575583) (lf 12953575583)) (node (lf 2089183) (lf 9445804952201567518828) (lf 2089183) (lf 2089183)) (lf 3252619))) (node (node (node (lf 1006706695) (lf 3391829) (lf 1006706695) (lf 1006706695)) (node (lf 7315365931) (lf 109962840309806) (lf 7315365931) (lf 7315365931)) (node (lf 15772262603) (lf 8707628896098669903892) (lf 15772262603) (lf 15772262603)) (lf 68727060930661)) (node (node (lf 43432789811215) (lf 1597468) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638464533) (lf 139651667968076) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595533) (lf 8707800041680603316260) (lf 132505178595533) (lf 132505178595533)) (lf 1153054011731837136)) (node (node (lf 99516071190661) (lf 6715425574329711493144) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819341467) (lf 15973736558) (lf 12819341467) (lf 12819341467)) (node (lf 5973385241) (lf 134153170223166) (lf 5973385241) (lf 5973385241)) (lf 17114816747)) (node (node (lf 4362330137) (lf 116556554731548) (lf 4362330137) (lf 4362330137)) (node (lf 140200551833759) (lf 9445471633052583362572) (lf 140200551833759) (lf 140200551833759)) (lf 1990851) (lf 3440925))) (node (node (node (lf 40134926082057) (lf 3309923) (lf 40134926082057) (lf 40134926082057)) (node (lf 61027123585063) (lf 105565196386356) (lf 61027123585063) (lf 61027123585063)) (node (lf 112713566560397) (lf 855765297222058004) (lf 112713566560397) (lf 112713566560397)) (lf 69826572574799)) (node (node (lf 96217938911367) (lf 1080971125838446656) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460757) (lf 1144050653250683000) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728707) (lf 1071947978161717286) (lf 1728707) (lf 1728707)) (lf 66528305913909)) (node (node (lf 12282175639) (lf 113259898847256) (lf 12282175639) (lf 12282175639)) (node (lf 1126004373065187482) (lf 1071979319612260414) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1007699) (lf 1098976173398360114) (lf 1007699) (lf 1007699)) (lf 115457138711704186097745982)) (node (node (lf 88255274414891845003001860) (lf 100066161770526) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17181450430) (lf 134149814779916) (lf 17181450430) (lf 17181450430)) (lf 16443547813) (lf 3457321)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 7600842277067709333544) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670172895966150788) (lf 8707601871202370748430) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16711983305)) (node (node (lf 7379454317793297612932) (lf 3375485) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11289920813158069854242) (lf 131953610063926) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 100949364644900102929465414) (lf 8707628904894762926116) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 131407143362735)) (node (node (lf 5435957257) (lf 1143993478645252112) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220161174) (lf 1098994317488193556) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 729171) (lf 1153014971685601322) (lf 729171) (lf 729171)) (lf 8121147447)) (node (node (lf 118757524668552) (lf 810743593928343580) (lf 118757524668552) (lf 118757524668552)) (node (lf 69823350956087) (lf 93467615510536) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820749) (lf 8707718990081450033212) (lf 6241820749) (lf 6241820749)) (lf 70926889525313))) (node (node (node (lf 4630814725) (lf 3244363) (lf 4630814725) (lf 4630814725)) (node (lf 11342749833) (lf 116559507521576) (lf 11342749833) (lf 11342749833)) (node (lf 14027399367) (lf 738671706507608084) (lf 14027399367) (lf 14027399367)) (lf 16846266603)) (node (node (lf 5167521805) (lf 878307490117713936) (lf 5167521805) (lf 5167521805)) (node (lf 31339638579237) (lf 1080969472007602240) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523156041) (lf 9002812838871671652388) (lf 44535523156041) (lf 44535523156041)) (lf 1657395039200723024)) (node (node (lf 7748434236364146507923) (lf 783709901133414424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638497305) (lf 1728568) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023635) (lf 15838576696) (lf 2023635) (lf 2023635)) (lf 113643749955258445950812216)) (node (node (lf 4228112399) (lf 954868679756480540) (lf 4228112399) (lf 4228112399)) (node (lf 140200686117047) (lf 8707529812508821061644) (lf 140200686117047) (lf 140200686117047)) (lf 1892581) (lf 3211529))) (node (node (node (lf 9597689991) (lf 3539285) (lf 9597689991) (lf 9597689991)) (node (lf 7315169293) (lf 136351119769646) (lf 7315169293) (lf 7315169293)) (node (lf 15772246155) (lf 103364025614356) (lf 15772246155) (lf 15772246155)) (lf 7584194637)) (node (node (lf 87420906365067) (lf 878307491728326696) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325524299813) (lf 13825441870) (lf 64325524299813) (lf 64325524299813)) (node (lf 132505178595473) (lf 93469628776486) (lf 132505178595473) (lf 132505178595473)) (lf 16846332147)) (node (node (lf 810731505810817156) (lf 7084369463003828371480) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16845873331) (lf 122607492333618) (lf 16845873331) (lf 16845873331)) (node (lf 14564368585) (lf 130855843250256) (lf 14564368585) (lf 14564368585)) (lf 70926889558125)) (node (node (lf 4362313745) (lf 17046683676) (lf 4362313745) (lf 4362313745)) (node (lf 4362592317) (lf 93467883945996) (lf 4362592317) (lf 4362592317)) (lf 7315693637) (lf 3359007))) (node (node (node (lf 84122371432583) (lf 3408241) (lf 84122371432583) (lf 84122371432583)) (node (lf 105015105904807) (lf 112162266251316) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912724033677) (lf 1153002877057695764) (lf 114912724033677) (lf 114912724033677)) (lf 69826438094895)) (node (node (lf 6420178585566483398790) (lf 13826023502) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1098981675319574676) (lf 950340894631034892) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 64327135043605) (lf 8781496947082539794470) (lf 64327135043605) (lf 64327135043605)) (lf 112434676543674628493180980)) (node (node (lf 12282224791) (lf 136349643374616) (lf 12282224791) (lf 12282224791)) (node (lf 1548349) (lf 1153052361456877678) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 9445579740334361378866) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358887615)) (node (node (lf 1026919682362613922) (lf 7822284265248361283614) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1614019) (lf 8707664920497642422284) (lf 1614019) (lf 1614019)) (lf 2023655) (lf 3440943)))) (node (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 98967321215016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893181639) (lf 9529917454) (lf 13893181639) (lf 13893181639)) (lf 16712081577)) (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 1144014369366966326) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644899552838074382) (lf 103365099356196) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8855513644349823500462)) (node (node (lf 114908697043081) (lf 98965710602256) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772813353) (lf 116009483042852) (lf 31339772813353) (lf 31339772813353)) (node (lf 680007) (lf 9445579735936314867754) (lf 680007) (lf 680007)) (lf 16712130791)) (node (node (lf 10671579283) (lf 1144009971319816220) (lf 10671579283) (lf 10671579283)) (node (lf 34638307647519) (lf 129751499767816) (lf 34638307647519) (lf 34638307647519)) (node (lf 6241755165) (lf 8707800054874742849596) (lf 6241755165) (lf 6241755165)) (lf 141304358904001))) (node (node (node (lf 13221568645) (lf 3457357) (lf 13221568645) (lf 13221568645)) (node (lf 11745452171) (lf 139649252048936) (lf 11745452171) (lf 11745452171)) (node (lf 13490495625) (lf 8707601874500905631764) (lf 13490495625) (lf 13490495625)) (lf 16040943819)) (node (node (lf 112709673787525) (lf 878307490654584856) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538661834773) (lf 116561655005256) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523123217) (lf 936838887815708708) (lf 44535523123217) (lf 44535523123217)) (lf 132507192107217)) (node (node (lf 46732801155093) (lf 10200776728) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023593) (lf 14161526846) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826967) (lf 104466221613116) (lf 1826967) (lf 1826967)) (lf 16712130805)) (node (node (lf 999903581552459926) (lf 105561438289948) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 6125057699778824273932) (lf 12819292335) (lf 12819292335)) (lf 1876131) (lf 3326221))) (node (node (node (lf 10134610055) (lf 3473751) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973654683660) (lf 9372026949020989390894) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 100344827939109294114947140) (lf 140747421515796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1080994218402152652)) (node (node (lf 96216999387271) (lf 13087653934) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593222676) (lf 14228095060) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132505178546321) (lf 104464745218086) (lf 132505178546321) (lf 132505178546321)) (lf 16846315699)) (node (node (lf 954862087049461892) (lf 7822284261949826400280) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819259547) (lf 116011093688376) (lf 12819259547) (lf 12819259547)) (node (lf 14564270233) (lf 140753327095916) (lf 14564270233) (lf 14564270233)) (lf 114852675792889672658419772)) (node (node (lf 352291) (lf 7084306415907579953182) (lf 352291) (lf 352291)) (node (lf 8657575997) (lf 97865930522636) (lf 8657575997) (lf 8657575997)) (lf 1941733) (lf 3490079))) (node (node (node (lf 110511187370119) (lf 3506545) (lf 110511187370119) (lf 110511187370119)) (node (lf 131404458746027) (lf 116560312827956) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306960629957) (lf 9445579723841686962196) (lf 130306960629957) (lf 130306960629957)) (lf 132507192090799)) (node (node (lf 7600842271574581174406) (lf 16107724912) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34638441930803) (lf 950362884863918092) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974726246480931749908) (lf 103365502009386) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 136905641205973)) (node (node (lf 1677893641) (lf 1116976278794076184) (lf 1677893641) (lf 1677893641)) (node (lf 4362575901) (lf 6936606350433440595976) (lf 4362575901) (lf 4362575901)) (node (lf 2056413) (lf 1098981670956531768) (lf 2056413) (lf 2056413)) (lf 9445881521099197104318)) (node (node (lf 1368103) (lf 9371810767442782191646) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 1062926485121597452) (lf 46734412161093) (lf 46734412161093)) (lf 16040911015) (lf 3227955))))) (node (node (node (node (node (lf 1138821) (lf 3408183) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 9150539910550412492830) (lf 100617059377319) (lf 100617059377319)) (node (lf 112713432342661) (lf 9445579719443640451084) (lf 112713432342661) (lf 112713432342661)) (lf 16175128745)) (node (node (lf 110511187370117) (lf 3408249) (lf 110511187370117) (lf 110511187370117)) (node (lf 855780147877691534) (lf 105565330604086) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8117504253868195217548) (lf 9445831925420820168724) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140203907735727)) (node (node (lf 44531361898509) (lf 17046683683) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407757334) (lf 14161133582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206549) (lf 130853293113386) (lf 134705007206549) (lf 134705007206549)) (lf 1117027414004498612)) (node (node (lf 84122774184073) (lf 10603446300) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570810909) (lf 6936642379230459625480) (lf 68723570810909) (lf 68723570810909)) (node (lf 1728715) (lf 1098982770468175928) (lf 1728715) (lf 1728715)) (lf 70927023841393))) (node (node (node (lf 1409359877) (lf 3260741) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 864783495753891880) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 140747018862606) (lf 1646665) (lf 1646665)) (lf 1080990369708572840)) (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 133602810945683) (lf 116561118134336) (lf 133602810945683) (lf 133602810945683)) (node (lf 131405532717199) (lf 130852890460196) (lf 131405532717199) (lf 131405532717199)) (lf 70926084202605)) (node (node (lf 114358941237384) (lf 9150503874056812068880) (lf 114358941237384) (lf 114358941237384)) (node (lf 66524816023607) (lf 1153044111160246308) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038938879508502) (lf 129754318340146) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114783927)) (node (node (lf 1946378261) (lf 1116991671687872540) (lf 1946378261) (lf 1946378261)) (node (lf 11732696719620923899950) (lf 7231970428395444469768) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1040479) (lf 9445831947411052724284) (lf 1040479) (lf 1040479)) (lf 1157564758855909568))) (node (node (node (lf 13221666949) (lf 3490127) (lf 13221666949) (lf 13221666949)) (node (lf 2885984269) (lf 100067235512366) (lf 2885984269) (lf 2885984269)) (node (lf 5302231115) (lf 93468420816916) (lf 5302231115) (lf 5302231115)) (lf 1941613)) (node (node (lf 112159649513604) (lf 286748) (lf 112159649513604) (lf 112159649513604)) (node (lf 33538930286629) (lf 131955086458956) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843385361) (lf 9002857874867945439268) (lf 62127843385361) (lf 62127843385361)) (lf 16175177937)) (node (node (lf 99516071190675) (lf 6715398552731947221016) (lf 99516071190675) (lf 99516071190675)) (node (lf 94300641405253634983526424) (lf 15839420524) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1777753) (lf 134153036005436) (lf 1777753) (lf 1777753)) (lf 1153058410315284696)) (node (node (lf 2080612369) (lf 13825064988) (lf 2080612369) (lf 2080612369)) (node (lf 17114325151) (lf 7010501415318493364236) (lf 17114325151) (lf 17114325151)) (lf 1990891) (lf 3490073))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 819754096549871668) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323595) (lf 9002812830075578630164) (lf 130306155323595) (lf 130306155323595)) (lf 131957302001868)) (node (node (lf 96217938911371) (lf 12885426211) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573461) (lf 16644014200) (lf 134702322573461) (lf 134702322573461)) (node (lf 1080978823225868432) (lf 846767993437749286) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 68727597867093)) (node (node (lf 10268893331) (lf 112160387203096) (lf 10268893331) (lf 10268893331)) (node (lf 16845791403) (lf 1062965523153518652) (lf 16845791403) (lf 16845791403)) (node (lf 1007709) (lf 855781789896474674) (lf 1007709) (lf 1007709)) (lf 70927023726655)) (node (node (lf 1466531) (lf 9150395795362336374814) (lf 1466531) (lf 1466531)) (node (lf 140750441922748) (lf 114358605185036) (lf 140750441922748) (lf 140750441922748)) (lf 15906676933) (lf 3309863)))) (node (node (node (node (lf 1138823) (lf 3277113) (lf 1138823) (lf 1138823)) (node (lf 127005875314855) (lf 10604216350) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289221) (lf 9445795892225754628108) (lf 117111747289221) (lf 117111747289221)) (lf 16712081637)) (node (node (lf 110512261243017) (lf 3506553) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176664227982) (lf 112162400469046) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854109071898083468) (lf 93469494558756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 131407411798191)) (node (node (lf 1140957193) (lf 783705503086903312) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322663) (lf 14161182740) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 9002812842170206535722) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1117027413064843444)) (node (node (lf 118757524684948) (lf 864783491727163420) (lf 118757524684948) (lf 118757524684948)) (node (lf 1564735) (lf 7231862342004387381256) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 1153051255569743928) (lf 1663131) (lf 1663131)) (lf 70927023743041))) (node (node (node (lf 2483134469) (lf 3408201) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 113260972589096) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101460473106039095304) (lf 6272631656766815633428) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 1925227)) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 136352327729216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092566125265038) (lf 6936777502612443775012) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13577380161132323242064)) (node (node (lf 10134659219) (lf 136349106503696) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542185) (lf 14966669354) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023641) (lf 12751192120) (lf 2023641) (lf 2023641)) (lf 70926621122617)) (node (node (lf 33537050976269) (lf 1116992771199516700) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114341567) (lf 78074720927756) (lf 17114341567) (lf 17114341567)) (lf 1826975) (lf 3318163))) (node (node (node (lf 2617319431) (lf 3424597) (lf 2617319431) (lf 2617319431)) (node (lf 7315218445) (lf 113261375242286) (lf 7315218445) (lf 7315218445)) (node (lf 13758980235) (lf 9002776801278559600660) (lf 13758980235) (lf 13758980235)) (lf 7584194661)) (node (node (lf 43433863553039) (lf 10603487262) (lf 43433863553039) (lf 43433863553039)) (node (lf 64325255864357) (lf 116562057658446) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858316945) (lf 9003074047650059616292) (lf 114912858316945) (lf 114912858316945)) (lf 1990771)) (node (node (lf 117108257235077) (lf 7084360455804573614104) (lf 117108257235077) (lf 117108257235077)) (node (lf 16845889725) (lf 16376291444) (lf 16845889725) (lf 16845889725)) (node (lf 8120901705) (lf 129755526299716) (lf 8120901705) (lf 8120901705)) (lf 2089211)) (node (node (lf 4362330129) (lf 16107044892) (lf 4362330129) (lf 4362330129)) (node (lf 140200551768223) (lf 91268860657676) (lf 140200551768223) (lf 140200551768223)) (lf 1990819) (lf 3473693))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 61026049777679) (lf 9150449850652492824628) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 936830091722686484) (lf 130305886871693) (lf 130305886871693)) (lf 69826572574767)) (node (node (lf 113810124955783) (lf 13423370312) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322458773) (lf 14161084424) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 1153012772662345766) (lf 1990867) (lf 1990867)) (lf 68727329300565)) (node (node (lf 10671546515) (lf 116558433779736) (lf 10671546515) (lf 10671546515)) (node (lf 1126004373065121946) (lf 1062965523690389572) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1007691) (lf 1153019369732112434) (lf 1007691) (lf 1007691)) (lf 115457138711701987074490430)) (node (node (lf 99517145063557) (lf 819742001921966110) (lf 99517145063557) (lf 99517145063557)) (node (lf 17181450428) (lf 140746884644876) (lf 17181450428) (lf 17181450428)) (lf 15369543845) (lf 3195179)))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 8486322024707362447522) (lf 95668786282536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 91268994875406) (lf 1630279) (lf 1630279)) (lf 16711983273)) (node (node (lf 7379454317793767399558) (lf 3391869) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92487031301390908245950482) (lf 136351656640566) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100948774286038799349235726) (lf 9445498667844487168036) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203773255855)) (node (node (lf 79724190736521) (lf 86871082516496) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107986125593821334) (lf 14161313828) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 729159) (lf 7010609518202224869418) (lf 729159) (lf 729159)) (lf 8523800631)) (node (node (lf 1269787) (lf 864786790262095900) (lf 1269787) (lf 1269787)) (node (lf 35738356146207) (lf 9127264264) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389369941) (lf 8781505966376422457404) (lf 8389369941) (lf 8389369941)) (lf 70926621089857))) (node (node (node (lf 9463472261) (lf 3375437) (lf 9463472261) (lf 9463472261)) (node (lf 92919873962120) (lf 131952670539816) (lf 92919873962120) (lf 92919873962120)) (node (lf 13490512009) (lf 6936714443421567451156) (lf 13490512009) (lf 13490512009)) (lf 15906726091)) (node (node (lf 5167620109) (lf 10939924496) (lf 5167620109) (lf 5167620109)) (node (lf 31339638579221) (lf 1116998269026631744) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843434573) (lf 9445534696641506197540) (lf 62127843434573) (lf 62127843434573)) (lf 1657395039200706640)) (node (node (lf 1220629) (lf 810731499300290584) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 1826872) (lf 66524279119913) (lf 66524279119913)) (node (lf 1728663) (lf 15972810808) (lf 1728663) (lf 1728663)) (lf 13872496543863466033208)) (node (node (lf 86441664369572064459407374) (lf 12885426204) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691307167) (lf 8781316788803793485836) (lf 106115691307167) (lf 106115691307167)) (lf 1925349) (lf 3260681))) (node (node (node (lf 10134560903) (lf 3359063) (lf 10134560903) (lf 10134560903)) (node (lf 7315365901) (lf 11677958190) (lf 7315365901) (lf 7315365901)) (node (lf 8634004080183119200394) (lf 129752305074196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8389501005)) (node (node (lf 96216999387275) (lf 11275624488) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325524299797) (lf 139651802185806) (lf 64325524299797) (lf 64325524299797)) (node (lf 132505178579145) (lf 6936741474914936373286) (lf 132505178579145) (lf 132505178579145)) (lf 16443662515)) (node (node (lf 954846693886673028) (lf 100065759117336) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12684976283) (lf 1062972119552196658) (lf 12684976283) (lf 12684976283)) (node (lf 16711885013) (lf 140751448047696) (lf 16711885013) (lf 16711885013)) (lf 70926889558077)) (node (node (lf 4362280977) (lf 131949717749788) (lf 4362280977) (lf 4362280977)) (node (lf 4362592313) (lf 6936741460621285212172) (lf 4362592313) (lf 4362592313)) (lf 7315693605) (lf 3408159))) (node (node (node (lf 92918464454791) (lf 3441009) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218744414351) (lf 918833288352202804) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960662733) (lf 7010609506107596963860) (lf 130306960662733) (lf 130306960662733)) (lf 110621361578709332567834670)) (node (node (lf 7600770206283894702214) (lf 14228414548) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9002857884217955877012) (lf 1004392886252634124) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632900) (lf 9445804913718660546598) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905641320661)) (node (node (lf 12282159239) (lf 10201563160) (lf 12282159239) (lf 12282159239)) (node (lf 4362575925) (lf 6051162634893771505672) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 9003074055346641010738) (lf 1827037) (lf 1827037)) (lf 140204310388927)) (node (node (lf 1026913085091496068) (lf 105563719991326) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630403) (lf 9445534683447366664204) (lf 1630403) (lf 1630403)) (lf 1892551) (lf 3457327)))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 100066832859176) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 103363622961166) (lf 13490512007) (lf 13490512007)) (lf 16174882985)) (node (node (lf 10403029131) (lf 3506557) (lf 10403029131) (lf 10403029131)) (node (lf 100617462112403) (lf 109964048269376) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405666967755) (lf 104464611000356) (lf 131405666967755) (lf 131405666967755)) (lf 9372026984762365821102)) (node (node (lf 79724123619464) (lf 100065222246416) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772813337) (lf 122606552809508) (lf 31339772813337) (lf 31339772813337)) (node (lf 974931) (lf 8707718980185845383210) (lf 974931) (lf 974931)) (lf 16712130743)) (node (node (lf 10671579275) (lf 819754091852234780) (lf 10671579275) (lf 10671579275)) (node (lf 69823216672815) (lf 140746616209416) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389369885) (lf 9445669817824467091516) (lf 8389369885) (lf 8389369885)) (lf 141303956250817))) (node (node (node (lf 10000375941) (lf 3490125) (lf 10000375941) (lf 10000375941)) (node (lf 15772016811) (lf 9372026945722454507560) (lf 15772016811) (lf 15772016811)) (node (lf 14564335817) (lf 8781388850795878055956) (lf 14564335817) (lf 14564335817)) (lf 16040943787)) (node (node (lf 79174300680324) (lf 10939990040) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325524299827) (lf 136352864600136) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843434513) (lf 1062939679261130788) (lf 62127843434513) (lf 62127843434513)) (lf 17248952559)) (node (node (lf 46732801187861) (lf 83571205439512) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023577) (lf 14966833214) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023623) (lf 107764756545596) (lf 2023623) (lf 2023623)) (lf 17249018103)) (node (node (lf 999903581552459918) (lf 1144019866924613660) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 6272631652368769122316) (lf 12819292319) (lf 12819292319)) (lf 1925351) (lf 3178773))) (node (node (node (lf 11208351879) (lf 3490135) (lf 11208351879) (lf 11208351879)) (node (lf 1351139265865875468) (lf 7084369478396991160372) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 100344237589254090412032012) (lf 801722101290909716) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 131957302051044)) (node (node (lf 113809185431687) (lf 12080930868) (lf 113809185431687) (lf 113809185431687)) (node (lf 103915996995749) (lf 139652204838996) (lf 103915996995749) (lf 103915996995749)) (node (lf 1080978823360118984) (lf 114360350015526) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 9224480056519836713138)) (node (node (lf 954862087250813060) (lf 105563317338136) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16845889715) (lf 134155384815672) (lf 16845889715) (lf 16845889715)) (node (lf 16711884953) (lf 134156391448686) (lf 16711884953) (lf 16711884953)) (lf 114852675792889672658288700)) (node (node (lf 417827) (lf 92369580261406) (lf 417827) (lf 417827)) (node (lf 8657575993) (lf 9395699724) (lf 8657575993) (lf 8657575993)) (lf 2007269) (lf 3522847))) (node (node (node (lf 84122371432581) (lf 3277173) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384971407) (lf 131953475846196) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 9002866873271107174420) (lf 121509793800333) (lf 121509793800333)) (lf 140203907735783)) (node (node (lf 7600842271574514024582) (lf 16644333688) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 31339772796967) (lf 950367282910494732) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771141) (lf 104465013653546) (lf 134704738771141) (lf 134704738771141)) (lf 136905641205941)) (node (node (lf 3825410069) (lf 783713199668314140) (lf 3825410069) (lf 3825410069)) (node (lf 8389140541) (lf 7231754255613330292744) (lf 8389140541) (lf 8389140541)) (node (lf 1810587) (lf 1153024867290284088) (lf 1810587) (lf 1810587)) (lf 9445881518900173848766)) (node (node (lf 30239724216359) (lf 109961766567966) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 1098955282677432332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577781927) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p33423 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49c04e80c7008600fc2218f0b8a820632784c86710a5210645288409e0f00dc05f4e7583ca39d2782c39f1de93c0e74b8e4a8a37146c28c83069e0313a42a5813f0dda166427d450b89d6142a333c4eb0ccd21e643d88789dff14c42a187469dfb0a747224efb872234ba350c7270d423a4271fc3c70b5a38fa77cc5af1c7d25662d7895899bb07fc66e4ef782d216bc0dd8193031e03540a38ec89deb07fc1834ef384e622ac778c87b0fed143e275850e912f1cd4189c313112d3bbe73188189b9f0dec69646a18e9e0f040d08ee906de1a846e74eed9d961cd276ac4e902763b52775c15302960082774c5af02ea06840e14ee78896164a772c14900413b8e34387a89dc305340104ecf8b2e3b3a189c899110d0c46188854306253b7e3e88867113d3b3e38984e90a961b9c7674edd82da3b6e2ac818e9db315f42bf836c9daf13a476ac6e709f538d61e08e349da70f047374ed1811636f2767c4fb109b213444c8ecd910e1cc2765cdbb110d3b2603f8075004139662d78e589c73064c0c780391c713b1e3898e569d8b1d247344805914a2012761c68d1d793b0673988849d7f106442bc8a510ae149a75ec7210e4a174a40fc821103d3aee455884590f6211275cc54b0b3e13a4373875f035613ea75bc1691d4d3ad62d783c712b1143e0a8850e9d6337147584e7d8b4e0e8c73e4eb389de164a758c3bd06da0dbc1558e669d5f2e3c0104ead89aa12ba755c71f0e8d3aa62f181f49d4f16bc7534e398b5e0ecc71c8055038138e62d783b31cf638e40ce80209d4f0eb44ac4db381ca36ca3efc8210fbd3a9616a8cb69013222c40447c591161f12751c71d0e32174a750c899112e1d82723ce4711453a7e34284a89d3b1d343a585d29d3700fc0aa8e99802e031a74bc4ef0e961b7a74ac5dd0c4d3a4e1358d449d2316b43a783c70f013a3e27585a10a1d3a36275850e8a1710142854e8b8bba197a04cc4eb0a15025e04b80050131392e3078e4a9c0717cc2ee8e029d131a3434985d29d0f1be437f85d29d0b0a741b44e83853a0db2740c6790cfe174a73fc55f031d39f6337876c9cf716bc1d98175037939e62af8e489cef067c06a81ba9ca7394c4264e758c72090a739c8a51145390e1c08e429ce31c7c0ba8e6f853a0c52736c5a70e2e0e543b54e6b834216bc4ac836d02de05d41574e698b4e1c5c1d0876a9ccf08fc2e94e658e2e0e5472b4e639132225a730c89b1cb613ea72fc84f0ebe222c44d4431886239764268899105d396e445884e9cb30efc0ba89589caf169c3a487891c861dac72ac8971ca722644534e518e9e1c6c2d6879b075e1dea727c169031d39362f987789c971c6c2d686030ba61d3433c87789c9305b40c747dd90ce1f723e5c8990f95391e45288169c8b05b439383149c871e24720c7490ebd38fe0b4895888ab069422a85929c7b1c0471dc5570e8d38e60cf81bc8ccf1684202850c8c03028413c86668bff18042ff85449c6f18fc34d4e358e9e38ce393877a9c03078c3008e009c6300fc06347c790ce1f1a717c0a1017d38b601f8b8f017d38ae2a084429c5317ac284870e9c4f17743124e238bf2388a064c5e50cc903160628007019138962af8190891f17f431f848f0439388e02f821c9c43150c0c84e1f8bd61c1a70ec0f51c3701742a24e198be61a6a70bc3f108b6100a70ac593171e11b40634e13800a03d2414c8651051384623784830b25383e0998e0d807e0552705c47f0b2538262fa85d2883f107c010440187e213d420045058a0a0572703c5df0c4d3816023850902b9380e35c86269c03019410d4dff8c66197a6fec1a5034600823d5c3b50d35000e3d580029bf709dc02f82430b7e08726fcc1a306d937a62f986bf1bd137de2f4865e9beb120c3324df38c82164a20ac3f5090210526f8c1e1008a0ba40fd446b88fa11ac2c947fb91221fea440c58d09151ebe3d788809bdf1d1439f85449bdb0fd420a4deb80ca15126f4c7750d35379e2f986269bcb17cc312487f90de21fa6f1c1e1008207ca6f0c05f04311f8e44887e29bbf18d431b85929bbb05dc18c4ddb83c217b436b81fb00120aba6ecc7410e0d1fbe44987ee9baf0fd402485ef08211f0e1fa80490bde104a3d7c7af0f8537562ac8192891f003c1214489891e15ec2444dd3889e122a6e8c1e1009217bc0fb486b808202fa3d6c7ad10d616ca6e7c0a70ccf18fc12146638cc616dc33347d5914a1f5207ec5f30c4503ee07d800f01f9373611b85e30c4520ce05685928c5b2224445881a8c5721ec419443b8c5a16d43154433887610cc2a24dcb8c7e1a726e4c6410485371e1b88dc58ea61d442e94dc3833e00826e0c63d0c76164a6dfc55d032136f62ae81929b7722644264db9909e222c3e6445f888e117a423c45309611ec63d888469b6f0f0c1df8a469b6b05440c84db38b56107422584cb095536c63a7877c9b5f112c24246a18b5a1c9c3a7878104fe0dba34fc6a10b7e1a7a5e4c55f03250dae3ee886711590656321859283170654298818a86d30dac2c88368951305bc0ce81c294cb0a1410e49618bbe188a4acc1a10379254e2a9832d0e690cc64a9833115120c7c537495392c2256418d895286630cc41928a64971f027c051859296ff172c2db804503f500be09982ae804b0094017802916fd00965e48025171d) (ReplayFast.packedGroup 6 0x82411b4ff78c66174a42fc85f10520ffa7fac63f0ba53fce11f836e9fe3354427a8c5c9fdf1a4434585d29fdb179c2084feb8a861dea7f4c19f01d206ea7f3c4250a893f9609f8c7c9fc7213427b4fe182ca3b1438b885b11513f7e2e087069fbb1b543834fdb813a02fa7ecc3210e693f5e3a787809fab10742544fd382da064a7e8ce7711113f3e2b784609b9709fc6e54fcd888e15d27e5c7190dbd38862978e209f93163c2454fc788323a7a7e2c0df004103b60e180e781ce03b4010429980be0a626d7c4cd1b5d3f0e044818a9f831c6c3bc4fbf8112064a7dec2ab0dbd3c2e2968f0a9f771c5c7ad4fb98c2e174a6f6c5ef1bd93ede2a181929f6b05a40c94fb381a606da7d8c6330cc13ebe1e681bc9f5b0ce439a443187fa16542188f1c9f573bb427d4fa982c60c7c0c24fa7808610427d2cf390eb53e8e24a8ebb0ed13e8604e80c29f3f150c0de4f9d8e4e0f343c04f8f8f221d243898f8e9f370f1c7cb4f99802205527cbc74f0ef53e5642287da9f2719bc3b64f918e921da27c7c66d0ed13e3601e803709113e2e01f80be9f131c8c15086de9f0f15bc3b44f85847a0dba7c1c5d31f03114433d84a89eff154c19c8f309efb1d2438987689ef70d9c2c94f79802e05527bbc5df12c23dd62e08704894f1a5c25644579b82129c22b4f21865a3c827b9c44f090d3dc620c84969edf179432f4f6d889a164a7b5c09d018d22460bb88909ed31d243ad4f679d7612527b2c3fd1e3a117441e8850974705f45d14f6389323aec3b64e5d8b2a0ff472e8f1c9ec31254357887d8f6221f27afc16f00413d763898f5b8e921daa7acc1a103753d5e2f584109eab112c254470f8ce21262384c70f0b721c227a9c16f02693cfe2f084109e33081c1474f05840e0c626eec20d1bb93b3e05080c69d5b3ab43984ecb809217bc0fd4ead8a4210aa74fc4470929392e14e83109c8715bc3b04e17889612aa6fdc66f073e1dba6dac207062129963a48e7c914b00e401e850c80b7016c2a24899881a0262449c0450a2122460b88020911712dc328845d092a210441b48898ab23c6243dc55f1d9521c638b8f0490df1e2c767486d8f32392a434c2d71e7d219e2688e9e90cb16ac75648638b3e390a410c1e51bf51dc62ea8e16891f0794247429b8ab236d214cc1e314c9077e0ef829a852f077c14b429583be0a5211dc1df0531080e0ed820283bb077411d43ff87e20ffa201c3f10805125e2d2849689f713a427d44f789d213da27ec4e909f91dae2d3876a836f16a40db476d8b4e1db23b4c5a70ed112762d387708937169424e44998b4a126a24ac5a5092907b62d2849883b307640f648039042200a42cc86710b11f4643387d0904b224c412483d90f620f23f9c87b0fe51fb643d87ec90b7222c42d47eb91161faa430c88b11112006445880090bb226442e4839913220e23ffc8990ffd1fc644c87f08aeb22942ba4815902a21c2415c81510551ee643287b8901f21bc40747c190de1f022d9c8910b65000e44880029023224440845b390d216ca42fc86d0b6515d6430857490bb218c2ba452790ba149a42dc85b0a4d216642f8526906b21642934449906a1122102c1db040937662ef8dd88a1715542d0850a9ea305a40de476f8b4e1dba4a9c71512a539362d68e4c9e4f15747934e2383c6388a6f0c1e31bc118060f286009bb70b946ed4dc983ca37226d8c5ad1b61211e2d5884683f707840fd41f983c207e2209c3f508251b7e27786de826b13c409a41f583c207d20fbc1e103ed07ce0f081f28437078c10d421d83c6087210cc1e30431085e0f18216842b078c10a451389d6144a286c4eb0a191446275851088af0fe422b441187ea1042255c5ab095510961fb84248487079412144ad8b5612b2254c5ab095112be2d584ae896316ac25847818b5a1e023bcc5ad0ef11df62d6877c855f079c157402f83ce00ba7a7c16d179107062d781c0837716bc0dd41bd8b5e06f23bdc5ad0ef51dfe2d6877e9dd30efc7744e978e423a5a544c5af15113d360b3818c838716bc0e14f4b8896122a7a4ce7700413d1e0708f4583420f0c0dfc5af037d3b0676087349e8713642214e4d8e4a39327a0c543031d3cfe16882d919713cf63a386f71c953c660c7819302923b2273bc5af1ced398621b854490a713d45a7484f8de2398241dc08b106305a46de44f99e3220c2231c54909d2167c32883fd1e7a13e4429884f10ce222c44f883b0ec206b42314f3d8b3e06ac0d4876108c63cee44f883f90ce20fa730c4e90b3e0e1c7304f399e12227a79bc5e30c4d3cd60b681909cc31d7c09f8e609d971c6c3a386f91c95397672e842a8e6f154c3738ed51d961cda799c0d501b6008276ac5530b3e3b52798c7130f0a1d242cf83870dd2225c3af4f2f82a23b72316c62d07c13aa60f08ea89e5b07fc66d4f2b9c8e0f82794c88b10611f4e41087d29e4f05a4045818c914707fc66c48838e72221445285a711461daa3fec8830ff93c960b485af01c2049c0dd807500fe06746e14f2386563c8638a87389c6716bc1e68e329e3f02f40104f1d89d213e278dc419085d1fde43d87f704e53c6644588769e2f07841794f158bee1512787c2f31e1e0bd277ec3c11df93c4e2ee85d29e23022c26e81269c6b16b471a4f0f808a07da74fc41d1d3d3c362ae808b0252)) (q (ReplayFast.packedGroup 6 0x17e402c821aa2930ea41f251478bfa085a8a2c05f0429450e15286dea28316b48a08ae50b5a1e5455951418f0e1e245564a5d94ba1e1c529513f8f12296289ec78514a93a0e2c285831d0544ee01c8092a25317e4894513996322cdc1108227043e2cac5188af0a26f016410c4a3f80b20852518c059143717e410c4a158b5616b450a8a31143528ce51d8785147128c62d585ad142a19c45194a158cde19b450a4a198b5616b451f8a190cea28c2038c04d00e144d63a08704a267109c26f5131944644bc4db853d0a56071c0e289211f7e257a897c5af13ed44b60ea8916a257073c0e48910a24f16bc89389dea253086400a85d2a24f07244c85125896a28ba891c0590bfa0862890c78f0f2a2baa102c04f0409447e3c98aeaa22716ac2d7809d2225445e13c9116a227045c889405180a209bc88c511d87b22cda88dc5f30b5616b431986b90d3144662f88202a22f16ac2d6863f0bfa1a8a88ac7470c063a1a87fc70121fd444e02a80f6a223277c4a181cb123141962fe8de09abf0b241668cc69a9b353468482691abd3e862ad855f0129362e0538277048535a613f824298bf35a462f82d3195935a615e82bb186933361db9064997b19d43b64c6f8dae0aba61dcc3b18de32f41608d68996300dc08b8fa098c70b3415b8c98987730ec63182cd196130ee15a82b7187532ce66682cd056e32ca666ccbf058235aa641cc83199a0b346c5510f80ae061c64846818d021084254510d8b42112c266865b081a12127aec7851eb9442e21e85e1007a104a87fc55f02a23a3c87f8510a2132acc7f5c9f71d6a0f1c7f5510782620294010510580be42e2881c55900fe053c0c6510197c2327412a8d42a1ff05b40c88411807a178421e8410a1fb18e42f48660a1f7010406350f983fe0e7c6745071941a41c44e850f7863e2a5a709ccab04a22fba68ccca904a22fb2060ce130181325631f9012992300e404a4bd7992a32445eb8249178932461278c90992b300c66282471a312f6e5ed824b04a232525edcbdb048a2f2a87ac007002e055a879c6b91c4d43c600d800d018d43be64f8d4b04a634f2876c03b21d717a40fb50e984f2085a873c5ed03e9200e3768802992309546484d2b9a5634ec15c82b7056a358c62e90511955200e780813f10aa200c16e50e5a0d2255a871c1c713c9438604290df80f6008286ec1eb1911436e67c8d270492326286cc01702b9435e5c7909f017d435686a90d7196a0b4461950d7859e0b3463350d59ada317c16c8caca1a72f741238c98a1a317a40fa50cf807e0572866c59d016e06c214cc5fd0531432e2fa872aa193011c01050c78efa1dfc3928e9c90b70eec799456b8ad6216a074c0ef01d20082862c0a10181430e0228512a1830114024850ca17f170c2e4869ca17b17cc31190bb8b6e1a7285cc21d0e4a17f43c04fff899a3ffa53bc6530caa29da85bc56f092942d60e0858f0a8212c280dd01b06d942ce36b90b18bca1c1a854c09921523a32857c5a10a2542b638385eb0a1942ae7468099026642a60238154a14f15f42bf836ea14b15040b984ab2147114c01046678aaa199a850c2430c7e18e4366509f807e010c2864f678cea10642238f6709393cce83f8f32a13b2e540be8c46a13708241434f339e66426683f81c1037e05cc6e150979d7a1dfa84ac0d701ba0082849c08100ee0082848c041208d423e04e80f89fff1a1422584a90c0e184c29f8ffea11b3a74761c77b1d861df2845c74f075e1e743bd5089875a0faa72ec4191cba10ac41788390352117a843c58d090942161d681a106d9420e0d081bea103108c06f84aaa0ff06740b781bca0fb0afc182507b89ba04a283cc9d30f0a27527a9c19d1ea541de0b78ea6a0eb1cd41898762a0e71e1456e5071838a25d2837c25518ad41b60ce8592a0d7111c0f6506983a2247a833c1d112553d7e0b98f5ea0cb03840df44638982118a831c3b701c2070275fc5a51d7d1cde38a8736a0c303cc0df4f9581a63e540db505f97da091c684505d8cae1d8254ec7150e262a7282dc6e90dce29f282cd05920b633f41288bd4a0b709141238be0a0b332745e0824b191d415e12282491a8541560978178a0a7351c5f6824b1a114146022904f8bda07ea826c54b0aa625ba21ac43f086a1512825c5f70bea1512218c4c1086141262a6854912c940d61228d0a9d4b40d48248ea51ae9412615f82c3199140d666990351b4d411e2f481faa08b038c0dd5043923a27940e58950a0830ff478e503f9e72390281ec6e91d831d24760876aa0771c4c38a8a9a8db71b6c017503995b61e1456f5037800e090a81ac2bb1af140ce2a586e70b2e3eaa818c6ed0dd225c2817c08f02da36f2816c6870efd3b661d4838b053a3b62815c6851ea9057e343877c82b3057c0048158a0531b9c39a50278bf20872812c4db0245408e155829d0e1940861d883e69ecb15247b2501f8cde1dba3d6c0a7004111263d684489043029c410501d81e612c280dc0a71b9140663a4884ea02f18fc13c8242a02b18e46fb4f959f2a1262809c0a10485404634484cd09593eb63748faca01f0ebc806c6871b61402e1d583e6a0131a14254500787721a5c3bf50058be63a72801c543038540061038ddd06220aa40104fff9d3a1de27fec0a704853fee02081fa8c33183430c85d29ff3) (ReplayFast.packedGroup 6 0x47162e183f70b920fe48e252638656298a930c32115313eae2a58faaa4bf2a6c1ce8a58a0f7022c83d4ded809237b292ece4d0c49496e2db85bf0c4907e602281f8a4b301148235257813a03d292ac3a9055d2dd610a821700c617fa50cca1916e93fe603b8ff8a4a70e8c1d08a46a4a318649284ba397122e8a928c2370bf22582927c3ef07ca0ebc3d0524d87de0f941da87a09e7f10e479f524b82660db2924c54b1dad491e2978531062949162db85c70e0d024602a8090a3a31d248e852438b6e171c3824b8982fe060c5c443418682254419b89429967084418c4c3d996631c461e82b518c94906393877ea3a347447ae523f8a56164a91ec207050d48ee36b921aa47317942f3851297472e8c6384ba598ea05f45d252378a96153c55e500f8f3a403a7e2c0d91f8948d63ce83eca467195c1c2875ca46307ac64e522f8bda07e281ec71320790d0619c8341143948b626a84ac92a717943824291865a1c54430880912a60c14370829105e948ae21184b0a4530ebc6d85227912a39cc76252258f3a38d27b4c6e70cae3da2911c3af1f2d488632b80b508c10f9e3ce83af07cd487e1dd87a09fb31c547ec521d80b2024a90dc5ed0e0d486625684b1083a139a419c5ad0e9e20cc1b7521783c20bc290ac1f105f1484e2978531233148461bd86e90ebd3bbe1f08eef0eb9483e002800701e93f3e3b085678ace3f3a906c6e90ca21d72725c3bd1c95482e30386131d39482665290571a0929ae90486e90dce29aa904ca710dda2aaa903c3f709da15127a6c55902923d32902d12b130d480e1518134a40314a429b818ca3ff32a48fecd5b0492342260ecbed09ea2eca249cd33183a124c69b51fb8b6e16fc314413582ce04d28fccd3f1942094c6a74f418a5e3d028fbc16b00cd47d60f381e3062d47ce69f8d4709ea315269ecd3b07b235221ebd1f307b20f5c69e51f39a5e0f5469651f180aa00dc04951ef878a46547718fd68e7705447e147338e66146439d506b8ede3aec83551ed82da3efa8f5c54b0dce1cea782c3cb0e4e05b478251e982d601f40c651e7823a062a8f2c3c312b1478e3938721055d41062ca9040a3c3075c488512983c644a2218c549086121ee3cc887aa29f07248a74a19942a28626fdc7171bf5477e0b781ba9abf0b446af4a658f0e2992790c5531e41475e2d691d6a32f17ac8cb4e6d8e9239b2879c5f321e543a62fe90e8a1f7028487d4faf82ea3eba433c5ad10cd1dc60188770891f09e4247505185de414274bc2a51d2d42de33690b70ed94776389876aa14712bc256842321453c6e14e81f103de3c6a776c7250e423a74740877c88af1b9c77684f68153164c05484569da71c9c76948978e26225c720488b888e166c44551db85f20bc436b8704a3b305a40c98e771d91475e27683f70abe1c6c2a251d58f3e0fba8e9c0890c4d397e3788e5f09f547464538e630eb5473e4538e631c8147362dd85c90cbd472e1fa85cd0b761564286809902a21c1a79ccf390eb947260c38544a38f435463982b51881471634d84b0a36b13748da51c387560f928e0c8cd038e22e28dfc1d1119946f60f48bd704a62f6a8ddc3610b2546e615a91b799f6092469a51ab8e4e46aa8dac3f507ee022c2ae8442a36713548d8c3f907ee40228d7c5570a1946b62af84ed07ee1c7c8d5c16d0a8946a61da8e44a347174c8d08901234623ac3c7890b0e3616b447584ed07ee46a42af854502d2462a8d4c8c103a623328c5d18b1199469e46091a5838a23328d1c5d32342240448287871ca2242a8d0c79112093c6e188820d041e37f46e2836c89f312ec78d84f90d6d467e06c8453095546763cc8fc0a3373ec432e86350ef13e962cb8fa509f5466610383bd0631465e28484129cdb1e247365195878a3e5a7dcc60b1f711d8e2f9863b0ba51d763ae85670ec5464e32986b29ad3029c31f8d68a3232cbc5a6826b1611454e520917515e24544898d13107c9454659d8b19048a2cba898c0a1225f0eac73a4e83801e02fa578cb3b1632094c5a44a41a25e3a0c5208af122962caa578d12f14822bc2897cb3f2261105602185e708293a0e520917516762c641228253165e2d240508e75077a3a0a33ec6830cfa174a520d153167e454459f8a41124244bc0e389b6a2a72cfc29e852b0bc607dc0229152961b16042bb8441087a121a066c0cd16194636002800701fd290629e852b1f7d28ce5198a40a2df028473a512783ce07941b84b3f967e2d4c1ef8b36967f45bc59f917f231a449a8c7c6450ba5463629d853d16562bc489c914b053a0ef418a516f87a645ba8c5c1c911a5462608e80bea30f391c3b751858016031a8c1c04121d546062db81f6a2cf459c0ec517f8bc645f602081f6a2ef0724508511d83a6250259fd11d15f62cdc1eb8b3f22fa2d241279176a2fb0f7c5a983d30b5a1b143d2517b8bf2085a8bcc6d1047545de1a58b2ea2eb2bec8b9cb1904a22cea8b8c2ed0e8d45be2d687a322db18743d2516b8bc608d48b4c03b03ed452e119914aa2cf1ee43f051658b7e19828b1c6cb024d45862fc9158a2bf274c2d7915d941e456e0e28976a2b31b147134af1966e2c641138af0a2af1104049515587620f928a9c18f22a344bc4db914f838a257a8a6c5f90435447688e8b3aa28345045584b2b966e2c641108b2aa297))) (q (q (ReplayFast.packedGroup 6 0x40ac55152ab8282145494c872d09b614e454f854f25961cec0a88a23150e4b647918715110a20147398ef51d8a292c9558ab28a73199c0a781510a714a662ac81411e5e05b48f69103255a29b45118387071a07cc91845398a1649cc29c520d82822a7a8f4d0811bf914e62ac85a109d6199c202808b253205242218539083e2e3c22787be9d5b4a844438e63241918ae19b8f30885b106425a842c8a2b4b2c0a0851512be4ab45508aa70b3e1b9c2a58ead155a18ac54f808b23d249765438715031604dc4268ed6a3d31b9c556862b153e3da60b68ed09d5b14540a08aa70a961b9c27492ad0b3e2a84965895f0b523da454381650e2a47a426e808b0aba1cc4756888507f6215c20b8442a3d31c5455386e715422a7c1fe8eac9ed30504965895f02da3da47688a9e9ed3152c37392ad0b3e06640a092cb12be1cb41fe84f710aa36ec72d87d3110e226c7b48a6d027e213c1c392a103621d2451180b11566022443e81289ed33bf47b48ab292734b2c0a0914f1271145696581410a2a257c9568aa114da15641c386e923d22ab4906889b10c24a8451191ed150e1cce1908732a3d3050428a8a6d0dd24b2c4af8aa123d22a1c92e88871cc648ca96fc05f043549763748fd90a9e4b7a8f4c6e9255a0e1c2cf81412596257c2ac84eb0e5a05b48f68a2323d2221444388411cc639043af8ab30ade16b439383c123de15147eb8a4b082e19a43428aa301a6126a8f4c3371e171ba43994e219e9a008228ad2cb02821cb471087a9255a453c39d8f2f15422ab496c8a23150e194438a8515110a22344028e7310f23bd47628a4b15660f146d886690d2e1abc25b8aa28a2b4ab48a7815102822a8471092cb1e5e4b6439d8a23150e480c47488eb0ab2167c0cc872d0f5216a496a8f230e662a7c28a86e1011647a474685111e1615f4204840b0042497455987491d8a229c42e84471546134c8cf4e21a596050439692ad229e1cec797815125b2288c54387152406388444292d525bf4b7454f4e21950e288c47488eb100a39cc7628ab31c423bd60b2839d1de94b7626e8f0ca5b7179c2f28098a5b3257c543873b0656288a710ca4b23de1a1c1e287251c4201d4764821b047a0a2235ac4bb0832034c33886b4a5a300fc0ab52cb838a4ab2960c06902514ab60a089b69c2f133c70b52a58b7e197a947c165036d47ae04481289ca73d7472992489b43194c6d05033876a0fb2814c5cb0cbd397e5ef824f19f51c3e20c870e9c370e1496048cb8b2e397a463c1eb19711efe26c8405090d1cd61c7837507c9115e0308e1a860b0154010414180064a9204dc54b2051000e8958003251e229c6dd81cd03924ab449e809b02a24b2a04dd28f115221844538e630e263f0c4c8833d013626b496a89c10282270c33391eb139505063a4929281373cbc72489cb0a8e40a2029c07f0315000e95492d1039a072495682b107a61cb42d481b3240a233446489ad118e232c4ea8715064e0e4c0b292d9139613a42a585970dce40cc22b8735026e00cc4428fc3100a215c4c88307060a014c0ff812d1336050490191ef0f7e3884001809b1d914b661c9832725b20dfc1f052d983924ab40d992050e7626440a8816507260c9c38a83d30e5a205c40d880510c20c1c96a81ff1382266c0458e2123dd4b5e78584dd08854b562a78f22a5a7136c09452d1a55207244ea8efd2559480e0d19202a59f0214966c14d0315460602080a12302090a965c1372492272a964c4db09113b8e39383cb1dc54b1e381840d0a254b1637d86dea58715040c952c18ca61d727e7c08d025120f602f80f48097102c452909f2182012a3e7c7cf0fa620f44508fce9f8f12d47e3528b9d124a2a958c2070e4e0f2c18c52ada55a4ac2924c59724914ab695283330dd24ab494788a9257f218439952ad8392275495881c9255a274a03cc4050aaa107c03c8442a55b4ab41bd86e9066607244d683930c5a1cca956c3330e5a4ab295ec55923d94aee6fe8592a573174c32c844d047e191295bc09d02514a662c6857d0a1610147ee85e5090921f671a92990f511ad635a887d09314ad611e8372a5671a5c9454e1f8a1a387c74652b1839226922b3c657016a159c949445d8b361d842b7845ca55f21e444e52ad83920f4c1e0872723de266c1cb8d2ea5573d048f7462b898218aa954c1c9254f073449e52a58392274a4a6c32706660cfc4a652a3864e0cfc4ad52a1866e1cca315c59507fa18aa613cbef173e040c613529f8f46362294ecfe320b62a0a94dc33d064e287a94cc7a30d864a5e39383c11fad18ae2a7862aa52b023c6df52938b360dfc82e4fe38562416c3768adc9d5b152c7f148518d1212b2315c4f710a236ec31588871d594a466e28592a51f0e6c7ae500d878a403220fc3f7083d297e19c832d14bd392e1038e4aa51b0d44144528b8e4e0f2c3c052898e4e0f2c8165287840e08da28ec51d10b94a1639387789cbf04f472f47358e2a0c9c39a52838bba188a940c687051549fe1cd8393153549f6373875ea4f71c943c04ee38ef63b8c3c05279805e0dc293bc72723dd49d6342922ca4e716f42e78706a4e301049174fdf8b6a3f7a937cd7d05a6330262fcc5f197235941608c6aa4db16ec2e68706a4d717fc10d51658b6a4592934c5c30b9a1cac9035267a096188a932ce23046d) (ReplayFast.packedGroup 6 0x10f485b4cb594ae29543c98a4a98cf3d641e842d3817e027c0dd40038f26000a15ec2bd225626dc0e38920857b0af489689f6857b48144c142bb857a0b4c6b982d50576319a15ed375057a331c1628cae857b0af416b8cb4a6eb30cc61b82bf188135ce1698c61058631ea169c2d905a60b046b95373941a283c3c28a1097b725e44bb878512e92f5e499878512612efe5eb8bdb04ae09345df5371800e07da102c2ff04094dbe2c881c2a6db1e2498250b78bc218a2830c3b720c11f9607184d50fc93e1e73988410cda3e1c0da90b69ee7015484747af82d2064c8ec811b033a06ea20fc16b01b606ea025c08b0aba1684202866709b2012c2218149083e02ec7b946f5921a07544af4143825a13d436881430f5e1bd2975c14325d6100a634cc69059a0b046b74c6998ea0ad4634536b8446339263ecc7d26d6310c15e8cb6a6d70b4c15d8c6898fb332463e82c11ae94da6173802ea6cf177c39e8706a6cb1e343cb8ae48b631e442d85363829a42529b0c1e103c608da756c59d0b3e2b2a2d8c6e91d590a5e1e381a11f2e36c42a18d69038508163f187fb040a16c414b535f8f0a1e44572535d877648d2883d10703794d6e2af91078326063c02a8039220d4d6601d81f2a69307fc50e51059f8602246f88236a20313c4275815c8fcb05a473b81bb024e067476441f985de07e21ffc3ff104a1f9285cd1012691400e05490029e3706843a78e911ad20dba6bed0b9220a05cc0e1450f8ab2143a107c3a91afa0a741b4831105e20bcc107820d1dd61c0c37d82410ba535f61d48f1a9adb35f465a8d73058e35b26bed359198e0ad46be535985660aec66053578e3e46629aac0e11dd13e1e4208e731f0d0fa61d983e8a15b15642d090ad1d1d4d4e0ff8272a6a312a4256842301e94d3e0078218a69b157c3a3534b8e1a46bc383409580b208bc04a4c35986a0b146605101a6962fa41289100a697094c12a8be0a69332945e0825722014d1e2ff8fe6929b0f4c4a68330a68b321c6c982cd19a54d0e0988154a68313ac277870ca03f0e6480f533f82d23d6299ec71506563bd299dc7270f013e1e24c81ed0a423e1a99cc54103754cde2ee8628a66b1a24978533382d20702998c74f0ef14cbe54f84c715594cb66358c7305aa30d277bcef7033a4762995c5191cad48ae32182429ffb18e47fe40f181e248aa8fac16d0e3e47d2945ce9d251547c630a86091d39415602e905491331bf42ab8898a3c3074c8f0415f8772057a7dec7231f7941062a49040a3bf045c8f850d7833a477a800c3bd20013c6e0f08f1aa14b13ac86b4d2b856234aa7b3c4b51ecd05be0b790a49fc3169c7f04e6b8a7239aa994c44d0c894c9e17293258dae1c323fbc7f70fb54c8e36586c509111a5634a84b0a6430f147eb531f8cd24bc298ec5ed0e194c6e1c292fca6331bc470d53178966122298ac5e3262701140fd53118c72197a987c5e50e194c363a887531f714c2e1fc83f509194c263ad82cb0ec14c1e3298385260b1d243b0530389e213bc15750b78ede148485b53018e921db2057c23d015d21c61948870a457112c91552ff899e048a0afc79d02bd4bf63298760a5f7155c7474a5fa12a048a4aaca5f129e0c844aa4eb1877a4b8475852f987463d7297bc44f015d4bd61258d0aa5e71234244844b09c9485e0f39216a5e30394977c4cf25db112c25652eb8f82209a974d12706de3f5c7448c94a5cf194c6d152e5899a44341fb8f54a21b13ac2d5844b099a1a048864ee78b563b9a971c40f0a1936be2d5844b099a1a046d7865b0cb23aca808c44b202136a66cf87591b514b86109828ea5b301ac21744cb8896132c7ea5291878a3b0a886d10d25213ace2e98dc51d65402622584cd20114b2e0d28592a55b425408f484d909a13ea715ce2b1da14a6642a87d324193abe29b816b1d5d49762108544a41b0e0c8665203866e1ce21b5c36b036d465e02384429f0b37f47c28020a057059c0a3818c892f02c424b4fb7801600740aa4f57971e031a776ceed0ef53cc6225908083b300a42eb81d89daf04cc022815c867f0c9c19f89569d73011c8cb48158a5e3eda3f4c8150fd124e62868f571d19220e389888290df01140f9456d828e480a025c55d029e012a24bc11f0252032c25984968a73079c0f283688a2b039434488648283050455881410a724ab428a8aad10de2a1c38a854b0dce165c2b6486f82821454556872d0f524ab429c886f1d7229b2437c13f10de3cc228ac515127214e42a5859709d2050426d925d241a4a6454387152056221442592d51dae288c955c1371f8540ae0b285a91ce6215c7628417083240ac55952998282145429c92ad09b6066449c86e70b2e3ae4536813f1e020e1c42a8dbb0fa6221c0d892a1016247ac5114eb9828214e495689390a961b9c75c88871dfa2acc38987309d7336ec7318efd15661d2475c525d927214e42a586e70b2e0504045925d1ed224e22b6c731110e36ec73186531dae06ac3ae4539828224e4553851502821cb42b68539255a167c94c8a9f0a9e4aac5368a87155a1ba41c383210e2a194c83a52ab8e5a1cec21d4f319c6a2aca29cc4d90a7115b628a81410e5a16a426d92990a724ab42cf8a9f0a9e4aac5368a870dd20e1c1908f3102ca1c547ec8ab3110a221c731875f0ada215c20b84192057)) (q (ReplayFast.packedGroup 6 0x16947c7851d114e23c473190d50ebe516637388f8a89b05a483143138626026a8d5c55d2355471ea2688baa1ab16848e54ecd89da0fdc2ac91aa9c671d7c7318ecc986b0f34719817526dd306610e8c189857471c86a82b9058630d2614d1a711a530666148c2b05fe30628ded1c111a52efe8de8bbea87f50fc64f4cad9ada515c6568d64a8af35b41658d64a8ab1a942af85c30b7605b48f68ed10c4d4dae9b58cc3044a3392a1bc00d0b9a16ec386943728a73bfc73f54518de23992a27c32307c1475e0b491d6a89b075c459544b8e020552903c5570e3e481aa24c7012851511e2ac850ca8531564a1451c7a1aa471c15b82c11981511611a9358a88716242c18544a88302f40418128a87f2f8c1238cfea87b18e46c5543b8466064aa1cc2551935447e88f8ae8a64f07ac64d511fa23e2aca81ec04505d207ca78bc41907fa222a224c5ed264d106e20c841b08913b6e3c2903c905b054476d4527979e2f7c1108bc0885b169425a841909d216541fe883510ae149c41c882d108a10b2787cf171e1d50de00f815c98d71e147604b87a86e31ac0c18b86a86f05fc0be8ba0a86b07940f180e1076e0a1a813d027046d50ce0b493eaa8634b3ca17c56d00414dfe45588451f8d404607990108d433ba40d092970e9e1a846b4937f071950b62c78484a8571c8c1558314a7271e7c9c9542982a21442a13d395284b0aa49ce5333879e03849994fa382a24f5228ec7490e2612dc2238f8f0cda3e8c28e88a6a84705a48f24e998e2e1dba24bc03f1d32055a216c42d00d2125aa10c749283f1c5c1cf8f66a83b0f349205347a182413a7c1c53f0e323e0a6f5cdeb268d506e8bd941983fe0c8c66c506d89e241b2a0bc719269906560ca8372a82b0e2c1f7541387560fb2a08c59728094da636b9368a81f15f4322538d82da064c9c69136a81b05ac0c942eb85d6439a66fcd331946088466f487182c621c2a05c3b707d950261d683ec9ccf399c14650c981163b4403e818b02ce4322a03c005000e04a408f84a301fd50162a484fa97274e945c95403875e48d2802c71b26ea40143bd426599b6307c1328cfca80316b48a38b750b123f029ffc283228d44362d0910ca7fb13547e290a2a7f713447ea53f98b8218a29fbc5dd0d72197a9a8c34d069e3842975d35101f53cfe23a8f3e9c2b010c70a45d58bc23e9a0a1c7b300dd04b627a85d5025a050c32b92eaa7eb156404c440180661002102c12d04094fce2d090c2a2f304b48bc403d807a3fb29f8c719055d27162e3870c924f49143324913922602cc05a89c49227249c05b8912a7df171c33244ff9be20bac9f6870d269613fc86053ed85d6413a9f5c08917914fa66e88510a33305b48cc53e78f060fb29f2c79f07d9430e02490c29f5f07444a84f9d9f5e16447ce53e39ebe15129f0ce4d0c514f7e3938318892f1064223849708bd4f76044811e8933106425e84989ec719d47b15221888e48829c4c56f27113c0e38d8f029d831b9c3898ec0a7b72cd459882ff165141762cf838920b93aee38d8f969d3f3aec74f53d981c23ccc84f88a5023d3cee79d87609ef70d947bd53d78e363e6a9eac70125f54f4e25e8f70a7a319d424e53cf8b2206ea9e6ceeb1d194f2e2af8ef6832302140c853c98076062a9e3c6f70dfa3a22203c1671cfd01e6203858f0afe136433387bf009604c49a180bb00f23baa9e2c53f0885101e2c7857f09b2101c05e848683f317b40fc53c383ce078c18853c18f0e28ea9dfc1a10e9e0f1c1b753bd8f1a1c4c3b740258056009293dc217228e49ea9ddc5a1080a12120e1c3cf01e61e042c68591096215040e153b98dda3eaa763c5970dce3b1a2b5c7db108a1f642d4841901a615ac24d53b78e3e157c3a385df26491b76981802f0dba164a9dac08f1b794ece3388272a763059c0a38e7e940f0ad46bb49e3940e278a89dc1e703ca0dca509c16d0632064c0c78059227527a60b481ba93cf281c4f349e393c627a2504cbe9021e2e72503ca0914261bc45034a098dd21bb450453af821204145bd49e38dce278a8d5c5ad23554a960b5805a956f093c6474aa98b6a4a92537d2431edd29ae5358ab715521bc453753ad83c6079414553ab9706043c5d74eaf82ce3aba738c3bf1ce14ea62fa904b0866104c2ab843aa0af327482b8cfca74f067c0dd53a5844e0894645532d8be618cc8d1526f8f0e295a434d32d10d249ba656c2d519594e8e15f8d6c9acb359415c82cf195d359665c82c31ac94e864f081c512914e7e360886ca73b1c7c18a539b82da0c529ccc38b20154bf62cf838925f94e5e1c59148a72b39e47a7803902b94e4e38f83a902da0c542af8eab0bbe408a77ac31d1de93e5620c8f94a7230edc1f2538f87660f929add35b03814e361d883ec9f271d247c9538b9c6616447d753898a42126a9c3cf6d0ba5441e88393329cdf1c7c737538580ca0862436c86d0e9646729c1c4ef0a894e061e1836c80fb05ac03e8dbc9a3b368c66482491a394dfe14e8372a6fb196c2e9537b914a24e29bcc7490f0e1da242fc17503790fc61f8885ea6ef0eac12153758e361dfa91cd2390a263a3424085551f4d378613b85f91bc1463e27684ef0b0e16248c75205955a2acc3c38ab0a25b197c2df8626a25717e4700ce010436018c2a24d7391d624143c98900998f) (q (ReplayFast.packedGroup 6 0x245aa57d1f511c552b666182b7196d52ae0e3891c9ef3001c7bc4f4982d2107c7a4547187ee03348d994710d0a12c2a54c1f320b1529e3cd83ec8397072c4884c73867204f43768c72a94b177c77f54a38bc2177c04c54a1838a283aa4fc1c9141952760018986a9373b240c6549987a623d2a4bc5591c3d09be66d826f1a8952560e48a0e9b9f0cbc6e754939e563eeaa48c3bd1cdd523e6f5831881db0f0c0764fe582b23f925b9c35b07c92dbe30e911e96272c4c5b984f516dd3c4e80a8b2c89db079427784ed1e2552361a88314a917079427784ed0c7217a42e94f138c723c4aa44c279226d521e27784eb0bbe44d2a42c6a50cc5520e29b852903253fde2f98ff6a9031784221511fa23e35b45574ff789de13b42ee8ff6a8ff00e40c9547d807e4402a3dc47b09cd0c1601b84ed09e202741824af3962206045795479961e0604577523f8a5248faa3bd47728f22f541268be0a8f3095c1278cfca8ef2fa4682824b1a85397e72f8d349f4b15347d249db867a0c9c4ed54758bca4d02a39c5b50b6e1a6a88fc72d223d51c600a801b01e9447e88f8d6d0f0a2ac23bbc53f0eee12a2252c5ab0a6612942c94d6da23e1e343c48ae69acb029c07a4d5f95961e4c550486990d251c46af8c37059e31ea656ccad1aca35b29d1c16d062d32b69d18caca8e321a46af82c7059631028ddc363237538263918e08a8df04cc0ab51e18dea257c49081d1136d1bd68f086f51279307660e8be4a8b32f7c64d824719f551067398f7ca7ef29fc0f58a36a5231d3c9484f1b878e3c6a88ec59b22394db62cf936ca7bf1364a2053ad82da4f7a80fc78f203d4d9e2ed9458a2f30b148bc52e98c664fda012c069004910062ec84009efb1e147be409580760252972c6d326cd47168e280cca45702b491548998b4222628d8d1b1019946ce8d980cca4a31d3c9744eb19f724942148d3ad1d61058e0b18290a4231684972484d8a962132901c54f24053eb62a98fac9067069441951d18f0a47427b2c793242116562ca8f648f7f16843df546d85d201140aa5459806a100aa2ac213063151460b491031e654b8e01b8fda9f7b1d447de52a7988e091c5d95189806e02848c4526d85d64fa2832c28520c9488649881d113a54736496897303a2273a7d7c91d1f5e26927f8c5a125c5358e7f88d62a3831aa454a51b58c7203224e2c5b71389469e0f280070036029c84c511d897248827c9c03b17453b062ae80870319281e38f87a093f3281450786e7141927d64fd89f50dce27e247ac8f5229e4a9c4db48f5930e44744fb48ef875a038c84148d98f2a0e647c941c38d2e070a2a3c55f1f6914760ae802102d62222066c547119a03340e488ea819b151c4668199019a1cb447a91a728a2281c8e08ec1120a242c470859f0e261d2437483870a3a1d7c47e8895113e226c8da8e731e1221844778ec51e02153c90188e511f24af446c51c18a8e47048e680cd234e0e2c5038547119a066447a83e5071e0eac66791b502ca1c5448588dd11de034c33a854f0ad606da8e6c0cd0e5a469c47291cb871600342e485cd003616ec1d48ed9053a472c1b4870505e607dc7258242999f1cb41c5924e940f0ebc503945d11c1281ea1b879d11fa473448283af019a1cb415886e924da0ac400685bb07ca07ec8ff865306a236345038ccea8a303343c19269286f0ebc1f651a7a34e151a934c9050f0a242a8dfd45912093b068e085468e6f050415e4547919a151c46088d3019a241476088f91cb2239419687369d8323342a388c11d82074c4754ec1819a151c469872d237d151ea1b88d31d6e05a42d780cd0e5a23ac485878d1cb23be44729269071e0c9c2a3855911f23b0448254379c7e234aa0ac09905de14328e3c2e305ca144a8dfcea70a620eb4a2e918b87ea003400f815524da144285fc38b1f3f0eb41f2476f8cea0e643b74e65878e06847cf91ee99db33b47484dad9f3633b62a18eb490c70eaca2e43138dce1e4c389831310c530661c08e64916319b43c7876e81f3165c67640cd920203344858e51116223aa066c0f911a6469c46689050e9222c44758765120223d42e485c318321e0c3cf88fd0d3219b406688e528c236164538e6325f9033607c88d3120223d400d801528aa46b407b80cd1171306648083f51b0a23e4a248905116223ac3b280f911a6240447a85c90036170c00a8dad28c6237407f86a301a619d4a3585cd003e170c00a88e5055e30626d6c76511ea17242e685d10b8616ec47e8699239a468c33686531b59361645888eb120213cca0a943699db0deca2848b1a31603e66c28ced116203e40ea91c6916303e445881d3116536164758ced1d6e23048df88b899db240447a85c90b8633b447581a11d6e0eb47288e7b199a230448588e511ba1a8c33a839f1b0a0f9418f838b11c133b647a8901217e1d942e485c3002a39647a388e511ba1a8c10e8675119a074c460943319da236285fc90b217e2402676c32303fe33b285fcf47217d51ae3cf946987520fb2a33c187023d519638d87992661465638d87992329518e3cf9412a8c319b438b8768a8970fd4006801f0aae168404c944b235f16848d7545f8e364652a2ec38b07c942fe38d945b217e3a429b6c38126d9516e38d87991f3503e600d8015267e508c07c51a1855e0dca28ec9052342) (ReplayFast.packedGroup 6 0x29f456e8ad9253a55d4abcca930642386c95fd2bf113555d675b8a051c36226c43081c7254224acab7ca35242647b2ab6cad91d6e281456e93971526333c56d8e5115be50d63a48d851d894abe56f8e5115b531ee4e5896f18f62b74ab78e59075a2a4c9ae8adf217e056453e81391efe2b6c3cf956d190224ac1cf92ae98f725bc4e58ad92ade39641d68a932aea056453e81392aee31ec7288adf15ba0e1c63b839f286955de4b78e59152629f418f81a106ea2b742cf8653209a2b6c7288adf0e924c6c44a8e731bf651845289061159d41368268715253a41d2abad0bf2add464e25f866d232550d60e88a511e8e24aa63dcadd139629f41c38c7aa55f29441d69434a3274bf4957919287630ec49ce55738f420fbaab8c1c7140931ee56d89cb12de0564384929d14fa04e463d556f92de54444e5556d92de07444e55569819655a2ab5c5af23ea46b49e55569824a049c05d8ec8a3a7022c8e9543589b64cd406694351e660384a9f542782da509aab3c66f1ac13c9626d8f248e1f034c3875565876a529a057c0bb089e069406b80aea6fb19649be556384923572ab0c49d0a4615bc24d555f877a555aaaece1322de40d2aadc4b1019955661d4955782da39bca1340eb81e20a340758020aaab0e2c8ea48c7863a231aaa9c6751ef9554638d87809e3f02ec78f554f8a820702aa6c0b317c1400e3a79002aa9702cc5f45003834216bc1e38f9b200636c2aa4ce4711614c2622884ac861f0ecc799430d861a0c3c6f5507d829e014a3adc7490e2e05941d08e69114e22a473188090eb61d84984907caa8f0e8c0698f62aa8b053c28e55438a261582aa0c9d50f12274aa9fc127006e0492a9ed4fb2126049aa9dd0810896549aa9ccc531a7254de1628d22a673038c26a84ad10ca163c99c5535aa0a433aa99d50d04465492a98c57f06e1346668c8d46aa5f340c65182451a8135e6369872a9adf02847184cd3aa4e453265bccd31ade32dc1678d78a7f316e49fc4cd399a6330c1618d92a1a7434c67c552ba3fe54ac86d54e3a1b652b415b94e2aa5b0adca56552b857252b2a94c1c51321549e002800f018d54965cc8245172953ee1fc94fa97cb34fc5f2824b1a01548e11892df8bf24b7aa8fccab2a3e452c69d822119c95486655951f973e089c69d50359a9240d4655551d87ee0fe425480cca413415c9048ca5049a323a904d05704a64822a8dcd2d17be095c69a5519883227fa6fcc2a31bf11a261fb83f9019a135434455178142540a344c4a91ad21a2491584aaaa2b029c092551381424ddaa88c1c5140933ee6968cfb048a326aa87c5f30d99543666d824519a953ee1fb94fb0199384e7098d48aa171a24066867caa1329441d18adea30b00648c2550796762bec1258b2ea9fb4244a7e9046aa0b005c00480c6a9c7311ca718c30aa0700dc0635501a9662692a7fca05038a25baa7ec03b023d4e869d0899aa9f7135425554f9942207144ea5299801600740ae51c9827e4a647804189831244048e454f7802200140ae54f5838a25e2a79c1d1126553c60228ab6a95b46dc64d522d807e01046154d1383e640f40294a4389ba47ea4cac0e324592516521899502762512169c03725c60b4a340c44b0d01343e6288c5b0572314a686c03b045e07ca624cc491896344c1628d0c9893312462782b71a1d312616882b9189138665d9824f18ad34168238e5e99ff4d1c04c4c698e3e3bfc18c4c639956342c1238bee97ab18cc35c8e18956f34145ea8255156d2f565e0824917a92d5e67f8c9e96672d5c5998af6988731a4a568c4296672cdc15a8b3296af2cdc58c82b504aa2d5a160cc6329e2314c1608d22a9e30b3415a8c5098c7326c6318c30a9df005c00480be99ff352c1248cfea1b3001c86c54ed80720552a71c23929c50b6616c8c52a68b4d14a7682cf05a2310aa76cc7505b2330aa75cd8718da0b6465d54e98bc637c2a73c5ed1ff553961188ea89d57157c75554e3a36e0b34a70cc470492315a7bac5b51ee9379672883af0c4a37943928fd68d271a4c39293209b7b17e489b8dbca75b0ed49d64dbd82da3d3c6de843a9f3b1c9c0ba83191f3a41940e051dd82a2062a8e7c749239e4772a6fca1713be0e8c51e54dd93be26440e38918a9b716842ab8098a6b705a49ad8f509ddb1d3c77654d9811244142f1823686d712a4255866901960dac24e44c5898a194423054d7800a07bc81350e1a1c2062aa6ac74f06e534166528d05048e2fa2a37d0c103e54b2e6f583169a232fdc65b82471a21334e15a82b919a5347e0ac946f05e5324e121922b25952f6668f8bd91926093c5e34bd984aa09245ec4d1f9812332c1238d1e931b263419e89aea9a725d40e989d0a9a32e3c71850038a6a400aa66d4cd299e34a415a8ca8a99f0b3c15c8c98a99b34e464d82c31a45532e19783e0a99305f403754c78b5a16ac34f44338bc210cc2a286230aae104aa62ca4b14a6530e3ca8a569e9716847a54c0ba69a23d25d6cc0b021e2eb2846c0cd0d3a423434c50978462419279dc5e91be111862b885731e761182746c7031d191d363a5874d1d12425aa60c1c513d952d6a5a8940a97f07145055481a90210eaa5ec79114fd52ee0f181e5051152e67ed8005211d52cea5989e49f3300147cc54b7838a52d60e3890ca96707144a854b183a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e24572535b82d239dc0dd819d1d92047a769c6f115cd02a6054949f1c7e3b4a0c8c14d03211c3e25d870e9da702a4a69417582ea3b4a9a9d37104854d2609f89449d27307c7498cfca6670f1c6d8426f84de307a977c77f0efa150c9b75123878e0b6e0d0837281530b6c89180a8a5cf072446852cd819e4d4a95bc46908f2164a891d123255f1d3c8ce86870c3a1ae430783d3255d3f9e00881671fcd4abe1c681f52412325485c51238392448a913c5ad23ea46b443d51238f321c6c301934d0dfe1be43cc871b28ca3e6c8ca8679224623442e951d792a20c6c4ab512387f251c2882c9430646255a78bc7990e363e6c47a46ad8d5a350266ec5c119b93a2634b80cd1d113bbea1d8dbc9dc33a747e04e4d87a60af2722c2271939233e191831b14390b6e16d80a907a638fc15e42db85b602a471f851b8392282a16dce450152146c16d464d8b1606ea324c57f03750b6e71f864d05b5146e28d864901511ffe6de83168c93157c38d87470dfe44143a78e4d23a61924326c1c9200d192638d93311dc2157c3a3949503160bb497492e68a37391405487831e2e0b6a149c13f05250fc69a48a6285b740e42af871b0b3238fc0e4949513ca2784467813f052627b40b683c1252e3d3c8f6912306310a4e378839106360f847778817103219443268649100a1ffc6dd82db05ba13eca0884fd052600d428d820107e13c5e0548e451e2d44162af943323ae3bdc41d85bd0b8a189a78bc1c90e8238fc4f08efd13da234c4688e971e2e45eca0c89de9e2f15b404486170c163ee47e18bc9259e05ac6fe8021043a409c120910505c6371a722ce4528bd3b861c094949c8b02a42798ee10796391473c8133272a0b841eb4ee183924ccc4f694951dc2279418d86f10e8234e2770d3330e364c8434b8a030d1a19a434988d311a2157c2b68e871d2e3a2430a89ff1e2e28040578ec90326062c0b58ee0815302a490cc3d323c1466e38d87831f3533762e3869c97b3038c97740a9a9321c6c2d684f30e9e0f1c7488f4717b206844ac81bf0a6e02a25ecc1d320b6255c4a48391078e22fc4608f33017a2f640d48be297b3074c45f83c711823ccc05e81a1037e416c4ab894907221d3c6be871b1d22466c66e8d6903de4ba45ec519b89e605644a8831b18d933764a48cdd1285385e0718e16a0b70f340ba89588153168c054503986f20e045415007941e1e545054f23952a1e5454c4e438ca21ac2077cfe901de008224cc0cf0931333e0ff851b1e4532061e390828d671acc43988751082398c72181ec98ef16c455381d312dd16c62d889ca959f1c8c18a45b198ee3adc8038c771d6e28140cc8add0b622b3c53e8c811526333c30e8ea9146a3c1618e9326999f2b7475b8a0503322b3c56d9227280640e2640cadd1d6e28140cc8acf2726489456d9039244d2b3e75b8a0507164e5caaa91c328062a4c56d8a512a122b7c0b28f5d115222b440487dd267a06dc51a80cb01a6022456784d5024d16c656e8c8118ee16c47288ccf1d6e2b645028adf286a2a4a6c2c7491b09333e2d8955918ed2af695b81268b6316c455e8ccf0e122b1456c8add15b62a4c53e905b0ca20c843318d8c999f333c56d45b18b621e84a3445b198ee2af45628efd19022b6456e8adb14fa0e1c2d88a351e0a501a81cd03915b9419e8d6935aa09b01fc9665007aae224aa801c71b200d3ece38d85dd233531de4e5896f2a220eb49f38c7699032b7456c87910f0e4aba271d21909c531de4b78add284e05647d994ff075a068455e85a318ee400c0e8892b199a29f45498a5115be04e47bf839f15b61e7c6404c77a84e05647d994ff157a2b1483383ad0b3a29f45498ad914a204e41c3831f0ca2413456d95771ca231dc1cf8adea0cf419ca7f50038f3a400aa13c38b1f3e53fa833c1a1199a419a7d9ce5929fd31ee2c6858f06d92af663d956f13962b7475b8a0503322af456d8e5115be1e1c56c939328c63ecc53e8a511526180c30e8a35042e0c744514fb39ca22b7c3c3955515b12af647c8783284e55a4ab68acf15b22af491b8add0f0a2b7c71a92232452403c54987110cd229440b2856b073a3ecaab7cadd18f6272c4b7956f15b6394456f878715b2071450283ad27c955be3c18add0f0a2b7c6d69510aadb23dc3c1956915b22b743c28adf075e184477655698f222b72a13cadd0f061e143c88adf15b21a1491452f98b3e0e1c3748e3298f7272c63d8eb7140a509c56e956914fa489c56d93931ca2518c5498adf14a21c5c76288a91012187477a8a34a44f2b7453e83870b3e3adc502872d253a1c2497c8a93064255b4528839d1b0e0ebc56f92271c8155b61d5900f1b0e0e8456f52f9870e167c75b8a05244a2b7c3898e41112a226c739886125f229440e3892b1ed22af4901956eaad32b7475b8a05033223e447b838b0ada218c1f393972a122b7c5498fbb02ca22b40e387dd125606dc26d9568a84f272c63d8ad91d6e281456e942714a255b456d8e5115be1d246c28a64aadb509c4e58c7b2ada29f456e8ad9253a55e4a03d29d15ba2b641d48a51139629f475b8a051c36225444d8e7310c229940e392a115be24ac51a92971c8a3f0c04482a902ba433ca03542793962b742cf8c7b2ada29f456c8eb7140a0eacaba8adb1ca2509c56f8a932af7194c3ad5575aada) (ReplayFast.packedGroup 6 0x390c4b3415383a6255c2ab84eb07a623d42d786f502a644144a18f4712922dd40ff8391078e33a20a9c1d312ae155c45f88c107a61bd447a94192b0625241c8815323ae0f1c697415383a60f4c47a88c1117e1c6c3808e3d0c2e1e0c310897712ca054c4b3865109821adc4398e971d2221043348fef1f8e25b20a9c1d3117e23041e988f50dea4f540a983c71e65560e07083cf037e15fc9ec55818692336a106c177041a0c5a6c3cdfd2abd359e6c38cbb0586359a79ec71b0f323cf2208c1511f465124208818a967f13547e28b3eaaf30ef40b683150552440c84a9578aaff1b1c094557d819a1354a8e557986320c5410982ab1ccd481e06685ab240d399ea858e66aadf12d47b8518f8e0255ba882d18f22094ab676492acaaef053c7f8548f8b424d1a7b0c3c507a60e341eb4ea182da1c6c1e09297062a0aac2ab871b063213ac2d68ea11b0a185c7f7948e9d431c6c2d6855709d61a5c74486151bd51abe3578f6110ea15bc750556f9dfe55baabace972ae33a24990554f95be1e2456e53cd878603ccaa784aa9833167c60c52cd8aae1c049e6513b8cea4b32076c1a1078644ec076556f82a251247d184111c495586342919c8bff17fcaafc4eb113216849c3cdc5270d3db638e8ea31b8a3db2a88cee70ea63714751925ca2db45b471e548f8e3e155c2758621291d217e47c88f710be25ba9bfc67526fe32f2a46d1f5235a22229c9c14902694c5e54a8a5303fe28da984c4ab0199224e7658892a31f0c9419d8a1e9f9b10242884e6f8f2a2a0a723c1e303ca0a1a69bc50b0c4d2b4e6ef865e920f103c9e394da8b4b033484a42938b4a3f32054c29315a62a040548ae91a6e0e644838ae69adb3cac3b74d3785262954a4f829307863be4a694ad386fa2b4a59fc67b26112b4e149949f1cb22b4c054829307a635b2569c29303aa24bca4f94d3167e2a5c1ca8717284653fc69b8a551c8e2b4a69bc1691cee23fc480856d0342107c01092cf289e28e259fc29301522ba2149c29327264c5c69b81c9292a13cc59f955f13ca3d8c4834b3f93ca233c4834293a7260a4c69b931703922cfc2af859907a6523438f816d1dde0a7418b861d1b0a39bc3709495057a39e476889ff07021e2409b854926dd39be0b68e6f23ea3aac14e860f0c061afc362918f06963c3aa46d495119e27b41c087891cda22bc40f861d289e277a9c9c1c92725507e32c92c8a72702a469b8a10a6db0d2ca4651159d46445298bcd37293143e66c28318a03b032c2564f6387320e6c4f048cf872a0e6c4f647f9919e287c1978a628feb0e641ca8a468f63542c1fc901d01990c1e05b892484e7298c53c8a4504e61c5c33a83f10ff21fd477887b1101222acab0830684e729e4522867507e209ca78ec32321f119360b485af1fd203bc32680209a6f3964a8881690abe02a42cc8d3703aa501ca118ef91eb222e445b891f123624cc1c087490f120e3c0658e6d2726229c457856d1cfe36ec731881f1f6a04dc0a6936d00aa03bc323908f12523c74491808f289e246278ec5490832507c78e8f63124a0fec98b4d37aa223be41c794330342107ca11821529fe02a41e98d3720720e34ab79571120e28ec54c8f2d14ad55c650e8a8314c60c8ca49c789292555be51e8a9b1e5a296269bc0cd2866157c77b85c50b96242447188db11ae23cc35186751a6d55b654d8a3d03fe2962ab5c549203155a63b68cbd2acf19a499c896caa2354440e995599cb2255a9c4c3990cea1dbc9c48cbcaa23544405481d312f225dc07c8950aa230a4c0548e71270a074c4a4897912ae25dc1cc83810f1239b4457881f07c21874882538587a64e12a84c46901894d262799348a9ff038c99f4e479c8e1dbaa48cb3516ea33628ecc3990f1e524242fc1690b5e157c8ec885f033a4112a48cdfb06363caa458c66f07321e3ca19933f0196038ca48837929fe287c54894cb102e210473988b127121db2a7fc3990f1e37ec4678f2aa92319bc53183f11de637eaa38c1d5123550ee38f939aa86b04dc73f54279b0a0c5aa0cc1d312e54e167a386f4a6b709d411b418d82d203840dd8e77033a3b240c690cf26b54b2e0b580750325408e1e986f51e8e23d2326c64d254934de1918d369ddf05b4a484d858a8a17fc9c2429381524b2c14983d309e6157c38f87a51d56177c0b69023062a0c5c1de8eee852702a41498d85280f07544984d85a2420754499892d1b0a247a9c9c91d01f2247a36dc6db0a894b2e1e982930de9461e8c383e090bf05a42af871f2ad639e49ca883b09e204cc96543c98792217a703ce070e8d0a4e05481c927260a4c72c816d1cf23b4409b859907a61e948908a0f142227fc75583810a921b849b7532b9c8e532a67bce47289d241e3c483810b321bc4995901885274e4c0e483d30f4a4484149949515c62bac54c9423267e50cc52b80e3228a28ec337869f03fe33da149c293120e508c99f80e3019a1a7ca039567152a23ec07c93cb14fd501e52388db01f24f2c52249078702157c2cc89ed1cda30641ca88af0dc2207c77f8193289e02244ef42938702166454d890714222b94484890b28464f2c52c829315094e4e1e993931cb223d24a3c399072a251a9c9c1d32242255c4bc897712e636166c28e6ca6df40fc27d5121a2424dba9b8c71f02da4edc18a536f95c6)) (q (ReplayFast.packedGroup 6 0x146ca11876e8a37146c3b742038c62013c2f8826704061fa433b412d806604b228dc8d90152054c1e98e3f29fe396452c8ad715360c9c28d936515ca1e9c34f86711b21146e71f890b121223640d0841f02d239dc28d94311c7e068420f890b1cb2054c1e9911f1c9d200e8818e208a3738fc46c94ff15ae242c48481a1083e05a473b80a90a3615b476480212206053456f8f270b322b0c72e8acd09b63c7c094451b91b2396499f91451c7e28f40548a9b064e0df4542851b03d6200c56f48d983aa23627c2cce9013a21ac11b430781660c1a7c1c0c50b42429272ec54b07fa12d472e4f618b42143a79fc7970f262b8a772c333064e298a727c0a915360c9c484903b02d239dc5428eaf15be15648818ee51c9d3c2e40d88611e15279e7478dd68edf0f4c47a93850edd251e3a492fc8edf39641be8f3f128e02a4389878d24320cfc4a489e712e60f8440b8e730edd3cfe72c815301520f4c4bc833f1cca0f1c4ab8efb12911dbe389878d277a1dbcab34f3d886a188a796c54b0dce4dba316c62d25a93c0e1c78ef89d874df42424eb1888a4072757c599027e4ee24f3d01f07323caa47bc8f713cd3a06a8e90a2863702ec18d43cd879a3e72189c3130151399e81e926c840b0adc1024c6b8a9631aa721d12124091bd61fb86f49c7b1d3c8914dd38f36400a6dbc751228533a608b92e295b30b9491d49b58b6226d2568c5592aed2a4e0218f3e82a71cb40a94a518cfe19e434280cd0ba5106e9b08eb087e70fcc20d46a1877e1a8251ac5b52751278e29c8f848f9f166c3e7496f8e3a3e0a495c3f52191249e29e8eae920f17749964205844a081227fc5ed09fd23e62f2892691ef1cb44f148cb8a9a232a458c66705da142a452d50b25c2399a33ecdc50cfa4ae2451c169105903b67af80ec91170a8c7a9485f81c2391c9ec48338e9e0f141c6836c903f528c311474d840e400445290c1046d02a60ea80a8893319d424c40a982a602a4497431b89b6374a054c153293e1d34054815306362b6a40cc5ab0e524972206c5a109d61d3c1e092971c6a1c9c419939b0a7219e433f86bb0556090c2e9836f081a50b2250c4a10a891fe6223956e8f6305a473b949a8e9b054ca6946f58b7617343d846518ae2126a205ce9d0f010c6e48088ff02d23f42109c3f707f2556a0c6c74d1d85054e0a981c90152102c0c68a0503924b9c20889e506f2194450888d307a60af42af8a0f0e921e2418d89e11ec6084c4f6816d1cf247b4881814913be532c40b8e730eda32f433493fd1405084e1bc82130c3a277a18dc1c925ce234c50783d3057a0c6c4f6871f0c1e55e218dc1c925ce10444f283790ca228441ca831b2925194646987990c3a465413986511d76277c4f08eab22f627b41a48f2c831b07540e9818d284607543fc891b0dea501c72c891f082224741bc82130c3a24623fcd4230b5e50cc0b48e77291a440c37a8411034253fc20f80cd0ff2008446f88db11ae0de4471821312051fe699f8ef902d2440c0a48f4d1ea6045c1ad834929511bd60ea86f528b624ca37ad423082213ac0b485af0abe50cc73b948d16ea146a328c79904e63c0a28dc169220639dc0d08e3f1df2107c484890b150a55b40108379029256047a9418d8abe23e447b892b10be4f2ca198a9314fa28d41bc818d14a24abc56f8add04270e443c482128817054c0e980a912de408c4bb81d307a623d4aac81d312920f4c47a840b12f20e641c087890e921bd4ab488af103e0bec30e910507c1102e2ab88bf11823cf2139c60f0dee3a04a3241538152054a109d32b1cd9054e0e481d503a6054c32882730392157c1e982bd081647b44ef851b02da3b4420889e5065e3d3c03488d325ce0de47508a110f1e084c7b194cb10361fac0f5822c84271c7c1de831904261e94703440b8392104413989e506f2146c4f6840b1422233c3c787f913be513c40b8e731cda52523fcc1c904e627b42058a110822279428d837923b2278418d88d325ce0f4c15e93eb1f86059c0a7851d015e280432a86631a69102e13981c90ff2277c20885ad13ca27b418d84eb0abe102c4f08b751145102e3fc81c904e61044507871b25ce146c990868d081607244ef8a0f13ca0de428d83d3071a07cc32981eb198a198c44c865e88171a5c50188d3278e19a42af814f120e144450083fb0816546444547f984e64b9c0e488d307a60af49f584111f86053c0b590070e9e16b44f289ed06360de47b08dfd13c20e441f088191cc607248038a0f13ca0de428d84eb07a60e343298e1b1af61b84331846b29b509ce72c8ad9082233a4208816927d61fe473b91030b5e13ac2af81a11e8e3be4a7f933f083e2dd43fa80cb04e60de456888b11c7a1c5c6db4ad18eca1a7c0668a53262e23ec56880210cea052409a834919e938f63fa94ff0f1e22c41f09549149d33a60ea891f125a24741bc91d92846246a56cc16903aa38fc48589091fa224ca46cce3f1265194656c8a0511f223dc495885f27962a4c53e83791c7e2b7c8ec8f4714a1054e0e983d311ea25bc72c83d311ea50640e9895702a625e43c7839519d225443288943270a25244bb88d9070233da674c3d311ea074c1bc91d9270a2522328d41903a6054c4bc878f07a623d42d788bf118206849c2894912ee45b446c866f0e3a1c64455955f10f2) (q (ReplayFast.packedGroup 6 0x133c22591e91dcd18b604d87130c5925ae04d8a6d12be012c558859f12d627dc4bd8aa7027e40641c08f2d0a92225415e8aaf153e39cc0458ec51e9e2a1a4bdc09b12d627dc558859f071a29b447588e912be012c2ac8ad112f61cdc557889903f629f466481eb144647b455d8a87180e09543ad4a7d8f4a136c568889903f623a42d08a6d11d62aec8f58a2303d62c8465c831d150e05b4a468a4d8d8a0c6a4bdc2bd12d7012c04d8ab10e92167c536896b154e04fc80c83811e5a14642a48895155e2a7c73987690cd2132c551866d0c362ab24b5c09b12be05a447588e91fa2026c4af8ad10ab205a41c6892101662f842d78f831fb64f3a4b4c6c92171236646c897b0cae25a246cc6530caa25aa27ec2b517b908b609990ce809723644bc809b156608b42af8a8503322bac2cf804b0b6204fc37881c7126629345729319113e1f44784920d09fa504456683fb1586022c26c8e2a80972bac2cf822d01362acc0cc882d00962934572866315ba2b3432b80b7150a300c53e8c198bc63fea576c71f005d29f65668657016e300c53e86b295bb026c559822d15d6167c416804b149a198c5728acd0cae02dc542819917d229f43e786b303624aac6894a7d959a12cc2608f0d15851ace2cf87cf036204dc8f38c828097242c484804b1132168456881fb149a2aec53e8aeb15ca194c484804b15862b4444c890b2826296456e8ad70976034c33886b295bb168427585ab099e112c8408f4b1bfa2b4a55dc0bb1112059c0b58f1e94fb2bac5728653121624245428a7d157628f40f5912d19892aee20693dd014e416253ecaeb15ca194c275855f121624245428a91147a07ac9938a7d194a2c64a67835315a52a468f6840d27ba536406b8e2294fb07ac3a08ca8949b2a143cf91d5140b4f944fcc3491a5508b65748a8501362acc0cc8aeb0b3e1ba40e38933045a16c4384813f23923c0456688551cb61f4c44d81b126321d740588ae50c8e09549648ecb195108b65428ae915d61ba44848559045a2b9470d889f11361f4443092a113f228f45618fc3009604dc8668acc845b15645428ae915d61ba41168acd25ba48cc561889b10c227e2116c559150a2ba457586e90b3e242402585a1158608b44fc88870f9606c409b94970a1a3f0c2e090b693f3153c9508fd9147a47b454d422d89b61ba405892d323d601a451e81eb066e4a8444687ed045923cea7790ce91b3026c50889791d6e2aca467c1691c7121f60e3892e90cb071c48f48339582480c51d482d838e24ca39bc1b30e6d1fa62a7862a8f4f0e84199478d867243da3b7c13702764bec2d84739866a0c7c50f45ff89d617fa376c4170832385c551463181e6420a316c1c91cb22a1a2f8c6750972033c835441f8de21bb457643b3876e418407990b487031bc41bec59f1c810de61d993c30b5e419a199c6e903a50c4e7f285b083a7167c8e741c986423aba04dc1d30135054e12a8d5c81df1c5419387388137072404d40a9973235042148d3e813703bc50780ef01360e041be81530ede39340548e4b13da0c9c189873b1409054e05480ef13ca0ccc1bc809b0eca054c1e985f086fb03bc054809b13be0cf41be8a050626283a1bec41f06fa3cbc3b7441f81de277c04d89e501520cf43c68a0f0b3e1d2437492bf1ec90df607789df0136233c4f6837d015203bc04d878d141e33dc736438181de283c20f876f02da026c0778f6301521c4c2cf83811d8e395c50286e9105a279220fc09b01de3d8c4f6876507a60f44054832701361e343b2815307a64a7a04dc37d013510360448f4d2a8a3f0a04dc40d013607243b780ef1dfa284204dc1c901de284404d840d02a60f4c8f780a901de27b419387150a8602a40778a0f0f26167c3b781531e8220b409b8a0513f23eaa04dc40d083e026c77e876e83ab1a14432409b839210340ea80ef0ede02a448b8a0f13c227b43c983910e2a0c9c1f0881710362014430809b140a05446678fc313bd10360ea841f039202a40a9874f07a610347718ee501de1dbc46888d313ca245c50789ed0f261c5475791ef140a14bc2a18721031e00bc41981a5111110360e4862d02a60f4c71a87a901de27945078e35252e054c1e9887d01521ba4469876f0d760e346a186571a8e280420687088c5b03bc0548ee50392279450789e113da0e443c98f0b07c1146e2a7856a883f45dc077c76f2846146c3b78e590fea0df4054878d0eca05a40d086310ada03bc73b94ff0cee107c3d388db148e0084193814d259e3b0450b862d14991e9e389878d0f4e4b3c01088e311e60c9c6b647a78e261e3494d83e11ada206c5178a9111e6218496a80211576053476040efa8e218c42b687f506fa02a4389878d02d21e9c0ea8f59259e22e445b891f01de0c9c6b689288f4f1fd41be80a90f1a4a6c1f088171ce63d74a03463183aa18c233bc0cd01c653ec8e24631815218c45238a4514ae1ba460c4631a07202a477287f503421c4c3c6816902a618c47ac80cb0cee22543d389311506240c4828e770112107c757880315b91e9e0b480a90b3e1d241898f6514fa247446f88e11cee022420f88028cef1e344208e7327123d7456a94ff126118c63b283d30f463b943fa87130f1a05a46c48d7f069634547ac914519de099c8c3429f828e0a7c7a945f1a23e0e343d18d7e8a37) (ReplayFast.packedGroup 6 0x4b7416e9505103215f42bf880106b60284656924526ed2006904880106e12066a9390f109d6427c49c80c71bfa028c050915119f648247ab86dd25b63f74a2b467383ba012c12f80e701d63adc07887a70cd616c412c85a121aa25ac1f28abb05bb2fe45e282b520b20d6c5f841dd8096097c07380eb1d6e03c43d3866b0b6215640cb81dd12d6399c2be857f1f8653647df8df102d616d42dc85bb043a00bc95a840c83bb097c073804b01d63adc078866b0b6207740cb87a704b20fb40cb87a125ba0b74a8288190ce60e8454c8a97151a1d24389883f8a9e4be2339c6730afa15fc40948199ade028402980c690272d5c1b98801855e1fbe2dc93ee8ce7156484f89391ade2d5c47c8fed27e90b762ac867307422a6454b88e5151a2a4416e4673a87e2fec5e38351056a2fca0eec04b04be039c0758eb701e219ac2d882590b4225ac339866b0b6243543d38abb03b91e9e47188ff0f4e240a339d0d515a2168427583e306920d341a78c43196e0524939851d1576113c58285928cd7166409f866b0e2e07241d08ae7070239547dd466b95323cb454b42598096097c07380eb1d6e03c405b83a509d6168412c896b07ca470c058917320b2131691591ba874b2b2c54787a715910966025825f01ce03ac75b80f10b4225ac058819703bb0fb486a8ad10b4213ac75b87a109b64b4c83d91eb024a01d40ee80af04b223fc84a837982ce222212cc25907422a6454682dd8fd2287a12cc33315320c8469741dda4a650fc0f28359014e25ec07f419787c627e2078cae5141d03ae4ba897712ae0ccc1cf83a112923d1c4a040e781ce097c02580eb01e2065c0cdc1c71261065e0cc87490336071c48e8925032e417473c889f026e1f44906419b8e9206640e3892f123a2494199905d0742472444f891f0b621f4476e8137219903c6073825f01e23adc50740f181d63ab418380e704be012c3a480f10abe066c1bc816d1e9e39e438f8917140204dc01c83a920ba440418c889f0fa220fc866911d098a280c50588190f3e18749c6419b81e203ac06280e71642245c12f804b0e922c8450089ed0cae417444a8e731f760e7c4f094630cc6552a078c04b0e9203ac7568307018a039c12f819b1d6e279448b8a0d14021ba432b905d01e2227c19b87d11e12277c780902f0b6227fc76e84c3026e1184906419b81d60c1c06280e7164227945068a0113da1ba432b832101e32ffc47c8bfc81d7039c12f80eb04b224c2075c0e704be066c02580eb01e2065c73c8f4f0072440409b871f02da22e448e88b703321d242cf855f0752555c9ce831911320aac02c8d0d1bfa29f42ff892d0b564bf44948895113e3e1c3e884bb0362248c0588b0c832f24740d9859f123e1c5c762875b1152194c404892d28c6246c30e8ef529b903c60e380eb81ce097c0758eb7122d03ae0cd80e704be012c07880eb03b903c62af837902da47d47a78e7900720ea4aab88d30e3e1d241d4939d06320aac02c8dfd0bfe16ac50180f113c2518c8c98a0a81e316ac13080cf01f62c22075c0b30e92167c07585b1027e0e0480c8895113e14642a48e730fa23d6c3b481b1071e19a40cb8f5113da27fc1cf84cb13c2280ca319461141503ae44c85a115a213ac05987490abe3adc46888d313da1c5c16e8895113a39cc3f98f5b0ed20e3c1cf866913c2518c505865328c2096c50182390b5603c46fe951102ce03aa16ec5a112d61d242cf931b06fa282c370879f25f638ec65b814927e1066e073825f0096066c497891d12620ccc374838f06fa225444f889b1ce63c244008f7d1e0219a42d883a507420e8c48f891b1dba04dc16e89191b6a081c94683e485bb07ac19b82dc874b039c12f819b123a24bc02589310dd20df444f8f091e0216c42ac88b9116e245c4678ae48337039c12f819b04b33adc0e38a0e8337039c0e3825f0336077675b89e48337167c12f804b15ca066c2d8813f1e5a3adc506419ba1aa3b7409b82fb0b3e02cc04d8eb7141a0ccc374837d112a227c44e8e730fa21fcc7be81b1032e066c64183a510261fbc12c8a0b0ca619ac0ee825a84b3278433488d1075244341f28a030ce6077412c89df1b6a081c946425983d60962641cf7d0cd22344aa9866f140648445054ae580962b94590ceb704bd2b9650689ed0dd20c8495f837c95bb1ba41be4a7d87524e74155871f063222e445b879f0c3a180c48c867d03d62c9c6c2496b8ab23b2c9a393f48e671ca4a2a40e7921a071c4a080e712ce243412f804b12ee1d2482e8895113e39cc41f911d12da068472c906112ae18b64a48571873e3eea073c90d038e24344a0862d12ee254412f804b0e92039c2d890190702146482488951ce61da472c866912ae132c4b694610c3625ca073c0b304be012c2d085570e92167c45f88c1075a41dc72c90832152255c06586e10e2e0df444a889f108239cc3e8876b0ed20e7c33489490766039c4b68ff128c204dc4b981b10c3615c49e989648c5b25d44bb804b12a21ba41be889b10c255644a886e90e65097e025809b12be29b44b58a7d01362a8455880b70b3a026c3a4865720ba227c44e87d10fe6097c4fb81990eb6433454381370e6e39e4557425f813618b45579433144607ac12f462d813623ac47483330c5a0e3ca288aa694fb25ac062809b154202dc1c68be092f7)))) (q (q (ReplayFast.packedGroup 6 0x3ccc849946d1fe2198c5c44259871a50240d0838d075a16bc07584eb009604e40bd879f20ee420c12c8f4701aa314ca368155007e51641a883590486065428394cc84bb19b45274259809607440bd91cd244241a449986530b3e1d243b088951ce637eca30891b20c224a2075c04b01d607a60b981a582f607148388f7f141d05ce0e28a1081d70e34075940881cf039c02540eb871a0eb4025878d02f61e8483b8ea70a6205cc8c580e71e8e03ac0f48f7f1532069452b41e9952e29540d2c39f1a5d03ae025878d02722a6c5748aeb12121c542a9859f0dd23eb483a888f0cae1f1c5668fa909b63c7c96040e783a253cc9108f7f125d012e12f804b229203ac12f89511d6e0692025c0eb04be254475b89e50332039c46f88e100962a0c3a481a5075205b40f4855f27ca39fc38f955727d629fc09b903d063213ac4448a1d25fa227c3e88229219a02bc53a41e981d6039c12f89511d6e06947b48a731502153c025871315061d242cf89e5033238cc94e8edd03d204dc1a08a74834b012c0758a830e92167c4f2819901ce254446f88e114c605941d08ec5114e22a445687cb1cc621843ee92fd20ba06dc53f8a750196136c7888125024e54fc53980b10176022403a81b10042287409b816725aa39fc5404197a6b207cc022818a81e3439c44981f281d7039c12f804b01d603c475b8197238645248ea855f034a3f0c0448fbf02d607f698a9026834b3aa40d2923114760e0450f41a593da231c4ef419781d6097c078855f1d6e039c025819723ea1c7c1d4816d1e9e39e48f6955727ca440c18a831900d201d49ac8137029213ac903835103fa14740d2819904b2097484a80af1d5a198c5ab8ab7036a02c40d887d311420c4c9838a3a862707ac609425d8432361411485fd142a537c5b6425995c628dc9fb8229212a02bc3318ac716ae195c0da8c14845344e46c241a5941e277c505859f0e92194c3b081eb11361fac11441978abe06940cb8fc329b202247df92990a6e14f40b3816b0c3a17e40ae90cf043a003402293dd0252504c07288210e82188426f8ab7261a119c23b859306a653320cbc1a50b623adc689825904ba065c54c8a1f0de207ac6548741195506960d28fc329d23adc0d294d903c6157c7df854101121874189819902d63f0c0a4814f204e082c30b83331532239454a8653081a2a4484a80af0162198c0938a8f09661aca199c3ab1f8605240a783a1074a0ccc482840d1bfa3714057823d10250e961d083ab15c623f42cf875b081a191c11e8b5686273f0c0a4814f141e27b44698a0b0e921c5c20692fd112a39cc6fd94610ed227845018669212a211a0d2c4eb1d6e344c12c825d032e2a64a5788e5152a287c32981eb194a2c64655866307c62b442d088991576327c56992530346069495641978742065c1898a3b070328dc199c59f2af50c4e0f5831d197509763cf8a0484b327b478289de81e303ac073825f009603c412c914912ad096612c85b1062616643cf897312ee194c12e42598aae25dc2cf825d0ca6195c12c897312ce250c3cf85a103d651bc66440f181d6039c12f804b12ee167c3a480f112ae39644a08199066616c409f9019070214648248895113e186c73987d112e639f43b4920d129219b44b38db312d90cce72c8941075225dc3a488bf1182155c199861d04b225cc3b088951ce639f44a49357040e36d40b88351247a4254040823707da1d0444943338aae39644a083a912ee250c73381eb28d625cc3298ca5193e198c74583a30c66252465392f10cda25b2078c9770b3e0974329825912e6186c07885b12092406212ec7490ec21d6c44a89411ce63d1c31642598ca618744b941dd875a420c7998f4701024992078c5571286399c78240eb84be03ac8a4825f01ce03ac72c804b01e207740cc82591ed23ab419985b1027e097479691c915950cce7b4816d0ab23b747df813706662b9c56487490683433476f905c86671c4c19990cd0f9a1f4c43088a115ba20ca199cacb15721fa451642598096097c07380eb01e23da40f485b104b20976573956b157d096609f85990e263f8c42641e987524f0c0b690d5111216841f68a4d0f4107767b48a0f141a27fc2a790190c5616c495e89de81e3097c07380eb1cb20ea4025897512ee2504374833306fa0e8c44a889f113a25247398f090fe63c042d880f103d23df433481dd12ce02dc32b825d04720a2410383411bc6439c5ff41dd9d963df433492f112da3e3c4b981dd25923fec3098de283bb434479d904724263fc2078c25f12ea012c4bb86e906fa22547398f7d0cd20ccc07380eb1cb225041d1894903ba25dc4b3865712ea1ba41d483ed0f4203c412c8f19040e0b7608b823684b325d44a1834103d6330447c8cbe81e325d436580f083bb1ba41be889f1e123c042d888951ce63df433483331cb225041d189490fa21d2438992f112da3e3c4b984db1cb225040cc859f01e202c40d881370cce20fc4b240f1875203c41a88db50622378409240f1a8b20a24103834081d7039c12f804b01d63adc078866b0b6209643d381dd0ce60e941f2855905ba25ac2be857f1032301c40087a090333b2c7fd94e721f616e493c851090032fe44008c030cae498457348018d9247ac86842dd85ba35fc6648c07059e0ad4a828da718de35d216ec5590f42) (ReplayFast.packedGroup 6 0x1c6c9984ac392ee1e1c4bc478b8f162ba43c38ae68f171e2c3c88aea957f2bcc5ae492994aa1e4452b47978f2e2abc3ca8ae68f2f1e5c4944ab9921e3872548c8e90f2a240a547ca8d1726339a546ca8d04464e9465c4a8d971a08845d04a7d94ba4dd441e4a05940a2a7a3c9cabf0f262b0252eca3b14461e2451e4a5b949e32bc15b8c36949f0ad41668c60820b04140878b84949b553c5534a158a5e4f12502cac10f122b0a501ca4b227e295a136ca0304da33d41318d1a9407345c6cb826719e109b6136826919ad1d6e3ad83fd2a9d28066af8ac8937718fc2f985e313761a724ffcffb28ed27e68d188fc93d7088c5cc49d98216307a397cd431a8e1d54696872f15cd27260f081e520ad26ee34b80cd03ca09f480249698dee38ea4b2c5a1294519ae33589bc927326dc4e8879313a524a63c88ab092470fbc721491583c23a1c938490f8b5e4f8a426c84d124124262f985e30c511b6636c944291ff2ab479f8ae0916f224418b46b3916e2a821efc3ef1a5a1acc1ef89b6907b20f451148cfa7c2447a465ca5d14b5231e1e592408f73029c3dc48bfaa8226da45bcacd0f122b2a450d07913a1227e5be8ba908b62e9a44ecbd7125d224e04980970abe4a92447ca59227a295a444cae126be2b8a41ec83d147121565b48b6509ea2c42426c9310f2624ba41fcd990eaa365241ec793147520ce01b8e2e8fcf362c3dc81a11be51ee613b883c8bb701443f387b9018a38c408094c918a90ffe0f28dc4806b176c01a8223009e10a41ff9118903317cc11994889027120c23791bb22de0a44674828e852317740f2916f00b2452c40980371bfa0a42409c2331bc11f4602c82330fa120063638e8a8fe70a0c84647e9aa0a3a023e9c5e90cc910e621c8dd68fa300dc08e91568f9b179c7d347c78bf23cda3d3ca87149607fc51144e1884e1382216c54908591e362518dca8ed32a843adcaa707fa2a7a3a6d27f15660e845434739879e1a1c9774091806e0242067c0cf13651bb6376866d0cde266212ec7390cde097239ccad70ce22962376c9d9133a19c44e446b387de34f44db466b93761b9c4da462d922a19bc487425984b252d2315c5b90b8e197a2b9c4bb1ee11536a708c3088cf277419589ea881b166492488551cb61f4c44d81b10ae649f21a0c1552686492a0f4c44d26ee31ea0eed4731bfd069604d8a6c809703ac0258d4881cf1064357404b809603ac073817b2966026c53683e501360eb453640e78096103407385b10a9a07141a0840d01d63e7a073c0e7081a012c075817b03d21e7c3168f791f6e07140ee86631d36119c5078a010c560692233c66308ce42e4a3b85b70b7601149bb8f3283bb012c0e2817b0c5a3edc0f4840d0f3e039c075944b113219ac5078a0b1422167c3a4931b112a39cc23381dd13da37ec38b946113c24de4339d31f140519ae0bd8fb71f32119c83b8f1e8c5b10340f4879f009604e4075862d0cc631e4328c62b15c61954565462d8e824bea315c6530cae2b1a0f4c0e7081a012c075817b0f4218ac0f4862d007e00e40228969025118b683b81548c57012c075813918a90ece01f803925a5039e206804b02f6039c3cf81d104b248848e689330b3e1d2498d88951ce60ecc9bc87171cb241a21d9c6690cde19b448d83b31251119e98990b926224162206c04b027203ac0bd809b15621e8c55987a50b3e1d244658aa723c231547bc88f508ce2a8474d80b70cae300c36492590819119e7bc91e1013623ac47488992626119c058803f26863ccc7af838f0376032c07080e314962a8c30d8cbd0cea2a7c45388ab0dda1f2c42286510361119e26d90b9081b049482c83a581c239d20d2c0b7180503ae025817b071a06942d8815902763174025838d034a16c409d859901d605ec1f18a8515061d247968a810f3e29fc97e88951ce610341d28a62881b1d246fd8ec528c229144f2863114f10696075804b02f606941d2ce59296506961c680eb009605eca59804b02f641dc7538531150a2a0c5318faf0e921c5c4778f4714f2291433a8769114e398c1be905d0dc229d42d090a881d703ac1c6804b034a16c42a681c51cb20d065089019141d06961c680eb075206941f642a98a0e377a0d2c04b071a03ac1d493c3027205ec72c81a5066a0ce40e2825920e2283c50888d313be1e7c2cf87491416194c98d889d10f20aa47bc81dd1cb2283c50586530682198c5008381816e2fa21a0c6530aae1c7c72c88d30b421d344f0866f0d610aa638f8ddd05523b2c2f191af03f6198c7c942a9a78630c41608c5705520d443318f1f254d07767bc83a91d3600fca258155112250920d2c0eb071a396402583a9278605ec0ee8f99038a28440d2879f29d2283c505865311a6155c59b8d350cc63a2c2d085bf0b8e18e46c3909f28b10cce1a88d2a84bf4b6c56940eb80960e3407585b10a9a097c18f8a9b20322a6212fc04b02f603ac0ac81dd8272314a0b9c749119503ae02581dd01d60c7ca6040eb9a760774075804b071a04e40bd879f04be05cc62981c513da283c50587170b3e1d24329931b112a39cc6fd946126f24e84501866925e23a6c3318a01016e2ff20b9c1730095097e0258259838a52c20eec0eb00960e341d68259063e1ce41f68a9911ca238c1d6855702f61e7c83b9083152a194c87280d503ba)) (q (ReplayFast.packedGroup 6 0x4baa060c601079e1ab4355905912520994136809d07760302355c3ef0d55080e67e8d4504062e62356c3b905111aae061861d079f1aac1e78cb48d571aac06144a39d7a128a355d0591f0a0a2a300c3ef0c011a9e3538d408c03180472146a78d563512300c3ef16de030a272c8cb24de2962271c63709c5030e1f780c281ef24cc49687871261030e06180f71111127e132828b298903de5298cda81870194363951d018603dc1e7ccdb19fa099c6a240f7940632d446d886c8187030c07b957d14ba20f446b886c81ef030c1448a5d079e288c48c81cf13bd030e1458a8f0186045c82c40c385160a2482c849f013a01548ef80370186132c07b861b079e447a24fca8d2a66322a21fc255180d01960328d4887bf1b4c90d406587de0f7c032849f03c610fc35386ad09ca08c484b85e30f2e2b742698e43019a401414193ff1b7a1e32272c49f087e139435343df893e0f7ca3b90b90c021b041f7843e8d831a9c1188ae08c03019424f83df28ee1b04353873887bf0f7c24f82310e46127c30090568e730fbc57246c18bfa09e471b443f80ca2b921efc49f0e4617f41ef89bb04310f7e1ef849f0d821c8a1efc49f0e46419403283df228e272472143df8e46127c13c905700ca078c1ef86ad0f2e178c6f18add174e10fc72187470df23a221efc49f04f2415c141806507be026c0f188ed1c86178c0c6472387de01943538ae48d830a0c1f5406587de019204acb390451019604a8065093e08c4272d0570c0242e2032c0950d820f7c04d849f20ca0194a3b881902461392032c49f012a419436085fd03c61c8c34386792362286c8bd8ae1000a019461a905703e6178c74e8a511f1213bc48a8bc712111c8e04a849f18ba1ce413c91170c7e43a450d912900c63ef427787231b0a1d0c88f4739a2fe415a21cc9d9173102561ef809b093e078c36685f90e7251dc85c82310bc6302c3aa84dd09b618a421c88d5012a127c85c82310bf2178c3148a050efa1aca04ac2310bf2178c314914b288a025473c82ef1d551df624f90b907be026c44f806d12be157c2f1823103ee00140228f3522991d5624f9477217208c46f083df0136139411884410076487239cc49f0d9a078c3e88c1517e655f426d90fb18c21ce4309920b1dda4a1413a9527204d1ce6630849f0e7238d48bd473997e655f4366849f03c631849cf8c151816177c08c83df013609d439c877f0efa14bc2be94a3156220fc6a3875513ea06d46164c6196de1b345f984db093e3184a938a1a98c3127c3668c5d0bf22fcc26e86290fa231849aa8bf098c3127c3668bf309b6334a5f9cc15093e1b343e885db17e631ec63082771c6a4992630c49f18f61b343e8861d18c131ee5f98c15093e1b343e881e31bc2084c9cf8c6197422132605cde1042617e40f18e9d1dda4a1413a917a97e730542ed849f0d9a1f445f98c0a98bb183c88f4c0b893e0f7c04d86cd18ba031426b8a5d1816248262ec7d11731305624f9057046245fa605c06b14092ffe5708e3697f717f49a7901697e33d3c47a46898d1235ea5e3d1ab11e92bce5d88eaa939330d415e49bb800a3a0a3c6cc3511e91dee490872f8136244224fcd49093e336a344c18118f1176e050886a89cf4ddc1f5449f87de127a251d20b0ef1127e5e384a3217208d42ed84a30f2e42e4a3b83df013627245e3872f0d4e1ab431f85f30c2e2e9c3c691a309de17344b48e43228240144dd849f2376168c26784e5820a2482251c5db13922f1c34484a30e5e1a9c35682350c16185c310811d09ca415c27385ab093e18fc23c91a309de173472191bb2009128e34485db13922f1c251872f0d4e1ab42f98617174e04645fc8bf1099e3fec0668e431d3a1dec4dd826515e61a341e78e8718152fc65e386210d4e1ab426f90fb04ca390c34b8af289471a242ed83df01362f1c39786a70d5a188427284a3174224825d3c71b1c852e865f88b988e5f176c57246898f2e176e2ed90b9178e08d434485db25a6176c85c8bc70c3e375c1ef809b1a862f8469f845b15411a265e385db0c3a0f7caa6884c8bb7176c8b58bc717f60f7c04d8b990c3a34b4397818320a23f0c4af45db97f6415c34480a113922f1c30e8ba72a0a2e8484986cd0232415c050821f1732176c60f4ba1974232522edc04f018e008c2ed8d44974f136c5d386cc97f72f1c5fd80410c3a3e1405f80a1223e09949408cb497f7415c0508f0717f308dc5e349d993b235025f9d0570142187430989c9018a02fc006884d223e3bb47ff8b9917e209eca5c4bf18212307a5ebc05700b51ab63568d4291ab23545eb4bc5807648ba519ca33178a28e25ebc86d14b92f1e5c983ef16211a9e3538d42978b1e1451e4bb18e7a1d0c5d84a5394a632725d8ce6111251a9e3538d4497272e4c66d4ba7a1422e86343911e97272e4c529916b19392e4e5cc82251a592df62bf942c94a708846964105820a2ec40848b7c925324a45294b85896213920fac1f503e616dc81b48818afa22025b6c18b11e91e564db879513a52c362bf8fc895cb2ab404d89ce95232c3451b48ff952223ea444cae5146d1e5e3cb88fe8f171e2c4444b5d88da382a590ca4b0136266a588c9910136288a586d3c114792c267918a8695e7530c5254ae594461e5451d4ae19c6a43a2219c58508652b762f18de695af) (q (ReplayFast.packedGroup 6 0x286c03580c1002a025402f81e304ee0a041f7806520b2444c08b83050122477c2ae80a90f2e447c944902d0a8649aa054c1170122078c182803722264b7c0b68af280cb025403290ed00d7030400a809500be286c1f780c1002a025483282810152231c88f8a7d1c86186c5028207173201ac3bd4207a23e03845f840a9802a030496f8095818200540f18065012a081c054822f07de0a44a1e90590efe447c6b98fff196102a610380950182005402f806505060a14054830d287a416492b908f223e1a14a0e9026861b02a414180950182005402f830d074a495a186c0a90506030400a905921121ee2054c2850506081c04a80150182078c03283ef287a416404e8119223e35cc18685dd094602a2186c05f061a0a621d2c3e924c90c369c5868501fd0a1614882078c3a081a04bc0970d65081e0608233012a00541f7828324ca248c7a7938b11e9025600a80c1050a0a0404a82070f2e078c03285dd0d8e54740c6911e840f030400a8281050a4dd404a820704ee019414190590c421874a3d83a507ae4cbc6a042838462030204ac0c1012a0052103c0c1002a0394066828103c6019410385dd0319081e0608015040e025488f42078182005404a820705020a1413b95230c3a416408c86a707ae2ab204ac28107d500560608095002a0a0c518429187de1e5a141c0c104660252109c5b50d39084604d9540820b14bca51409587de2e8404a40978eb6281204ac0950ef5005604a80c100ca005435c86c707de025c42684392296231c88f409780ca005435c82130422177406085f9012a078c30d810500b2025c8a580c31d5600ec01b90590c7209d42e986d72875041604a801500ca1b1c21c83ef0ef500560328211018217e471385dd03c6005414182131dc2390a00ac065042203042fc8e270bba02540f19021229a452c00a82911dc2041421c80f6820b03040f180650bba17e41088e272042453400a82911dc2452c04a80f7020a11ec271865c8523453400a85f91c4e1774313855b03c618cc7fb911b1d463802108c0950182019411983ef04221b1c30e8439109908461f782910f2e084c060823300ca17742fc809503c6188477083a504220412148c3ef01820194141c5dd0c6621b2108d47b0871025641f82110182025403286c70bf21af2108c09501820194363821125121e4a108c2110f1e447a108c6ad012a53ec032883f0506460c06081e30d8e186c3d5821110320a4401b8fa1051a454459c830d266a1fa23d5c6c70f27452c093478f818240848a5878e8d7b44dc09346ad8d5a0256032883f0506460c06086bd22de1e4c7498a17012a24a23c9d2e900c902562fc85dd143645ec31380630e3e156c04a46bd907e248c35e82130f2648a43cb479381821af40328fc103c617e42ee91f10c4d1af606080650c6617743c946aba97e273a34ec5bf0cc918060d088f485070a0c355806485070a0c30045fd8c7217a49a94283907e030403285fd05061af4091913704f243b482c4283818220fc3d580650c6641642f482830fa21a74436c7931c851a762fe869d226e4bfa3e8c7d10f5717f413c8bfe8507030441f80650c660fac2fe93ff05061eaa41fc0c104661e3e3c7806510331b1c09344a38c3a177432c84a3223d204e1f7911e8f1f1e3c300c92307de18023f9c007002e1c040ab478f8f1e01923c9c5fd03c61a5c3f940c181821ab43c9426d84da23223e8cfb10bd241623e6c09b0f2b1e544e7479380ca03043c7c6331d151e367da82bc8eff045c7b9477d92be0cb45434777955e026c4e84755807604a23a5d2171d0d1d0e4a29349027a24d239cd09102511c8e4f7878713e11b063a689f68d5b1ae4032420387ee0fe498440c187de0304101860195ae1e5a273c5dd0945030603280c10406180405080a709ce1aae36381248c03403473a44e780ca0304101900d28ca45bc4268be10d8e307c0838d40874b24b4490878f1265080e0608065074a180480a806522d618e4363951d0d56080c356911f113a409405384e68d5b177431c81e50c3a180c75190d10ba63a1c6db46aba12245bc8c1939916dd180603280c10c7213b62ee8664893f1e1c54243a587de0e9472143cfa8460af21d2d11f17f20194060863903ca180c2768b3b079e019459d863903ca1774363951d1d46180c276861b0cca204c1d2855f2a2a07947648e7525e23f9a1e7c61b0bba1b1ca8e8ea30c3a224c01b88bf2a9a1dea1d2c12511ea029c1d240c187de030216ec59115a5030e30e861b0125030606080c315ae390a060c0c300ca03042f481e10c3a1b1c301951d1dc22e4c52e426595524a0a061c3ef01861e5a101cb9917c204446a040c387de030488f80c3043e1d9435282350406336a061c0c100ca030c2f481f70076460cabf40c380ca21348c185e903ee00ec5cc8be102221b1c6a040c18186416406082650c3a0fbc16e426587de030482c80c304ca0b7616e849e84cb030482c80c300ca55f488f82650232045c2ee80a90cb2128c49c826d813623a2054c61f2afa416403287cd0cca02a42e586370c6a431c3bb8778815354bc500826d01521e4a136ca9f096a2a8a132c265051632d2060c3ef0c0203047e0874b00ca18d43559059018623fc7d9847b2a3a3ee2060c6ab0c02416403283cf0d5a0304237847b12520994136809d0776) (ReplayFast.packedGroup 6 0x1ac4350849c8d6319a433a93391545039e1c580e68d4322a440488710c3a288a346d18f0abe4b2c1e48f1f0c1e442ca0f91148c63262c04d89fc8aa315b426d80af1d92062c9b181268997038c70b85411eb10f2e04094d68793157c40a91710315054e655815317dd0e9640787b6872748fc0c7439189b61b34301937c864719a4256417582ea0bb61c581d482eb01b40ba838b156609ae04d89d482eb0e2c572806d0716390c0ba82e104d60ba44db800313a10ba604d8819155d09ae1c5865302ea01b43d28e4304d60b848c782e90e920dd44e585970ec222547398a651d8a266c77789ac85d3026c4a388951ce629947628b211dde2a1a12dc25b13a10b864fb809b130d09ae0ba826a85bf27b40e2895682eb05d41c58ae482eb05d40b491e507161e1c590866f05d20b841cc89b7155e0b7c4a342e18cde1e1c3a4876d115621e417042e9871601b43d2878702ea157c0b48e7f1f6a25647ac82e9069633a463142e18ca61ac216fd441112905d603683750716390c0ba893d136e0c3472c89ac82eb0e2c572806d1c86026c0d08947112a39cc0ba8a871ce20f245578a4b0cde3df20bac947112a39cc04d87491bf63eeca308a4b071e18c455140e79ce223d2036c0e70e2a01b2073c17500da039c04d83d31192233443d8f1681cf039c16f806d013605d41e98ae50f2a24f44c386531dfa26b41c982bd05c2266c176941b13210bb62b688cd11924fac30b92cf1f8615040b5802105da3a5c31089c10d6a271c7e28fef108d0b8604d88c90e360f1499081c30c2e264497483231b05039e0bd80e705bf0b7c036809b1c7e24f216fc17b00da026c0ba871b07a60dd44648ae50f2a1a843298e91135a19a4192938513360e441f0881d038321e435840e7a93201b61c5806d0f9e039c55788e911d621ea073c0e700da1f3c55781c102da1c9c1d282df1cf20b843ff43a5936e27dc2af81c723da248216fc55f07960e92073cab1136e167c3e78aaf0e3601b42af82df155a23a4558865301ce1e0c9a6945f26621be43d39401120e3382073c2df155a2ac432987cf155e039c3d38a4b22f633843318aa90bba4ba43138ce3099619c455140e78ca61c6c47483752642070c33486970c2a2a8c0738a9e89f3315c6a784f51ab50ca637f874120090b7e3e78aaf00da07044fb8aad057a1c6c30b88e90386292c2b688eb259e4fac7e1854102d60bb41708dfd00423a5c310934d1f722a7c3c182410d6a535455187751f8a211a0e1c71b2ae21be4aba41c180da05a40ba871b078e3a440e08d691c7a0b8416f8e2519d24ba455b406d871623d403687e9079901b647a87e912be23ac4748ab110161c6c3a7945b27ae0f1c0d08e9115ca1e0c334865300da2a7c0e18a8714460ca43d38d7d19b1070e38d8e910d261a3474386152ae901b65438a230652154403684f90d622a8c43b81c30fd61e9c11548358afe14c442f480b8f9e2aba403c7831c691fc637c8f888fd30e2c4af87e913ee07144db47e98f9e2abc8cd838b11ea1f3c55787e9156226dc2cf87cf155e1c6c47588e906ea188430e8a9f155a3a4474b86690ca6185c7f78aa301cf12ec07347e98e824f5a3ebc8a3154d1f3e396817483ab1c54558417582ea075438ac09b13a507560ba838b156105d60ba81d513a10cfe274859710b905d60ba8e3f03aa0e2c12dd49d136d05d612d81d504d60e2c7328175078e0cfc4d68efb133509ae1c588f484b707541c589b683ab026c1c58aaf0fd238fc1c5809b13ee0af439b819901360e2c3f48efd150e20fc3a78783201a292c12d81d5154e054445887cf0e76233a0eac39d0b52059438a84e90a9607546dd9249026e3f0c41e933d10161f7442c81b7082e034c8048aa284b71fa441f809b07163bf45438783201a292c1ce819902ca1c54474856d0b5a0dd455080b70cae1f5c27585590e762dd43d3883d267a201c40587f10fba096c0db826b0196034c55184d50d0a49d47408bd30af6427a3ebc09b154206642cf8375154e13a42a586e703aa1f2c6dd90cd09ee04dc1fd87690aba022c96b41d58b521f5c41a81b7082e032c06981d5154520fe3f48e3f07161e5c40c483782a21f3a40cc09b0e6e27da3f4c38b01362abc1c5809b0fd2453c4fb88190d7e33b240cc74f1fd51fa604d838b0e9e1d943cb87a923c20504884415f8dc21b9c0af418d8aba41ec045807d20563c7a0afcf610b6104163ce815f077240b40c6857d02091f462aa8fcc8f9f168496341c98e2a07223c9c17b09e61e4a3dcc17f0a991eae4c68323064e264a3bdc7cf2199117e2cd877a852712d4149883708bd1e4e0ac870918e51e3e6dc90cc8ef70ff42a486f1207e13da3adc71f27451bbe55a809b13ad1b964fd809b13111af63c281d28d5b34d4a1c8bde8d4f095464f469d95f2091c58b465d9a0a51622adc41706d50f5e37383d6874b1c7c1d243f38dde1b94274854907e63f821d2ce4902da0e92254c5330951138e78f84888663255419844a3a75e4eaa12fc4eb04bd10e65cb810f17bd0fa66b4908287af3ce476a43a585c20c52186ce6d072a0c94795429187420c8476d42858b2e4dba141c111175d09261cd897e840f31dc4da40c18b2e49f2054cb77170209245bc40958b2e1b9c2a58896812300546a4406b8136292a032ce13002b030400a805f012a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c37889a69123029c9158dc90b251ce636487388e533b2c96486131ff50c6e27585a1017a4aea18ac5a106364f0c275918b112250ac70f934307e604cc18a853b0e5225949c348b1849e342a3e8d0b91c5e4822399c2e5116105c61d493c3256236d4943817106a202042d2923c81fb178c07e43b59d9633fa107c3a9278605b4a15820f0ab213ac2d6874f0e4e0ed44658ecd23524eb439992971f061a5c3a68deb14fa142c3e8866310de2ada53ecad921622ada52ec8991a6d29661d1899a91f323e44ea4a53a2ba274a527c1c51cb2283a523c3ad1315290625a8f670cea14947ca49af9482267c19b89ae94830c7419589a6940b25fc4d2496d8b424fd245bc009003e04cc45b45a581ca16924a4c199251d0b263a48fbb0eda2a543378a46858f25b406989488567317c16382c9056630ca501c1c7139d28062a983391db504f6378813d1f4925164a28a8293fb41cc56f49fba53a2a047698ada92d325a4540831d152d066e0cd89d293e30b2464349ef80f65032416c82d1421279e2cf813f0de250124edca6313ca0e7452249d985f204cc17949d7a3be0a3a4e4cac312e51c8e0e287229317262c1f2499393260e7c1d089e09327497c508449f893e29fa4c6ca950f0e2a6a0fcc55f03f21d1ca22881493170fb41ba878301d5066e0cd8a0e92ff0dd40754969866e498a4aac52d2585253654194bd1501251e0d68bea928b2a043c28a8491cf239c54b494393a6273c3c389d4927f12ac25684211c6d134e041811f0252134c8c64935933619bc4e74929a6d62e7a484cebd1f2d23e647c89089247488449f49158e263eb2484c0150095241ea7a8a1091f32bac1c38a8491db0e1c0254097812e274212cca1d143e07244c841cb83960962475c8eb13bd072ea5b81cb12791aae355897291d754a44a1425984b2261a473ca9b0f0a2a6246ac9d113a61e444e748cf93aa26b449e89d30523154c14848cb82da16b43938d852759106e56c86d70835231e1578cac841f10440a885510ab20a7476c91cb1e6a0bc4746820f22d1228e17c88a305e922c617189e70a21229637d8e9691470b8c9f443b5876a1d3c99d93ad0e4e16b40b68f6923da37ac34b8d848e671ccc945489f87524dc2441c6e71105225e02c8df88efb0eac02c82f50efa0be415282a303de278c84a8209051e0a1c2f98ff49127229c73187ea9107394c0d586bc83f307e45e2818a8faf1f5c6bf43b18abe4b2c8f6816d23ea4e5438f8e79002e002400f81330762286c45b41918ab20a6c0c890de90fb054438094491f46375c17c48798f863ae4179487783ce0784179487183fe4372436c00500220fca432c169037647dc6e1485f83ce16f40f085cf0e0a0bca42cc52f0e42387a423c71d0c06557a41fc383002920d638b839f27a120661df8818903b0f1c1f448198342016437a8ee9053a406a150c2a1159d202e1db9063106a3332205c3890029082e105827908150fa667683e9277d119e4ed84668e8713cc3a141e9889e07a21bececd06f904b6162812c82df080c0b747ff80b23c3a198c94d066102563c280948feb04048f042c7858e293a075c05901d51fae3c389468faf0f8c69647abaa7626ea3c4c05911f11df602c92148e9b09e45fd471d8e3225a237ac0591d091ace02c8dd885ef016417b42f580b20bd217cc05905f10bce02c82f285e30164178438d80b20e32346c5d10de9192e02c94748ad30164a3e455180b2485a28ec05922a5118602c8a4087e714740aa43c99c8e22921c5c5351ed905d60ba924c82c701640b1437da3ea3a8219fc4f11fcd062601c8188861b016468942ed8ad211820cac75303290b6616782d885d31c7478a420f80b2083a149c05923b509ae1cf913a84b7543464441d38dea3c92090c09b0f55039e6db8fb881871d4c7f940158f060052036c4db024d0166176806d00b209ac06140d1a6fa2ada061c05900da0e2c559405980b20e2c061825b018601b402c838b223e0ba2061c38b018626dc02c89d106ea034445194231cb2272c3fa8ec681a3030c49e80c3071626dc72c830c81870e2c0368059223e026c55780c323c21f5c1ba86e71e06074a061c38b00b2026c55783750186228c77c8aa7071e1b9c35e40c39e8e0e2c04d806d00b2447c557895f0aa61d245908e590d621df41cf8882812f21f450640598716030c15e838b00b21e2407380c305c201b445f81990b3e15b413687950e921e0c8c78aa709d2157c0ba806d07921a34307861b00fe1acc04b9115140a02dc1498b3f154501661c580c3057a0e2c02c86b101860b843a48e69114e398c036874d01ce05d4068809b2526270c04d86b104da1e542af92cb0aa2187410a83d116423c744c840d18e9239a445687dd114e398c0b2856d04da1e542af85a706ea26dc473859f033241741be8761036e2a8432580cb08224b2c26d85511e3e2a9c0908b21067e022c06883f28fd332241138b908187039c2af838b04da1e5477b816900b205d40368ef928463ed4633818f00aa0534061405981ce05d40b6871f053a0c5c7778f4f00b2187450d43f387e62a7a3e7c169220d1e56466809b11d51ac6543809b13591a864d6886513d9039e1c586a101ce24f44db830d8f120dd418689ac8d430e2c8f0838b11ea026c1c5895f01ce2a1c3a481750e2e026c7a38b21073e) (ReplayFast.packedGroup 6 0xb12469d3e711891ee600688c505da01641818df1207a2dfc2dc8fb90f160ebc9f347959cbe349c15b87b8858b1e544698d6b058a3632469c79505a20adc6bb48c58cc635744628d34919b4f746c594d88353003402c830305d6539c82893ed17fa31c40038009007606a48708ba3127923160188663118a233415c8d5a919b231401882ed0cc60164466804511a605540998d2691a70bb46f885b9008a01641f188d3005e04cc0b68a0702ba34346ea48d38cc6349a466cd5b05a2315a462c00d07c600c4176866300b20c0c17594e720a24fb40038009007643845c488c5056e23346ed8ad92aca262c49e48cd97ea06a449e48c585da41443318c568667093c1998d0a91830adc5fa47b99c3231323cacc8518ca0ae4638477b9fc63b4a018c8b500610e9602c894c8063198c176805914fe29dc3bd879507c6352c5f480591d96353c0188d3507a65114a7294e91d5228245ce8ce11746087c027830100de0e941a1479580b229dc6ae477b85da0e0602c8c1885db1e4445a879100b229fc33182ed00b229dc53a838113490bb6331879100b229fc3ca805914ee35741f180b1018a1ee45418eb711662d5c462818b026e38c404e8abd09660bb4460898085db01641ba8a7505da1dea462c05914ee33a44f288c1836a308a3dcc05914ee3a6c4608b892a2e1ee2460c05912a122f602589a4916b0fe402c8e51129921b64cf80b714c11e563c8805914fe198c3ca43f980b20fe23cac05914ee34d23c8c66310da1e5433187910ca222d465248bb9cf23b7438448b98cc2534245ac0c51166541475b805903d646e416782cd21b647f42a6834906aa31bc2b495351c6219845ab92bd013a53444ef81b5161522ce6b7951703151e463318791156d226e17e8c9e8f2b198c3ca87918b861e423cac6630f2a016455b8e9b0a9a0b340bf88d91949054e02c81531d36310c1a88cab059a1532436d4ad0b86326a3ebc34b07d91eb6a34941303f91e563ca8663236e170e1a885c28f2b198c3c8c651194919de4c68a988cc3141c2d145d18a9a47fc16894ac8b9f0b448ff45cda0de2eca2e4cc4f048e2ee22e1c2c11ade170c12a84fd17bd170e69382b51a6916ee02c8f3b2792411a2dacc4504ce316228ad05f1951127e01c91968607002c13642b38566296a00ec1e503c24162005c8df0606145424f81e1003a002c00c81e303ce16d405f94d902aa0b022dac1e103c6173c2e581e5001616f40f38ab721a6197432f82b505fe0ae430e870719190c0e2da83ab0b6a145446b94bb03ca07840f381eb25d2436c0f281e103c62d5c1818c888b6b07940f081e30b6a235c0f5826311b516d628a849f11ae172c0f281e103c616f40f5831d165652b4a2c8b1d26a2199228ac5150752238a28ad3c311c5127e0f281e706d2237c2e785cb03ca07842de81e72412197c24f879f216232b224fc49f070a240a24fc1e103ce00546648d75056a1f5a1fcc49f15050fde284848687eb16d485d436b8afa421a149c00d03ca1eb2142d0d103e60104a3b4013802601d4066818a83fb3f0c04480cd03f904ee53680f381362692066c00d001e21b200fd315046d006e1c1804a801b007c079801b21aa003200dc5c90b7619948788905119a23c432b8380801b033400683f7003604ec05f8e17185104ee00f80cd07ea0fe42e485bb0b422cfa00fc795119a03cc2e685d10b762404482801f0f061e4493488fd14a248a200fc905071203cc48091bf0b6217342dd8705001a007c09d805902ba23840fd8f01027e396c620840d113609543ae413b827624141c480f3120246fc2e685bb0e0a17246d3879d11fa197c6d0413b920a0e2407989010b62152c8df85cd0b761c14006801b0096242c4bf8285026e04ec460829303ee3f0c05f88b901663012101cb811a9103ce1b585c90b7603cc33090f10406170c33b8515119919de3ca801b06d617242dd80f30cc243c45c8800d26ee51740fd45c386d617242e685d10b8616ec4fc451592fe42e2101c79501e643c41b585c90b761984066801b1ba6090c5c840f38f2a03cc06684cf2a3a0dac2e485c30ba2003400f82030b4a394434d436b87ee03340798515236619dc1b591a511a50dae07991b312160fdc06680f30a2a23748d9867709aa16ac1fc88c111a646b41d188e515c2241446681650e9206641b540f381e62de445988bd013622ea459c0f3118a22cc04d88b4918b074407981d711891a361298caa81e716ec34685c90cbe172400d80f3048600345c94ba7875a429a079c0cd237a03cc1db9082972702fc5c8468d96f22e4c34681ca9727172400d8243001a02fc5c88e510d8e2f54a8e4b91801a16eca3b8ab700b207ea5c0d2f517dd2de63ca8eb723792dbe3a79560967f4c2c24384cd0cbd2bce6a48d0b049a35721eec3dd00292b86472871712152b7e2268ddf09092b7637f85e305f11cd64258e5b1ce6226c3a48f5d0e6a0302503c16d275a281c18c48838752262a1f4c3a111050eee1dd83e895b73d240dc8f3281db08f40764ad79a3a2b5c668824d192d2b5e12282531a412b3e1ad920895872a8404d89c2862f0c641a48316937f265c4df83a313052ad61258c4709ea3402557c78328d12a6e12b8d5c951b05644344263993e323c1318c8894fb42745d1824d170d269e55485dd23a525962d2828c9197)) (q (ReplayFast.packedGroup 6 0x20d209ac00d023a337c2af92cb060639fc09a85411d923c7c8cf82c114ea29cc25a8a788f7f087c2e283ef00b20ea4a8f83af128a07ac4b48c9a8b8b20343cf88bd01161efc2de85c50c5122f6406879f07c61b1490480a10d964ddc321863f024e09ec8fd8eb727f601f407f480d87c6416485c86390d9254549bb47bf81161e7c1f187bf002e1b1490491fb26ed1efe0068ec901421b1490447438a8214c47a1401b8562006a282c38506ee26f2056c2b110d232b4099815510d20ac4656802f026602b428285c70b7205744b686648de327cc04d89848a0b05ac00682b1060621a46568133004242e405092088683109c31340ad801a0ac41818869195a04cc0b58021005e1d441a086f10a0a003429e85370b26249c0568bbe8de321a41588cad005e1d441a085c70b7214f429b846b0cc90d06006830306ba37f40b583408b6b2a7c55184bb15590d162f29324855302641c642959b621c6c3d4426980b2192c154930e82e72d8459382b516b5026602c83750f7218ac55482690efe0f8c04c92e91d161acc31c829502e63ceca1f8515299a0f5c94b8e590096274c4ea87a1130e1bc43a2873f074616c44cd85a12156466452e4173852a3a2c31c877f0c561acc974809907c609a43dc805906ea0d1494b804b0f424bec73c8172868b4ba402c83d71d96411c2dd85b5074a00242d882af05b235343a18d0e852b4ba4134829519da09621a1c05906ea4a5c45e429584d2096404c877f0c561acc745863904d20f8c9748635052a0d0c28a8aa90f72529c941850b11bd0d0e3158059208e002412c933b055d0a5674586390efe18ac35992e901320f8c1348aa90f72016414a8ecb1e7616d41d287bf04b23534a5388de852b0f8c1e9805928b250fc869851505fa1b4414a87fb101a0d0c0bd950086870d0c1a2821f0e5a389a16cc2d91a1d237e02c89fa91ab41fc72c82af1c7905ce2d8837513aa274c0b9893c87af516428a94cd05a20b3c0178c3084b325fc46a40cd84b228e204cc8e31d161dfc31586b3001a18d43dc84830efe0f8c315848100b218cc134830301320f5c01f85691c5a38440668dfc87af0f8c02c909109020dd432383a50b62214c708835318562a0c46a804b294e3f5c5408f4107ae254246ac0591349214e5a08853161d1efe02c8a44813301641ba852b0a7a16b42c2809906e616c4116818f22be03ac02c8375127a27540b989a48eff09a431587b900b21dfc32590b11ede4c3c2ab8639291e318c5a988dc8eff09a43bf8e8b0c72342a3bfc7b904d21dfc11c8c630902120c3df856911aa026429588dda6a20fb246ac5690f72016418190cf02b253bca3483ed07564d44a6381fd227228623dfc23918c648e4391477f84d218ac3dc80591d963cec1d287239ac616c2272c0590b62232c54143a58b4246bc858851284d31c8c1d2862b00b209a498785570f7216841da864b0f06177432f86390c6a18cc46983ed07560ea41a6935109ca3b9c89c91910efe4994548472384d218ac02c930f0f060e942ee88d30cbe18e431b8aa9001a250c2ab80590f7216841da878306060fb41d6834d11aa557c3df87230a76381a46ac0f7038e20b43b7ca0b0f0e283a16cc2d12a6d09a63c183a50bba234c1fc862b00b209a446f8aed11a909a602c8783074a177432f86330c72234c13484e5075616d44a182d90c6e18d41fc87b906064bec2d8813f18560d4c46e84830edd237600685c911e11dbe46e8515287e1bc43b38aea8b6b5394144426985b21e0c1d28eff0bba197c31988d307f21ee402c826911c230ac8b594e51c4a27244a1876f0b6923863c183a50bba234c46f83f884d300343c183a50b922aa431587b900b20c0c1a982692abe00bc44f815884d300343dc83a525f60b643c185c90bba197c31b86350c66234c1fc862b00b20c0c1a48353128616c409f88e104d2120c478c38b11cb48fc3a348e1a08e53940048c69055d09a646e8269187253ac1678c7e91bb2edc1238c3e85b300343c183a50b92177432f86390c6a234c1fc8aa90c561ee402c830312862374aaf85b1027e23841a488e5276e31a40ac94e5189e0b6461748e5805e0abc6258c4f00120b3c8238c2e91c3312446fcf3b299923760068eff0f720164181834d06a6068c6248f3b11aa14bc46f80471bfa05540ae89ef14b9235671d934d02b11726295853b0e8d0e9647188e111ba1e2c2d680590c5642c41d287830f72488c9148e350e9e0ebc46a852f0a8614d4319865f0bce237c01783530a2238442d8813f0ef61722470c8e111c718e474548e191ba1e2c02c862b21620e943c19223245238d43a783af11aa14bc2a186330cbe179c46f802f0a2216c409f877b1881237e02c8373185615fc0d1809902ba51fc0ac48dd8f161e0c2f4865f0c6648a246dca9f01362702391c3af20b20f8c631878b20b21c8c2af808929b24f748f6828124c91c8e82c945907c6318c1fc89c9063e0ea41d689430e462a5246cc51505b20b4461848d3801a2aa432f85cb0c663b8221fc43f19922f3412b8cd0887f234c21f8da291a7094c1288c0e918b231467c82b7188d231670c824f056e2f723dcc651001a0bb43318059060623143c187b905d617b482893ed000e002401d90e111a6235e0068303075e3aec922890891a72e8c4e447b98f7200c433188d30692) (q (ReplayFast.packedGroup 6 0x34451e87490b4e16c42cb84e900a6136c0c48a390762186c75b89911456287450f89df0a92279c38b819902ca212c3ea8e730aea3afc4a4849d088a28bc065832283131e1425289908017003409580d1147a002c09a85b10b2e014c26d904d28ba0634aaa838f146628e40af923723a21cd4729864709ee04dc1fd818b091201d405d942e8017002caaa885e81a303440f381e10016054417840d1801a014c55d812b01a228cc02992d300ea136c0928ad10312063c82c8c6307c60a4e4c58990831f003405383790525034600680532aaa1e7c8ea860327ca1c740cb834b01a104d60958a3a80a704ac02993e528ba48d45198991094a28ea029c38f00a616c496e812b1d6e500c09a899100b20dd451d8a1d145a28ac4ef813f13ce06643c7413580a616c409591d5147226441f986e71475014e09a84ad0256014c0c4818f143a28ec275940309920d2c1a4834f295a2adc86d91b9057247fc51688b90cae2c8a264c98b099112b609584c900a606240c78a1d280604d44c582ed86960d24a71413580a6062409a818f80b251740a88acf05e106262ac8197209a0544451870303ed014e26492dd0ab204ac0c480530316063c76e8fed0a82059c28894030dc217948b482ed28ba10441c783f3947228ec51e83890d790bb62f286650fde0abc3638f81143a28b461d9125145506263f784c902a20bb4017818885db48944414189801a15640a8830310de053c96584c9025637f40c483ab05da0fcc28394cd14390fce27592db0cca18cc6ef8a1d145a285c05b83f30cba2bdc15a90d287e73dac8c842ed86963b3c1764189801a156496581510606053c6fe940325ba3fb40a483f30fde084c1f293e507da1e2439586c90d764fd455e85770af615f40c48373084a0a4c25644c982562642176c3e507de20348238b7f032e51dc17693dc892316f481443f996ee2ef41128bc287e3157c40a818b03264d340b38e04847717841b5412b843e04ac11d819685db029c9bb4263801a138a095c26307ca04ac1769209217202849bb85b70b7e02840f2821f0c4e474c768892b03161d0c718421984ea0862176c12b043e00343318aa91c4e3a2c4d385dd0c4e157c2e5819309b201f49ef8167157a0082131c26307c6087c186812b0efe51a41d7834b2a3e0fe4a56831d0ced083e02c87a105da4a5c10788df0e9a1c248ff42ed8e9e49ec349821a84c704ac1f6821f061a0bb413187a1087637942ae8ed109b2022c2a0948084c7003402c821f061a04ac176830307da026400987830f361d041318e7f02ce096478f83f084c700341f687410f36087c186826300b204ac17683030132004c8a68b2b092213aca6d8a5d15762b440a48a35156e0a4ca33449187da1e0c0958099043e0c3402c825907e208b4a6643f1956e0a1e1a894cc84c70fb410f830d02560bb402c8f69140e10ec2fc874114ba0ec2095c12b244a05b410f9469272e0ea43cf8197092250ac4c589a513a627440f583370dd21acc660412b8256517410f805907de171411dd04d0443178c0fb412ba806124429387e9025602747b58e3100a504ae00684c90256149c3df83f1043e1fa496e8cd309ca2d5ca8293f9055e1754a938eb706060a1c13187fd2a7e08ec6fe862906e6177c2be91ff27ea08823fec11d0d9624a211dc00d02560fc426485270f7e1fa410f8cd30bee0a1c13192dd2a0a4fe415790cb2a4e3adc181953f024e37f41b98b2b047615f40c4855926f51fa610f84db0fd2049c96f84db0fd2049c29380bd025613243df83f11d6e0c0c10f870d1252098c14485a521e63d3438487fc8e1b0034181870d15761c22131c945111e07ac13147e989920fc4095821f011620d43df87e8906b43cc2f98629198e177c4b687fd91be47fa3f4c21f07e2149c04584db09923adc09587e9266e18a436685df0e191fa626483f10a4e3adc0958fdf07da1c3600683030f061b1455d91ff04422d5a293c4c907e204ac83d8526844325fc1104527956e149c2e08fdf0d8a318c1eb89448a4f2adc10f933689cb084c99b44c9843e065a1f8c3f1092112961c4804a8923087c09ac19702690fc60068eb7060604ac10f834b06a2065ca0183ed0f0608ec36583f1024a04a4053841f86f23b221f8c00d157622ca11dc70912fe26bc69c84e51ace08862d888f709ca107c46583a1136107e680980a11486428209ac3ef0b8a0f92095c21f0f3e55540fc855f2596180c10d8b2b07da0eac09581930a8222f45318a4503fe1fa4a48412b801a47543cf83ed069a0d2c1a4834f043e55540fc855f2596180c10d861b0c1e2cac18186a5020201fc09a85410a7e14cc2128e7f0e8e124426a8eb919be08ec45c84591b5e4d4478f85a121b652b409582210e1908ee0068cdf09220c0c08090d3156e516409284a51f8a141c330812b261e1164110c6cf099221243fe823b063a077a09ad1d50f3e0fb41a583ab043e157c9658603043655540fc88bd026a088452283f1191104d6006879f07da22f48ea83af069a0d241d5821f2aaa07e42af92cb0c06086c30d860f16560e3c181811d026a20d44b78188844351641108527048e335245ec21f0f3e55540fc855f2596180c10d91d503d60d245958c9b19125334160822525ca06245c548359d6e087c5418a4513ca2a1453c8a6307e21d2406986751de6) (ReplayFast.packedGroup 6 0x2b9caaa8a8281a31294aaa872a803f25fc00f8f47141e282c3f588951ce603448aa89ec81a31d2438b8f9128c219ca00fc01b12fe007c17d938f01a2282c4f083890ca619bc6a181dd1a89007e0058a47141e282c4f687eb1326007c44a40d195ce2a0c5078e711531025606880950e5a1cae02c80532ae503b64e9800b22b9003600680ec8e1b003456d431b801a0c6a074c00d01d11b0e00689088d7b00349454693801a1df20c8c00d032119f600688648837003420d420b801a082a194c00d065119de006880a8cbb00343e7464d801a211a1c8c00d07210416006810489cf00342734629801a2ae230cc00d0e950ffe00683fe8bff00344bd45d3801a243a2e2c00d222916f600685fe8b2f00344014571801a4e1a1e4c00d079115ae0068ec28ac700343d84273801a09ca293c00d0cf913de006864c89cb0034966438b801a0e2a271c00d2abd13260068f1e895b00349be449f801a3a8a24ec00d21c1123e0068eec889f0034704442d801a1f9220fc00d2125105e0069004881b00347e243fb801a4f1a03cc00d00f10fce0068f5e879700349e543b9801a249a1d9c00d25210ec600689e286f3003442d4359801a1eba191c00d24a10c560068a5e861f0034986430d801a3aca16fc00d22190b26006920a858f00343b14281801a3ee213cc00d1bf909de0068f3284b3003484c420f801a18620fec00d1fdd06c6006887a834f0034743418f801a3b220c6c00d1dd506260068ebc82cf003474e4163801a37120b0c00d1b8d04d600685d2804300340104095812a0c0c0b1872d001605844e989771506006c3c9878b13fa528400683ad1d4e3ccc298813482c30bec0058785094a24f44d288cf1402261c1cf8f47133502560b1800b02ce1e14252893d134a00340b181670f0a0c0c00d86e9122a0e144d688871cc61d7470d8647139e136c04a8987061e39ec05e8b0c812b1ba42a983390f0a0e1448a88871cc61d743238e1b139e136c7208563110a02542d88a01071e1c4c2d3872d001605841d188571336105c99a89c71d7e27042aa8667093e0c520b3c00b13a625dc5278a9882c727540058979148e53e209ac3b31fe1039e32980991b1d03465668acb01a22b1c3c289c3003629d4396805281a31a9439687a10d4a1ee41f740c19ab22fac12b8d4480a701641f2838f00a627444e989d51eba22a4005893d00b20f941f7878301820ea44d640c190c23c82029c05907ca002c0298977075a5282029c05907ca218c1d6805907ca0ea42cf838900b20fbc1f2838f0f06002c4838749003e22543b0800d0712167c02c83ef0f061d2400583e5071e007c44a875f0dc221dc3e488850cae0344029813705ea0d7483881a701823d742d888a9115a1f7416f816312ce250488682c7251d03461f783e501622034365806da2d604a2029c1b1033241c44a08f2113d9007e7398fbb05bd002e005801f00261874a01805310c62a0c4a284a51349014e005806d07ca0e3c02987830026500c044861d1f8604dc9b08eb7075207f439d85b1015e1664068838901ce29545748a97141a15c40cc88a70f9606c486680b125a62b22073c00b01124d847e1813700261874a0180530f0601b41f2838f075207f439d85b1015e03441c4840d1ca602c405b92d3159903460068013001602249b0806d07ca0ea40fe873b28063f0c09b861d071e3adc82681470b6202bc54c8a5715ce283c575854b153a05940688abd024e00840658fc500fa252456a8ac10cea15aa068c4dd09aa136c5608ad5085a2b2a057c9d113a6394c4ea406d80a61e0c0099403003e0962029c00b01124d841f783ed00b20ea40fe4031928e3512009c01f0026394401891c3116a0962018c00d001602245e481670abe27bc7a7881526c23f0c0fe83cb204e01646fe802105c6414498680e704820dc2009c00b01124d8492780590f5a002c92780590026536404c801f0062022440a93611f860f8c3d08fd700a607f424780af01a1014e1f1800b00b2004c04c801f0062022440a93611f8605b495e936d21b2034200fc00b011220549b08fc30562004c00f816d257a0ec486c8053249a0aa43dc936d28d20ea406840538016007c15892bd076216c43bd8f691f8604dc912946907521e0c4c580cd1382274c4ea87352821007e158800b01124d840fe80531f860eac1f6806d003e04d43658128826b00fc7189505157a1b0c4b2401f8562002c044936103fa01b41d583ed2386014c807861d289a3f0c00f92d329ca1c32036c00b2386014c0448fc30562007c11f823d04ee23340368e3080a70034158800b002602247e1801f102a4d8402987b901320eac05783ed01a20d6411f8279119a1e0478f87a10257059c5e440d181a2059c098813327d653543d040d1801a008478f94f080a7002c0448fc30562007c1f783e5077209d414093dd0f420f94158855f1832014c3319208819b006c4e84053801a002c00980891f86007c9b091ed1f7e07f40b382811e3e4f72005c00b00a61322005c3ab07520e3c029800b02562a444c88a3d146e28ec44982c880a70ebc00580530f720f92029d4370f361e0c2d6800b0256493c1d7874f00b20c3404c83030026083c9d68053019a16c2029c00d09d62b442d08abb1bfa2adc2c9818f089e107c08f400ba80604ac005838f0525002e00581350256)))) (q (q (ReplayFast.packedGroup 6 0x22d40d9863b00b203449ae894481a305ec0d9863b00b22a0c3968faf1ca2068472c80d1199a23bc30d8a8514c629d45228a79284229ca0d9c05903662694a808059001652aa28dc1b300b248949149223201e269453186690d0a1c444ed8a450332059453c80d3036e1f6428d880914e64cf430f8a1c8c7701644f2454180165402081cc2102062f9a1cac5e313fd098e0ca8c9283ab18fc121419f80a6075413184cf01c6112c70b90810a8210849e6893f0d36067c31d86490e95098e02981d50d3e0e5431e8e4312fe06841e180c30be61a620eac63d04c6014c188839501362acc3368e4312fe07541c48da48cdb19a43368bd915450e5602983110db219a45ec8f470dd90bbe1ca82ee8dbf17a46ff46d99e8e014c131863d03421b642a08e170d3e390c6b046d99c863584822869e83ab18f40ea426384c618f60d98459012a0342177cee90d610a9e4e384bb1381098e02987a4849f34246ad824f17d907ee1f981ba833f02ec0cf92f680a7136c02981fb017604920fdc4db03c2014c0fd83f3024a07bc0dd91831ba22df202bd0d7024a049c7ac8057099107be26d8125017607ba108c6cd0c3a1e8a0fdc0410076048a0f7d0d72a79014e0f780530906136c03641ef89b607bc6e8917f091107be0fd821101aa07840f783f31d6907ee02985a109b607ec23f8dd11f9e1f0a0fdc4db01b607ec0f0848904c645fc1538d6905dd158604d8ab085df187435f881315e50a9e366861d20ee1e8a108c4db1d96306424441fb83c201641c68ecb20ee098a0cec63f0d45014e029819d001208820dec211117e102c558419d89b6078406d84c901aa1d54010405381aa036c26d81e10db2014c010804904c5014e2f18053001207ea029c0db01aa187436c82a70c3e136c36685e30c0e038c21281ef00b20784010819d01c216bc278889128ee1d8c0de80530f4506f60f083f3004206740de84f10b5e1dcc0b385d31c2a0bbc2b0818d0a250a9e30e80e301c2035406d84db03c218f43ae81f103de008430386a3026a06240b382a705de1b7a3aec6d90e5118f606a80db0c7a18ec3a546d98c3a136c36c90910eaa411a36cc0d501b607840f7802105de1b643ae84810c3e1d8caa1814b0ac11d8e0a38fc28ebb136c8f584db1f9e1b640f081ef0eb90bbe1778ad91ea51d7606a80db004215840c6888a8db345ac36c474d8f461d3236cc0db0db11d3688f82028db31b6406a84db0e9a1d2c23781288e9b136c24181288e9716bc83681e1004213243a546d98c3e136c3a6858d03c21ae48b58607132a1b641f980bb01aa048a3a6c58d0afa01043a5c049090d1b6625684250db11cee1128cda8e6b155c38088a305ea0be4310873289973e2c2b490d90b422e3a1ddc0151afd0c464e78ae315ca23ec1c4831112e61aac8e683bb0f722b1c3318651016e300c2658689875a09da265c037007e1a245d443bb95ca2b8c18886ab239a1cd44b981c5071203ac1dd8459012a007a075c05901d60ebc84184cb1e8e33b46b48cdd11a91cd63c18dad148d0e4e1dc83928d4f162c2c28591013e38b4339cf07031517363c18e4327ae1e5a2e1c3bd19650c4657280138622004c501892c84bf144412f434397c61a9c6a5431194163adc5724293a74e0082148cb2d1672091458b428597ba092c67c425f8b6207e60fc91f283eb414c0fa91f283f313e412b8c1c83eb2ad460e41c1a9ba002c475418183ea0a120a9c181044e459c039408182a602040e08059001652b40fc83ad02fe52cc49b41f98f7202040a9940303824f9ca568059001625fc0bf893682a71ee40408ab72a0a070402c81530f3a488c8f1952d21b5054e3dc8081156e54140e08059001652b415b82d1059a436c8ff8c6f155e054c4bf879f13a20ce449e408183821ee41a5825f05220284040879d03f10a461a8834b00b20a4c2e1831104aa0a445f18bdd05fa2f7a188cd271a9634d417e805914c50a4e64d8c99056e0a4c5e58ccb05fa21b2149c89b0523299c32b8a6084bf0d2c3dc9225010107e6914900f0cf2090a0eec63f0269054e0a98cc28383002c02c87b903ba0d2c0fc808183820d443dc80590016187414887d70f061b2c04095171d3608dc0938d8b10424914615834281031ee43eb86cb0c3a0d441a580590606002c0948081046609dc188825f20e10a463dc834b0d7e0fb212fc25f13aa24f44e989a5130e0a444d6425f86961ee40e0861d12fe0164005894504be2f6a0fcc34b00b20c0c005879d1d7648a4247900f0cf2184c0fc82431ef21734618425f8016016409c81dd0696262a0eecab71d3615320e0c29300b2002c4c589c3127a274c4d28657066a07ac65f413d81a204f44ea800b29e904f6068800b0382456c0ee88950279077673981c514ca25ca0e0c0d11286274c4e7865304c224d43a48e7d038222aa09ec1c512ee1fac4b940d1803e03440ee89d1027a16c42d08557027a16c427588c913aa16bc72c81a1075a3d1c84189ad04be09dc4cd8891073e43045ab413d93a6273c32989d50e92250c005893d027a42fc4d241dd803e261a068c01f130e0eb49f289d0803f007c3c19409003e03443c1800b141a283c4a088d1081601644f2813913160d341d489ed063e077459b864c83bb056462940d1948e1dbc508401f92fe007c50890bf11f1007e00d801f01a2) (ReplayFast.packedGroup 6 0x266a1c5c31302e202643cf80d10a2a0cde0cd86e9012d0c4e0b880990f3e1b243ce83e301a201642f290b30e121dfc3c48fdd06e6163c189833707ee0b0219bc6a703950c4e22c81b5801606520b8cab702e206d40bfc5ad24120164a77874f0396132c0bf41b582e248241f18b570f0606d44bf86a1130e0e844ea41b58f0648241f18b5702e20cdc0e58ab70ef63f6c068863112fe261c0e081b506250cde4bf898714b227520bfd4ad2412034402c854d05a20adc8ff90db117631ba0b8d2090f0652b420d8171001603440bf88eb066a0cda0bfd2090f062adca56841b02e2002c0408459012a41c405e805906060f8c28284c904f213c4297817f0a9a04cc0ac812f06e622642ab85a10b061d440b1838b0a7615142fd82888a5f002c19bc97f127905c600580d10f3641c419b8339064207040b889568837002c90494ad00b20c0c1f180d1156e1f2c3ce879b0f2241c43a7833706720704392852f0a1601e4046924508365352392d20901a20164384903123fd14be05e84eb0b4217fc85e8fd70a5e1c9440f47cba4121f2c04a845901011f2e005920920e203443cf87910f3e002c3e593a08f9f2a34a8047bf90d21efa3e5c72d0f3604f23e4c959234e0fca3dfc2f920851ec600987af8ca6066a033c52d0a62019a3d6c0c5017e120c04f8ad28213304c0848b8a8f2b18e43e9478f81e62682388c71120691dee01b803f031519262f284810c911dbe0488a9b17dd1d7636390b88deb03cc37a81a513411c46579909104051bd637a87830f3a26942528a828deb03441f745c38e4200bc2e14631877a48f21edc3db00290c3e2a8830e801b07940064017802e22da124c249137d170e38d885882ef05dc2e1450581ba426a1c1c3830a0918660058140819b078c06641dd83ca07722a8c877060514e62a8830285570ef429c816306da030c15581348b7b079c36b81348453087c114453b83c616f227fc0a70fcd0f261de83c8871714ec1c5449d80b2186221cc57d2a61105ea928b8a819f033c4cb43df965a2ce41268b46872f374487584888667026c1c4838314e10bae15888ec85070b8c92c427f877a1bd2083cb171672094c5a3410382062e6c0838b828493026c13f8249133909fe1e98397073218c20d4c1a91aa5040e0818282820b2e740828b8a8353094c651410584a62e62066c09d00be008200fc27906e10016828805905d63b2c00f80cd000a06a462b400580b2041422480cd003e00141758ecb01a2414415b8d27035318743b74105819a01647659051235e0e343dc80cd0c3a0baa066c01f000a016476594e705d64fb482885ed15b21c241ef8fdf248a0e34082876f0f122b447f8908b019a0ea492340cd81a20334190833912ad04161c6803b0012001c06881e10f2a090c9bb8db5020a06a421c80cd15a241f448940cd81a209fc06641a991822ed2082c10504160cca00fc01f0bda191c002905101a20164a7388c51d960bac56c9325235e1874328401f800a0164a7382eb20a217b40f08351093a1cb41a5838d0e82187420b87b903521e3c4a1875d003e272224ed3ed000e0164922824306a20bac002834b1b6a002482881e109fe034424e8a97063e25d227fc0d108730c8419c849d12ad007e0e2801e835306a406843338f72199c6e641a9866606a213fc71117b506a65fb82b71775065604a9070800b13fc3bd805929ce397c1a88b35166e0e340d483e3000a171c9228195263a1e7c2d087b883530164a7384ff071a1f5c72f4005871a0164a7384ff1cbe4fb400382eb00764b949bb8351048636d459b8b350f1e0024002837520a217b40f083ed087206a43c187411fbe1c2413f8677025205e43c9c6cb1e7909fe003824303963a9c7a2853104fe3fc428d89250096195c491478fa7da00ec828818a8ebb0164a7380f7128602cc3ae44ffa0a20164765876f05d61e3c27f476f80b21dbc331862b235e4c3a3c7c0590f1e168430e87088f1f18743c4477f8f1e1dfc3c4478f80b21684384877f8f3e0e3227fc0591d96539c27f87ef0c564c8c02c94e720a20e349f6803b09fe18ac3f792d30bda3b2c32482eb01a2235c69584390c3a22723bec7d707191dee02c8ecb29ce15fc2c7877b09fe1fbc31586c7090d1dee02c94e706ae397a0eec5f303b90956693825519311dbe02c92451edd1d768288bb301a21d7436b8bdd056e2f7a3aec2eb00b213fc98e921b0b420e3430e87b88eab0a74178474b82da1c7c2af90f88997132c0624711863e239a376c00b07191b6636c82cf056a2d6236ccb2505722c6a34dcb5f05862c7a203cc6f26d2101a34cce4328be53121fdc71b07f64c82343c1892661016e648910f00b51a1694b87a28cdb1e642474107820e2dea081c10b02050a0e1418c2089cf1ae436284e68c931b5c9a5463d851a0c24145463b8d0e146a2dad4231e8e478228dc18926410a9e2da809b054d0a566ef85e70cc906ce0a4802082f707fc9d940eb852a3f5a068c05901a204ea073c8670b1a5582068c05906ea03440d980e70f722694a8080eb1f5d039e073805901a21e7450240e781a201641ba89a50096394454080e726ba05ec4f240e780b203441ba89a5009640cc53181b312a23944540832d1506039c53f41b380b2002c48e89a51d6e438a0bdc79d0a35034602c81b30c76034475b895081a3)) (q (ReplayFast.packedGroup 6 0x1ce0398059016d01ce0398033805a3b2c04782e500662d1a05bcecb005901ce03981af016d023e0168dd1011e05120d7c02d053a3b2a039c0b726060b8c29b802d09d6442c6df84ef084e07846e8821f0c4208c4107862f00e62cd20a2c4eb165a0f7c20a82d880e713ac5878b4f16522bbca3c81db009e009c039897d12b6230c4b887b325461bac37183010b66051459e82010756252a0a2ca8b065a258a05bc02d006637442758b47082a0b64596808f8c1a522a019c02d1ba2191c02484eb1bda17bc0f084ef09e214d41ef803315f211d40508b430042083430f823103ba4f6c8e08b4a80e32be4019cb3904ae2d1a016c02d008a13ac27885370bc607dc9da8156805b023c02c858b0b1200b41728071016e14a4299916b0886023c02c82d515f20b6412b8b2d00662d1a05bc207011d01c605b837080671b1c87e402d969e00b405b808f00b20b542138b0f16821004019882b0f760f7c062918302020b4c10f808d02322bbc0388b06816f0b5487d402d811e016416a84270a6614a405b844310a62d3c01681450d8e43f4183402d840e2c3c0d7802c828b13ac2d88b0103e6273404d8aaa816f023c21380b710a600b627589b505622be45a78b0f168210040168823104e1fec3e09179028a2cc414e8b35064a26aa103c059167102de05b8853007617a4275853718ee4a540fb40b7811e016416a80b683e713ac0f9875910aa2b120f9c1f308b62dc43ac8b6483e72bf43ac8b02816f02dc1038855162607cc12b8b02840f13ac56289cd136a195c1bf8b66816f13ac16181f30b6202dc56241f390aa2c4c12b8af509ea2bfa05bc4eb013602dc555838915f9023e275852918320afc103803b209e07cc823808f066e03440fc825f18ee1e3a161cb15160606bc5b44207857e0b5419885e3057e306416a84ef09d614dc75482d90c3e18845968dbf0e1643f40fc82c318ee081c1bb89a2858713ac42a8abf05850cc629a85371d52539430f86211b7e1ee459a831706610cde59a8b0f05a22d3a16ac33718320cdc16984d70b0e15e424690d10c420f9c04c82d4866f0b4c26b85870af2016419b848d07cf0b64789433785a611ec02c84d90bb60f7a183cb2d05b32be41258b3885ab1e5c3d48b5085a714cc294916b08850b0e2d8895d013624ea15fc045220109a62c58537057a47840dd82d3240202747c54247965e2c641238afa816b0c1c4e180b51221084e41f88a081db35041288ca2819314144ec8133195a1bd2004c6630b3600243f786390cca17a4064879f0bca03b468c82130dea09a41ad82f284d3002431c86650bd2179407683e484270ac4109836706b639ac374800b066d084e10982d505863492109cc99057e3272076c28701a1032600487d7001218e433285e50bd2166c1f58e131a320eb400a8757007b03b40cd40098192166c82c87ef04260324331859b03c217a4332816300124e5c13491d507ca0eb416c800b0336025c01e818b23ba41442d8834d8dce414a01ec5e903ee07842cd807b011e00f400f8ddb05c607d4a1485b085b3166c06487ef0cc617a41f283ad0cca00248ea83e70e56072a134c59b0cc603243f785e90cca00240f0821302c600ec022818b05b20b9484283ef0d9209a216cc0450076062c06486630b360fbc2aa86c9174e09a609481ca80131bd45bf904723aa002490d905307ca495416c40c98b76034402c86630b361ce418983ed0fde0ea41d58349069a0f5c16080c9216209a430e917b1656070239cc5bb01a20164331859b0fde0eb472c83ed07ae1e7c85845bb80b2198c2cd90470b7600ec3c481cb025253f439c84d507da0eac8c6478980b2411c00485e90fde199431a83ad034239648d046e9a0e21ba45294555a0b2430c02480450a5b07d42d844b18a5a155426f840d09611c9603d801e8b37198c062859b0f3a1e7c392872b21211dfe299853a8e4b1c94331459b8b360fba392c59b230a084c3f787250c723b3c09a803f0bca1412392c59b07de3e7c0b846a1875e0da215dc2bb2a0118c63508631186205f45c546a18d4254940be8c548d4330dc0be8b8c8c63091484e459b80b2424406880c500163a6c2cd8351236a30aa2cdc0c500b2002c74d909101a20b043f780c50f7254142cd85fb86920fb22cdc05921220c0c068817107c61e7c72c827721620abc916455395a637fc5a54195832a072a297c151288d0fde2f290b11fba38443f7417182e21b140b8841b0bca0c4c148905922a212443318aa90a760fdc3a0896100f229ba1fbc31320b205c420d86631ede18d455483f705224544716852f14de199c4b0452f8e82106e2a9817106264164297841b052245443bd87ad0bba05c22a9c31319f605c482c852f07ee106c148915107ca1efc716835f28ae0bcc821453b87ee2b4a297c17108360c4c82c80c50902120c14891510a5e0be41798e2d06be0f92297c0c50dea0ce4434896d11e5141617c88690de9106e0b886c50716106c179831320b20a448a881710cc60d7c1ae8e1088370c4c1f2438b871615021fbc4830cc50e2e189905900160ce61588cad1c1e21a2189c313001605c404c879f0f3a03441ba86470f0641c404a897f127a274c4ea83390aa61ba42cd871320e90c4e189817101321e7c35d879d07160f8c06887830396066c04b877b0dd23f6c4bf8d4d051a) (q (ReplayFast.packedGroup 6 0x1b541c940af85ee0d5c0b89091050600240058483012e120429785b128ba0e3c09b83190f3a00f4729882d015d0c6617b835702e20a0c0058375063214ac29e916b03250dd614182f706ae05c48b5948286af0a0c005800909060d463bd86a71fb627a2141c2f705060d2600080b9066d0d0e8d794db0e02383219bc3ad06d10a0e00481cb05ee05c48c185e90082078419b847b017200045548df70c6a0d0c0b0801f0b16161403b8283024d0d0e19b8001249d0cde00484590f3a1e7c0ca80011f3d0cc67ed8258863301042f487ac85ef000489842bb85ee0aea04ac79d01290a8e03b811f0507018402e8dee84bb40543648129024a00ec0539047225e517211ec2e31dad02e605c800106ba0f920f3c379033d02e605c82c500120c641418483247212042f485b110a608f429d879d03cd08f62d681e7858a002418c80b9047a120c8c185e903ce0cc43cf86df062208c412e83ab0511097612e8b4d0aa5079e00480b908f611bc16290910bd216ac0f392ed09561aec3bf41e78f5601040f3809d05460082198c6c50f4108f684891830506079c8b783670d26176a05cc325058a02e4004847d00021b146fb90150c6a541c183835d047902e6162800901720cb41718319000216c45b981f4865b16848e3432580020f9205cc009058a0c6482393f324b23b2c00080b90a590c6682886d705ca4c7476583a4862744bc1f242fd889a16dc2c985a122690b6e1b38e10858b00041f283ad16e605c215cd3231d150ade6ad8ca904a6351a157ce451a590a567bc896d21b109563cf879d032904b6096855913dd093e2d584a0847b11ac14a422d81362a1c170806b0f4e034c1ce87f71291086606880591cf2101c61e420b857a3be48f041df80b208b49fa8e0e8367026c3c181b30c3226220d9c00305c105f60088219151104b60a781b281731b1480a404b81a201642e884cb156d0006000838c804b0adca9c40018096034402c82af00020d4401294e91ff600141278e5e804b0d441a980d100b22adc18994ad1d6e41dc73d8e0f18de173c2a6400180b20f8c09687410e121e0c02582af290e1acc2e086cf0daa000400281df0b8e404c11e80a125ca0c0c01285070a0635bc7c58459036a16b48078de5041605f411b402580b20f8c09687410e121e0c02582af290e1acc2e086cf0daa000400281df0b8e404c11e803d0142034461e80b90cae1e74012423d86063adc83b8ea70f9219dc70685311fe203120efc3e305b60c4a05cc7b90cce188a012c1b50ce6072a000c0590e1213cc972800507a6034455b834316660b0471485070a06098c130817d0d5a0ae412a82b505fa2e2c6508ca5004a043c22d8771104620ac3fd88110f7a077c1d380010eca006c05c417d84c608f41ab8059060600e45eb87c9004204bc9c98545039610dc04085ff084904b615780d100b20c94a2294e91d960b1415b8d39172e314c6988d2302fa04b2157c6c501310a1e36c832c809703442f185df055e012c72c8287083508a6005815880970abc2f085df0bba178c19b87450e7e185c307861506ea0c6404d804b0452288a025c783055e0cdc30b85e30bba177c2f087450e7e183c30a83750632012c47a82af066e183ca1d83c10f490c664c880d1299a08a602c833106920d441aa816d06322adc116856927ea08a43d28577256637aa1bace591cf223d2025c05906ea0f34025433180b20cc219bc7a9055e1afc342433186a2383c55b432d8d362d52157c5e30bbe0abc02c85b9005e0c96a6680d0855f16e42f185df00b2034461582af064a0344615835100b20e3483b838a864b178c2ee80d10bbe30ac1a894ef156d0c0637a8a7e85b34cec6be42d580b206841e18897001a0dba159c2b300950b4619983830f1d0ae627e8bc0856f0ae416882b71a510ae662d82b918a1093e12782d11c32311a169c5a107690b0e0cd809711421e1441642bf8d3a2cb2131c34b06a20d5c13142b38d4a390a14cc63920b109460f081e5241108be23d8662835306a46a040ed81da2f9a111c3890cc636720e1cadd0385083e3018134835f06bc17886f4841b032446386f4840f15eca07420181423e2c28241f38abe17120edc2f30de9023e0478932837f544c1f541af8566317a0abcb990e7634b20a2caf91672094458b41398c7e18cc90440b780aa008205acadd02da389414e87550eb608bc8b4408f811e1d944bf8910811f1cbc047892081530e8c520408f8eca02a4047889c815301cc486408f811e0344488840b2441023e03987650562023c05b8009018a244441f8917027224941d68931016a195c6048bb50ece30341d681a101ee396483b81bf053251b4a768d690c3a2f440548bcb0446246205bc08f122e02dc72c891e816f023c48b8783016e0e7ca05891a816f0c7c04789170eca24440d083ad0b5e03dc039878302720ac4181864d02b231b2047c1c5122101ce04780730ab21d9407b80b70e3e0ea430d861d142503c600480c5156d02de039808f08222474488883f1d6e245c3b280f70ab2247c1d0861d123203c418e81eb163e32ec1a5834f1f065162039c073011f1d9444e4073926224443c187870622180c205805901a2227c48f94631236187448c8217032e21c2019c4eb09e2520c0ab402d805a3b2c02c808f005a3b2c02c807300662d3c59c8759168d) (ReplayFast.packedGroup 6 0x32b4018403d858a0bcc00080bf00161f3a018c0a10a823c1a009c0270002004c018804f00020f940138001015e004c85c80a10486171c2df85b7007a0184018810715e20ebc1d482372196087493280630f26049a01ec061001600f40008013058a1d041798cad2a0101860188001015e004c85c83e5046e0eac1d485f913760872027d35b07c900f60138001007900c60008031004e00f600982c5015e42e40509391006737248424031800202bc009802707ca00f4019804f0382000405780132172009c1f295130b7e16dc08282af0062094c64d8225191218940309162809f041488882af0062094c64d8183044a24346448061021100f601e90b88067000405780130f3e00ca01ec00b0ef61f42019c105007a00cc01881c08067194c18840319a6a089c65240138002004c018812900661b2c92740338002004c1f280270062047c1d680a726ee16dc13d803309a618840fb4033809e375c009803102521e7c26f800107ca047c1d483ad001602bc39f87450e82097c022803320aa093a027c00107ca009c0098031023e029c9bb85bf0b6e0eb413d8129015e002c03384d909b6133c35580ff231a07dc6e680710546294c3298b48806300041f283ab00020f941d783ad0082004c00580310f3e1b2c0938f6b08b20652018c00107ca009c1d783ad00261e84396800b05ee43ea009c00107ca009c0f480310bb6004a018c63f1bd1004e06084a3000202bc027890d00ce2554128818b008a178c98981470cfa477409b81e907ca0e3c0cd83af0b62000449980311ca6004c3cf892e809f546c0c1804f1731030601381e9245600041f280af04a2029c6b483ad075e483c97580fb1aca1b2c2d5842300e21e8439f87450c5100c6018862d018100c6499891b0cde00c2027c183009e025e12b8b7a80cf00041f2802700c2025c08f8066812f009c00083e504ea08c48c04067804e00041f283ad06b6072c0c590510bc6539411887fe80c30ea4410405d9a0609346a0404f973a060c69a402780020f941d68001015e51dc904805d0bda45f410f94e720a20b94118916b031629f40e5810100c2009c62b81ab1279009e6bd8c791ae233cc5d48205004e013c0a1406183961d048388061012a195c01e40618d56194c529405d800202bc904839500020f941d68001015e51dc904804100ba031c09e916b157a1b2c0b881f107ca028ca8295270016025c1ef825100c205d43d081790b5a1dcc3ba84350962499a030c00128ee2a4c90485570c425054399843880bb00040579209072a0004057920922d604f40338127012e168400080af04a24824a3b804103ce02ec00583df036a07c40af90710f3e4f54a6d84e505c60174030860b02c21cfc219415f815e0004904813d04a251dc1f281b500ce049c04b850b017611641ef872d012a057c0c68e8f05ea14ac00080af28ee0f7c1af835d16b906360f886230bee17d4171818d0a02017493394430b0a0dc20afc0af0002482404b85a1090a0cb41b5858f06e1019e04b85a1000202bc1289209027a51dc05d847502325054289818d00ce08c40da413d812e02bc000920928ee03142d0813d0a1e25aa09ec1cb015e00049049477008209441d68330812f00041f283ad012e002c00083e50b6202bc904947702be41c43cd879f007a1aac32983ab274204f424b8ded09f1057e00080af0172025c00585b10dce294a04bc00102e216c4057815f012e02e4373803c8173351c05c8d5a82bf00040e5879f0f622d2401e9477241221ac04f89bb018a16c402083df04a20c3c5ae801f047a057a0b8c001015e05c20dac00102e351dc8bf920882bf13e48f987590173093468440af82e2057c00083e5036a44bc87a83ad0c7202bc05c81cb04ba06bc7b782ba836b0a64057800120b20f940af800908b202e415c82d30f3a1e7c02981b485a702e415c800120b20024169879b033e0eac17bc13d27410b4e90f90708573000419b81ca8533000405c8337015e05c40af81cb0e5a16c40048459000202545298a6f069907a600091c282e305c44718171015e002400090590bd207a482382d327e6155c922865e83d30024057800120b217a4a8381710b4213ac0af801d0692072c0f48129024a00ec02a827915a50a0e681824b17cd07a600480af000241640af83490b4211cca0a85570002002422c80b90d4206520b8c15f000202bc00e800908b202e43ce879f0d9205c419b819482e300242d0845903d2121c2078195075a1f220afc009015e00040af828320b218e40b8847d057105c6057800102be0a0c82c817101560c4a0b8c15f02e20a0e8239259279105c600080af001202e482c814522ea07a42c9836307c9057e3628283015e02e4004800102e205340a88a6f05e640542f481f71bee414c31a829904ca20c417b815f00790bde0058831012d0a66000801d0e4905c60578001003a02e4178818b007640542f481f71bee01ec0b84283815e000400e80b90f3e2aa414182f105ea39fc0c5849d007640540b5817085071e7c05780010506414414c8f6e85070534057855f0f3e000400e80b905e640542f481f71bee27bc0b8c635003d02be05c80090002120c17b828300160d5c0b881e10bd21a9c057879f15520582057c2f706ae05c4141800b0012120c84880b903c21a9c240852f008211bc05782f512a6))))) (q (q (q (ReplayFast.packedGroup 6 0x196c0a188a1011e0f5c1d480f50719023e1c6800b005e034402c848129de120c9fa85b111be433c09f8c5a80c30e342dc804f005e02640058143011e02044508eb7038e4dca027c05901620e34027803f0ad238340ac8e9b268653bc097845900c2026404a85b9028605c204cc081000250dc3c54095871a013c05880591c1e056474d8e0d29de15a401f9343025e018404c800109b60254a87935101e902561c680b100b2013c74d8e0d29de383c0ac8569007e4d0c09780610132168407b830301a202542b885df2a5502662d0808100b20c0c06885ad0b020a1c3c58fdf0a12136c2b5406180021c7403080f700b20c0c00083ed20ee0eac1a7913911d618741408099298e4ca2030c0010e3a155c02c830305d2138a027c38d0162016418180d100c2013c004865b0cb203ec24f80a31856192c07a9351075a0eac89c861d11d5028e004848308de000402c835501460d4c47240fb80c2002432d814308b203d41d68194809f0e34000804f01a102c607b9459156e02040688059071a026400486590cb6050c058812102b203ec5ed83351465048607b9459156e0344160815f11b102c61c680f7156e0264004865b0cb2091c15f80d101620b041aa835302be11ac28a861d215e237a058c38d01ee2adc04c80090cb6050c32c94590102034402c815901f62f6c450831f1106239a051c649001102061c680a3016200240408381025502c6051800b00b202c40909091027a196c32c817300b2051c07d815882e704f4090865b028602c405180bd08b205c6005805906061a240ca414380b20c0c00083af091d04f61548121827a0e04058c12b01ee000402c8c6302860014765925927e61c8a051c0a302e2048405180b1000205cc0a18045031624340c18ba482e702c40008b9e824302c40008121021e2e7a090c0a300022fba051c0c502e602c402c80a329ce3b2c43582950315028e06294ef02e600bc058800101a201640ba8f8b219e028c04f85590b423f4c0c9853d0dba32dc090813c82eb05cc058818a82e701648f094ef1c1a072c1c0800101a201649a28c4306a639ec63741478002034402c813d268a310c241864881630e3405880f700b20c0c00080d102e62c146008147179a2adc16782b500123044688835321660d143268098828f051c0b9c17300b251120b9c13d0012120c2408173000203449a281df196d05ce004800101a2179432580990cb2057c0b988dc827b03dc000813d1a1502de01b809d016d057e02c90b301f64c92058c15f016205c607b800118c5057e05881478076050e02c9047025504f60009563195504ae07b80011aba22c45f7412180b2192c1fb403380661e5a07bc0f7071904261148f8a81f7016418180010e3a083a07bc34b01eb00041f640c18c7e1b0a059c7f1026902be23a80432189024e1bb8385155501ce19982b280cf17949884063824234ea01ecd9305ae31d2018c98f065626a2017c0010abe00f4017871f02da0c5c1c685f9271900be0178059080e1bb400080310c06024c01e8059071a02bc44f8217005e439c033854700c6062c000805929ee4364a6e80f51f1624a42518072815f024c02c802f007a0e3487380670062180c18186f70dfa04d40b18095031613ac28380d1015e09041318f8b166502be55b90db295a38b415a8b18812b12b400440678126019a039c0731265024e0189463079d019e01e8059005e2f1406882c10062186c02c80392202061c0188603007a44dc0178bc5012601547ac8bb116565372031c0010e3639447cd82bc8063018c0338e510abe00f440a81930a7a3d3c0009483225652944aa818b00b200bc873854701321ee418183f1012a1dec7ed80bf0996028c36a816300620dac3048b84812b000404a892929b902560688943152203dc05981eb07f1019e2af878d00c70e3401e87b901323adc02c802f178a0c440318067012a004403e94f71c0a141c97940958f7200f404c80670072024c220843d0911019e01e8059006e53bc4dd8f070126028c86784412775018e01787af043100be0688059007a3aa4a668001269a1c6477f8eab00b200bc73f403d800200f4a29838d0c3a00f4002806180020344154804f85da0fb201ec03d0e32016438f802f009e1cf40688235299900f601e804f8002185c2af805913de3d3c1c6931307da0eac813403d807a000430e82a900b251143be8ab6807b000430b80590606182c0b1861d0552157c3a39341007e00f4044807b030e51141198279062e101c02780a10146027486c837303761c7428382810b260e34062817f265216ac1d5869e809f00f40448f8a807b000430b80590606182c2af8747007a04d437b812b219d00f601f80010c2e0164181860b02c6157c3a389c50a0e0ee45e440339c861e0c75d40318bbe0b1a013ce6f14d9004e0138013006220cc00080af006500c600080af006200ce85c916b002500c60188013004e00040508037064a544c2db9169058a545c01e83b7006500f622c800b04aa16fc92d874114ba00f2018c01322d600041f28013004e02bc16290b90142544c027803306c200c432085c7000242e401b80a1020e2bc417e80c6809f009c00083e5015e42e4a8985bf002600dc05083b7009e1d0405f80c70016023422c9071012a2582027c02700020f941db80af2172004c162803185e6) (ReplayFast.packedGroup 6 0x4709425b8002096a12ec0012a6509660008d1e84af0004a5442558002373a129c001170d093e00083b0849b000478d424780020c8a119c0011b5108a60009126844b00048fc4221800234f210ec00122e908660008af084270004877420f8002414a0b0c00102c108360008d9a8417000469f420980023512102c00118a908060008b3883f3000459d41f780022d8a0f9c00106dd07c60008d2483d7000466d41e9800232720f3c0011a8107960008ce683bf00045f041db80022e620eac00106e1072e00083688383000469641bf8002307a0dac0011b3d066e0008baa832b00046a44193800237dc80a86350c6e541c1838592831b2e741268b94812f025c5ce41879aa600046a0825717cd05fe329812082f3308c1268c1a82ef0004a97417581362a8a0b9c00103420f0c1b741718002416423d920882bf47841a882bc82bb000482c415b80024efa0abd07f03c6033412c414f800221a202dc56d031d00d600090350c7213b4004c0010cb2196c70990352aba2d4c5a8846f090607940ab80350c0e0c340d18009000207940508209004200fc0d74009806a002411b403580020024709903516a62d440ab8035029d00260008e13090611bcaae865b0cb200240008e13206a07945a98b512376028402d815b061a3c1c0d1818f0c01056e34186050bf2275a0abc36505b5016e303830d0346107c78340358002384c81a846f0a3a120c004847b0902557432d865902ae000428e903503ca384c05080350346016c2d280be806b0004130903503ca116418686830bf235445cf8cab1aae339401a8d6082af02f413491bb0415016e00090351c26028409380be801300040048e13206a196402d414f80021bd48688ea5001631f20a5cd571aa210a45cf414782ce1e8a0a1c00102ad04fe0008a8e827b000464e800113d504c60009208825f109c75c401580020052095c5df0b7904860008d42821300048b59517241103c60f08fc323ba24ac171887881db000440e4065800242e436280648017002c009c01300020fba005c00120a2002c82c86391ede03b43628e1281db0004828800b20b218e42f28f6f002a1e0c00e83830dea03b473a80f1223e4ba434340f183e61fca076c0010f0600741d981bc80c70004076405b800206fa027c18f024d002e000805b20a2013c7b78063206a002c07892450f160b9c350400b8002414402d804f0bca08bc7b7863522a20a4433184831c5a120456f813100c6234c07a800b06864b42031c0130e8203c202dc00100b607948288cfb0d8a40d41ed83ef11d1016e00085e520a2016c031803f009e454408486350cb219847ab410980024144362903522a2179402d8063026a1b54369812102121bec0d386651c2204c4968800b223e4ba43bc41219bea38b2084c0010dea179402d81350daa4144362903522a2018c01f86651c2200549a1800b0705018e00084ef0522079431c813480b700043629051009e454414890350bf2096c3018fdf1eea05442818cfb25d218142fa860700b6105c112883d245228ca027c5e50c72019c8b7866508f611bc24186c5000207941d980a1007e41447c581210a4e0ffc369804f00c6069c37a815d0212068c1c1830d002a2daa031c001076600fc82887090a3a0b54186900b04f2447c0bb8ff900c6547c54389dd131e289c5148a2107d22892027c6d309de140c37b86fb0dea0004027821316a5013e0508f8b03ca0c6c06e804e824307942e086830bf20e443828fdf09d614740a591bb0b4a0a3a07dcd69024d03de000911f0f4640d207ac0010f4a390c81a40f180021ea43cb903481a3000456b8c95087d02e6721874f000202e43cb8e430e361de4019827d03aa001c64a90b904421e5c05c80331c861c6c3bc835b1f9618fc06840b98002390c3cb93d7002a02e43ab871b269a294a068c79711fe0a02058c6990f2d028e00085df07fe16f41b6409980020f7469e409587121582047c37f13a50206000850480c3000403090b880e3000465681da80c30004100920880b300041ee404f97ae049a002c0010c3a1544002917f0a0a032401f804f0e8a2bc490481070142008402c92d125961f4202cc0010c06183c05083ff0c3a45fc28280610dea0164656406181420bcc02cce3129b60d945ae404f8002001430e917f0a0a1544301860f0b92013c2ab8e3b0e3a127c0b18f830002482409c80a1072238c2027c001000a18748bf85050192013c000861d000a45fc90486030c1e02841ff81070b92141401f805905e60d9415281dd0d9a4adc718405980020324282820d282e056a027ceab25a1001600080050c1e1874a3b90b903ee3aa4022835b05e9001600083e50c1e187402581f71d52001402282f48097000485c40058002183c2a8866d0c0618740fb8ea91ba201142308735004a0d9c03881f906ca0a9409a86430b26012c36580048097374424485a2805f00040b0836903420f42012c00128ed00160008a4d0edd0006017800501a20e340258025000217ea025d4e9005f00bc02780f7071a002c078402f809e00bc04080f700b20c0c030804b21621c2455b90ad029e16841c6800b1d6e02644dd8279058603dc0008059075e422c71a85c329a9012e02780f701a20e34005808f295a54ac8ff8355059e2c64025408f871a013c017809900c2020407b80d100b2)) (q (ReplayFast.packedGroup 6 0x4c633414180260502147c01323dd09de00984608493004c511423f802623a2119c01314d108760098a48842f004c553421380261ea20f7c013154906d60098a6c835f004c4a7419180261e8a0afc0130f49051e0098982828b004c4fb40f180260f42055c013150d01b62de81ae809f0a9400f4047846636aa005c013001615fc2c585850b220644027848108e61964036815d015606841b28c9303460af416b818f062a011c0d7406d9ba2187400980491ba23b2c0278481032201b4005828f015606840d1827905ae051c10e404f802601b4005804f161a012c26d84d71d9617bc024841301e21e8c88f82c481e3004c20891e0809f002c027809f83420b5a027c01301e2002c036815f028a06440218131034206d410982f1009e045c6f0813f07aa068c2d283350491013e005847502be064404f81a3009d06d6098858f0b0a162c2bf91ba828b004c005815f01e211d4021819100da051447a81ef037209da0a2c013026202240938d69042103c6005809f0086051402980131ba23b2c47a808901e1051604f80be80db004c00585910b0a162c2bf819100da37440da804b026211d40a285bf0cf246743668cc723f61e0c202924300c20adc178830f047e131417482170342084c09f814107aa27d20a2c5e1028906d60c8806d1ba2002c24085e70cb205140ae419184a2120400e414782d60642036c01300da196433c861f001616442c78645015646742e385b70b0a162c2bf81a106ca46ec0d187810a86051c76587c3032223d20a3c01300960af4021841f082601c4383829b11e901b62f0800b0b220624036877914a2051427381310522187c45287c280db002c0a2806d090204c4765814714a21dd415281ca828f002c0a2806d090204c476581890b22187c3c086070f8604d41ae92c4828b16442c2858b0afe18ec649406d89ce0092005c06d001605140098ecb005a118423541458016051c0a2400b80da11cc0a3800b002601b42f381b5028e078430e860705920ffc147421d8c3e1f0a036c013043a3b2c03684d70f86051c0da8471005a118423285930d96078416a82c500260b2488f406d828e01b40da861d028e0ce410e81b50026009416286cd1ad2213411a81028673004c15e8013067203b43d143398c3a06d210ec147009506d60a38dd1036a11cc02541b59ba2051c0da8145843a012c0a2846a836b37440a3800b82ba002c440414789020ce40a38dd1067e04c41ff860303690cfe6e884810bd604c41b38070828f178424083390c3a094430383ff00260b243038147223e0a1a0afc01308fe057a19cc4810672041c016c4eb005a1f0a19cc013090211b423f859308c23b2c10c43378c3a4b64178426d802609b219ac38906490b8600982e08667004c559433180262a82116c013062201ac338822c865b022c17e432580262ac209dc01302750c8e1bf812084bf004c3d48203058a405412f431f8026026c49c431b8e9205947f087170ab50c660099276862f004c88f431388963f5417e430f80261dda183d3b1004105d6009817513650c0e009895e849b093464042fd8026236a17ac0130f520242165c71b0eea1a2c34881a6836306c409542c18abe1d3c1e281c3112e0534965824e852b1b14363815884e7079c0ed8429041508360098a4a807700dc01d804a80170d9c00581ae836b004c3a7911f0f460b4a0cdc013136612fc4dc41818b7a0582013c181004e0b4a0cbc0130fe906060c0861d21a106061688015052a0b1487d85db0e52378a0acc20d033610a40da403d807a0b2c4f8412b86060bd43cc871b0b5a1bd45b79465232a19fc33c861b0e8e187435c812b04e6065c0ac81810581065e3a3812b067e065c16090cf00950bde00991e085eb516c2af82d685e3004c588406d80da012a176c01315850ba63938fd6836739d412189c5056e018400980050f4629ac076809b11ea06cc4e842e780260b4447a908306b60bc2172c2f929b60962168c01305a109d600982a7062107f600985b48163004c39b40678162019a0bdc01316d902e600980b880cf0574033804a82b7004c15e40b1802602c405cc7410f5102c62f6803304064c44162403380261e5c00980271c861c6c3c182e505b609d499886ef25d202e437f8032804f004c00a8383004d00ce00987831c861c6c0ad93310162173458482e505b600cc1c788ff002a0b845588387004e1be40fe8aa301a625243ed88451de21c3c0bd8a9f0c4222220adc013100e390a060d333078e03040ad42e580261f320d3c1a726990b6e00989b6804f004c013830085af004c47a42d58e020012005c00b00e10a6614c82c685a700d4163c0910d1a3572137c179037d092e1258d068003000413742c580021dba02ec00100b90b0e0008306857f00041dd42238002088a15bc001056d09460008250857700049c040c9800203220d7c001035d05160008144820f000408342b9800218c215ac00117c90ace00095068273000409c42af80021d72155c00107bd0aa600082aa820b000408242a380020ce214cc0012ab9007e000801e852b0004388429180020e520fac00103e906a600081a8851f00043a641bd800206f20c0c001030102b600080ac803b000400e428780022bca061c001018509d6000840a81230004048426980022e82131c00123e5080e000820284bf) (q (ReplayFast.packedGroup 6 0x3b416b94290026023c1a1407980d2089407f87010e061bec04f8079018a0bf40848191042613740768f0d05ad042604f8251058e00cc18b84dd14a2285499840c580d2007405c810905a60c7c19a82d480f303fc04f86fb0e061c040348225020e094413b85a10a5e0314281813f05fa01e43a1904b0ae104fe0838131009610a40d481dd08d2136c8dd80fc818b168428682d70a6203b48f281bd03220a6204fc131009602840628f8b0b42027a07fc0ff017300cc05c82c6823303ec126815a81ff089408c8131009602842ef861b0e0a490c36980ff0485046608381310096094413b82fd085206a408c846908f246ec09f92b70342051c26d815a828f09447bb832901f504fe2ef86410e9e1d441ff8705050217e4301874105e20d349b5411985fa10a40d4804b018a0464098804b014238c4034801d03160b9a08fc0b1061d042621486cb035103ee01980fa81ff0a3c0c88317058d03f601980eb01f7057c16340af896a0132037c54b1395014618a8389028d00ee4cc809b043900ae07682d6805316242c182dc803b0074014803b0086120406280c70cc62af40158028809b05d404d89c68077007401d8091000200a411782130c42055a01dc029003a005414a82fd0c0a186c037861f22b20b4a015c6c9012100a6015832304d20074014804100563f6a014c03b00a2007401580c501fa03ec2fc81050432041c09884792a1213fc0df804d01423e2c1028459024207a42eb8029015e082c0e082cd03b2054c3f0842710524d9c13189610e82024207ec6cb012103ee09f823705e1027ea2382f680a300ac1aa83228057014418880510122057c090802b00be17cc04f82fd00a2094400e81e704e608042ea80430bc211fc0b385ff054d027e028801d01220004310821280a300ac00e80510016005404f815905a601bc17e409f80560144005801d0002187c0ab405180560074028809f0d9a187c000409f813e04c401580fa813f014400e806f8c3e45fa028c02b05fa00742ea8272805700ac00a84db09ba007402880ff05a643ec14340518086375c084402b8056024404f82d68057007408c812104a202443c18001005613642ae86212a4e5414188830f0caa05041a28143007e158a015c091003a2a4c128802b026222cc05e8479023e0ee45e48212805703fc188801d18320ac4000823101fe055c0ed8119043e0404090864f0caa082c0df81eb038200ac026818300de1ecc3da87b70fc6209440780510806082407e872d0e820d1c13182ff05c607c20abc27305f9047e3a7815e81ff0bf43658272803b00740be8015058a1b2c00e81210622194c052c715064900760be811f0d8e007426c8662803b05f4363815702ba17a416182b3023e007433192e91d1618ac1328477099e18d46ef809102be1cfc3a2955100fa02940dc84572ae203fa0bec129023d055e08f81290c72200208fc1db0646043c0ef40b78d92057a03ec11f09460c8a02fc1e70d520822029c189032100ee0e081db044e07a2000c0b700a601f401d805f022e01d419f80010d7e0822000c669143600020a1c1690525017e02f807d016e0bc48bf81310d96050a01dd17f016e0bc401d807d00be04c405080c709b6050c03e805f05e202dc01d81310142031c029825103a61e0c08b818f0116070406487410bbe0c3c9fc814107920ba205bc05302b605a40be803700fa017c128815703c602dc18291df20fe157430d84370ba61dcc0c841e386461b2c0f3810d037d05f6191807d0d960d520abc00f013a0a4a029c2f705e200ec0294143827e3784093403b80fa017c01d8041027e04c43658de12a7d014e02f8053018e02848bf813082133b3c098405380fa017c17b80bb017a136c16b800b16fa014c178825102620fcc0dd8ce91bc204fa03ec07d02b6027e076815e80fb0bc404f810905ea1d1403e8143027e0b5c7a792cb2299050e3e3814280fb0bc416b8f4f00fa45348bf813e8213027c0ab809f00be1d0416b831104a204848b581090ca60adc0e081e901760b3c02d8a8282af10ec04582d6813f0bd43a085510e7e1d142d7805f013e045c86b916b0212041c5eb84c8813f1d043a2805f1f6a45fc1788131027e0a8c6f085f902fa027c706825312a1027e17c82f3007e0d6c0ab405fa306017c04f82690646049c0fc85af05e204fc0f191610e8a1d0439f8359054604ec17c82f3007e09640ab84eb061244aa0fcc09f0d8a460c178813f22c217e43a28e9505ae3f4c03e914c813f09d4362820103f2177404f853a84eb0bc402f86c523060d4c08e808b0bba474c70185f70bf2337c257827486a7017c99f815a80bf460c1a982f119d20bdc09f805f229a3d3c8b0435583ce04540ed4353822e460c1a9813f05e10d4e02f914d22c2286c08b8f4f26aa0b5a1a8c4dd05f90a4e86b8292869f107417e4349867a0bc2191c72f0691025632983228027004c04a402f802600ba07ac01301e903de00980f6869b004c7214073802601ca049c01301250d2e00986c08063004c018434980262482067c013019d01ae009806a868b004c37842ef80260bba1a1c0130cd50846009821081d7004c07542a780260a9a0dec0130379069600981a4867f004c590433980261ac218ac0130dc90ba6009846685ab004c49c42c9802622fa15ec0130f4d0a6e00987688523) (ReplayFast.packedGroup 6 0x504187855f036239e47a793eb25963b44188813700d200e417e84310662133c00b93b100ae1034740919f0a6601b200bce79002e4e52036c16d0b561a2c16582a105021d2a030c09b0026022c0b6805b020601b403090ff042e152417e8ed102b501863b2801500c101b63b2801501360424009808b0206157c38f83a30eca026c11f816d00a216ac0cc805b04c243fc10b8599013e0294036884b01521b8475586cb0c3a180c30786bf011201e4254406d8e9216a400a806d09aa056a054c0130206026c045816d21fe085c2cc943509f5027e04d808b0206004c87f82170b321d9418880a502be299475588a70dc236ec27d81370169022e02d82d680a301440264089a1f2027ca1340798b1a1144059405180a2019602d815a80a3004c72c809b028a0144188801500260b5c0b68ed10d6a0bf2028c0150136014403c8145011e01941874079a0b6004a032c07905ad014602882fd08320054009809b047e0ccc02d81450332023c16b830f0abe47b473c8f4f0072029417587490dea02a4aa38057066212cc05d8389072e019202dce5900250146052809b0666014405880150e920bac37a805b0c360c3c05c955280b7004c79782d680a303fc30d8015061e152c37387132aa622a443087308027034c08380150026022c04d823f05c2042c199839f01ce22a445588611de20144178826b0646016c18783cb00c1016e96a805a80a3022c06982e102d2026c11f8107002a014408f8323286602247ac8e77061e036c2cb821703921bd43b192cf0e19047e0098015020e026c0858333073e039c455884500a2126408cc61f05f9042e06982e11c7e022a069c19906720054028808b0136004c1ce80d302ca06dc3ef88af01ce0ccc03c810281cf19d474c405180a20c42009c0510622004c17e80e7009a041c085861b061d042e045861f01360ccc2d5855d05e20cac396839f03fe0054130809b014a0644635821709d62dd467240e78116004c17e804d01ce38fc1704107813602aa073c0e70207023c1874013802603fc08180150116014404d8145047e0c440d8811e81e30224191401380260132030c4a50149004e028831101e2026c055808b04da10b41cf801500260074052859f0e923eec4538e630ebe4c14370864722d60182078c2e10eca0984078801500a20c44213808b01360ce4083854f0a920c3c10b887d0213029417581b4820f026c1d18199002a041c19884cd089602941c481f70635041e0ad859d0746066400a85a709aa02943a4806d112a4172045c01501160b5c081c09b01da0cca045c0a505ae026c045832300a21d9418880ab073e0bac3a48fbb0dea02e64538e630b3e004c82e876105da191c0cf80428117026c0e8830280a30ce400a809b00a20ccc6fd88a71cc6026c19987eb014901460768051038e0c8c05c80a505ae022c08240b98d4a040c32880a50136041c1248051002a0ce405c86b710e621d440288391b76398c99e82d7061e042443e81b5070e04848b28e9482130bf404d8331002a085c14d904103561172083c2d700a2071c1918089020a0292081c33900a21a94130808f061e029416b815b02060224082c3890039040e0ad82d70136092415e822d009a133c7988215013608fc0528103036a0e1c18e81e48207133c79893b10992041a028c33904c2026c08282f103fe01440818a3f03d5041e0f581ad179d04160ad82d70112040e04d8051003903fe04d833281fb040c07dc123064502b6a6680ad0db503de14181e681eb1b1406640f380ba042c0bc402d8b0e00b4242401f84f2377c00f40cd802a0b4a04bc0970039031e18884b70661031626182ec81730bf426082ec80bb01746a940b18136085a04fc29d01e1023e00a80b080f31e6409581b10c3a489c0f0951f05e101b63ea8e730eda1dac33485250a3e06dc7588574802f286c00b405b90760bf202cc16927622f2473f803901d100ae168801c804f181c309806d01910056013802b002a0e2416a404f8202056a019c55d05f900ae0de802b006606f413681b0804f0164192401f826a058c02740118022057400f8ce900b603840bd401f803e04e41e2828c803f03d400880270272171c2e585bf02ba04c42569527003e0bc410d828b04b633a409e825d0d8a30c465581ab0591007e30e80f6802304c431a85cb02ba00fc03c80110266007a03cc15d007e016c09c85cb12ca0f1403c80f70262198c09c815d007e172c02d85a50516009c2df95270c3a086a03cc1310cb203d202dc1310c6a05cc0ad4027804e04e40ae8ce9077a0a32013c5c70b7e16dc2e586bd250e016c01380f680b704e40ae805b05e6276417c863d007e172c04e85a51f15016e94381390b7e16dc0ae82a9077a068c14481cb051a0334185803f029e020407986271b7e0ae40d7402785e21d04a90827f004e00ca02bd3b10abe4b2c01040438096010c082813101423c1c67491892a2e094402b805b05ad010e02580790262028402180c7001602e402580790262028402180c7020e09dc23f846d1ef60bca03cc13100f2023c04f806102b6046407d873f052d027e0478079020e04c402580a104a209dc00280fb0e9e3a5c38d82f913b20bcc01f8e3106b60d9401082e5256e03f412387ab05820fd2047c08f0066084c163408f811e0c5c0c882d2811f01e4034801d056e)))) (q (q (ReplayFast.packedGroup 6 0x5ac5e44027804a11e41558007001e029401580bf00a209dc04e8b8f04de1d3c06784cd002a01da003c00f22d605c48c4804b1cea3ff4003400f801e046c1888117011612cc0138015014a194c35b887310820cfc0268153083219c424a85650d5d009e0a7800f004e012c02181070055004e03f82d6801f02d4009806d001e04ec05d84890096029c7c685ef0b4202a205dc8e322d6057205ac013001e002c9918015016a080c162916b1ffa03ea053c12b004901b6009800f00da002c24480a702ba3ff409240a780da004c00584890cb2196c00a800f014e4c8c10140a79ffa04349a9406d8026003c18880a50ca601b40a9812080db0c4405285dd25d24c44189815d22d60074028810b04962faa009c013002a01d400fc0a500a20dfc04381388027029405e800f0026029c188865303ce2d0c5a28d5305a20dfc2ee92e909222aa4241916f00da355400f80df0215029e09d916b01ea06a2036c0a50ca6354c97492ed02163552009c0bb017a004c00580a7024645ac07a825116fa050c0fd806c814f029c0524013814a004c053cce90291004e18884bb014a194c007801306fe048497480a68277052405240a7a5da013203bc15f050d01b607882d6801f003c052814d004f177407a865f26220042007c14104a2029c05e80bb029e010c015806d027603c403b8ce906220a8c010861d248a003c013414f814a05368b5814980a201d2053c25111021224025802522d63b2c02480fd014e037413d8897004105060a0917f0287010c168806d06220004066414189123744025412ba456122a08ac42301be12aa089c06b19bd01e603c8310821b021c07d410b841a19c40ba40ad86b604c200cc2b1015a053a007c2d721ae0552003c019000e003c0cb8143009d041600a8c26813f027c1884053893e014a053c025014e03f2037c0a1017d005e00b806e81d7005c0cd4031802e00c2067c017019d015e00b8056818f005c4e5409b802e24f203ac01705b501ce00b89d480db0294168817e80d712f4026405f80be048200dc0e90251005e00b80a500e604ac17081c7023a041200bc06d0a920294039806b002a026c00b80cb00ea035c07280dd018e0c3c11f817501ce04ec4f3884f0036212c2b78311108215ca073d3b10042053403f818a818f01ac00b807501c202ae04782e080eb03ac035401780d607f404d823f01560cc403982e1011e071c18780170622006c08d81250246069405e80bb00ea0c1a00bc2e1011e0c3c0e3809b047e02ac19880a500e601ac00a86a5018e05d42258117002e129c97684ab05d6057c347853f034e0692063c0a5020a106425d86a505c2023c18781c7013608fc055833100da1524052807300d201d4078807f085e20bc6dd89e7034a4ec401080bb024a45ac0258aa9028102ae22c80a500da01ac00a809b02560b84047830f01560ccc8ca83110ca2031c26084630ade165409b80e6815701cc170808f061e071c0cc806d0a9202942cc84e900d6005404d87492032118c0d283111dde1d243b285a9002a02ac1a58ec51fc2229c20c885d02ea1114085831a81d7071c0894073821a026c181406d821a026c181809b042e0454039806d0e9e026c0da85ad0ab213ac03580a5070e031c56880eb0e36054497d8149078a093c5eb801c82a3026c11f83fb00d503ae039806d013606d4052838700d60c3c109831901560c8415f40c7813606d405283870ca2198c090406d814a05440398559013608fc03583c5114a03ac34b8e8902ea20dc38180c70ca21444111913300d901ce09582e100e6057c8c7810280e701cc188412b83fa01aa08ac09b042e01ac0958411022904ae04d806b036a006c08ac30f011e044e0fe82e0803701ac00a9195003504360e881c505c2026c00980e1038a0b8404d8f45002500ee0868311097e12cc263812b0226309401d8115170500ee3548c2322de306c0b28a31182e099c01d4165837e08d41228c12822704340898bae82b7056c1bf83850465056e0f7837714f5004e19f801305b5055e19f81ff0671054e1c4837f05b5051e071812282330464188414582160c420a0c04b055e17741a0413f90a20c42044c089062104f600a9301014904a62258128827300040ca411f823e0c42099c11d024504ae1a784ae82530d3c25541018202138205fc101017d049e0948322824b04941914123824e0c8a045c08b0645020e0418322823f0d441914087810e0c8a08ec32d064502f605e83228237136c1914117899e0c8a085c4d50645042608d8322820f047419140e581ca0c8a070c0e1064501de03b832281ff045c19140db81b60c8a06ec0dd0645037e06f832281c7038c19140d581aa0c8a05dc0bb064501d603a832280ff01fc19140d981b20c8a06bc0d70645039e29c81c2806b1b1401a40d38ea61152014c57d005102e600a82c6816b005414c40b3831a0072006c00d02e500b62bc802c8163068415d406b802601aa054c4270825027e26882fc811b101417e408b89b20bf2041c08305f9022630d82fc810f023417e40798c0a0bf2036c40905f9019630882fc80c310f417e405b810e0bf202bc2ef05b501461bf801c802f108434a401380b6026c0a28065002e026c030833301160054009814106fa0c3a00bc05b02b6026c10b801300c20ccc393823f011605b4028801504c2) (ReplayFast.packedGroup 6 0xce407c830080270014176804d015e106433a801c801700140048003002209b417680010196039406b80dd009a02bc01084190ff23d3442180c71e5215241fe842a8013001400882ed0002042407f800b067e0394057800880170014039800f05c2002c07882f1011e0c3c0528749000201540088075073609b4176801526fe013406c80e704aa0c02005c00f05ad000e0078013000a004403a8073001e0b8417680150002032c0058145009a1fe442288ab039a026c05280031cda0c3c7a783388023005408f80110106002e0938041001600aa008c005023e003c170800100ea4aa47b5811d024d003e00282ed00e6005400080cb00ea038c070804d067e111c1cc8675027a22a445587c5108a3bc40f6849b0ff212cc2918517003e038c026807301c20cfc33a839901b6035413680cb024e01a408e80870106026c1788021067609c40c28239026e222c12b400180e600540008f45000a01d4136800f009a015c176833f014a1d249bf811f003e0492007c145001e049401b816f003606ec2c781148003029416b800500ea0b843a48025067e0e6c176801500224dfc0268145024a048c0788075002a08840a98000804b01d417092a9014a00940788050804b001403a82ed05c20e6c00a92a9004a01340088419015e0074334802700ee0882013c1251aae00041ec8492804b00140a2813f024a048c2299502803b3a7c09e401b82de0a4a008c11f0265003e0a28146801b0144052400b806a010a004c00501ee018c3ca8186800f075c04d4005801e013c0088009002a001c002800d00da002c013831322d6052a006c0050022001c0068025009100360d08009000a07840088007021a178c0b1802d011602d42d7801500de019c09a800d00822d7464a81d5030208f415282ad0602511400d803d02b1003600a82c4800b004400480b5002a03d4002806f01a10016004801101ea001c7aa80490a7e3a440c88741000900260d08011000e002400681e10a721544114812f01ea0daa006c00d003a00240d085af0022001c0148049019a01fc8b5802f090611bc8c1804b061900be00a8007001e01ac5d64029802200740048007001e009c012806b0351009600580a7004e001c8bf8ced019d003600e80090342004400385e30052177c2ee80450bc201c4064808106d6122401f800d000e003c02480ad03220b64087401d8022001c2f9806d04a2007411d8162803b00440378009003a178c066401d80da09442f9806f002a007405d80b101720b141528c18803b094406081a10b5e0054003800f033a1a8c0b081310b8e00b42b880a500d61684224804680130684008801500f202240328119003a15f4114830f001201bc03680c1004a06740f98d3b077e0d240184009834215f411485a1002204640328079000e00bc05b8135017a081c0058241091200248be8043020d00be0088119034208a4032808900f2171c01780090322014c748402f8b8e068411480b10a360a940c882d101210076008811900ca022403c81a1003a00bc1e194bb0186058c28d80bd016206441528ea9019900be008806500f200bc1368162805f004408c8065011201e40d08229005e0644004402f834216bc74885350e4215c2004c015000e01240608009016e434440c85fd054a00ba00ec11900ca01e40d085af000e01bc03682510182058c012819d003a1a8a012c251002a02ec05882a5019a378c162401d9b8200b40984011801e017426384bf000e004408280250076048400e805f0382194c8b580611ad232542f9827d0c7e010c0f48b7d025229ec05182cf056d00ee0508105000e003c0468d69025200ea046c0a1020a003c00383130077056c0898042804b0044082800f098e001c244808d2216003c003809701fa04446b48be90d522faa008c00f098e001c008802525d20c4c0ae916b014a01440754011801e001c0088131008245ac00e80b301e6027405f4011800e003c26392e9062602a405280eb00a245ac674801100750176003800f168a2d0c08b817700ba03dc020848301f6034c05f4117800e041408b8186820b177408241178142003c00381a90227010405f410f82260bc207ac0f506210436340831080771a9401d406580ca0c42005c00b0621042e19b831081d71a9407540cd819a0c42083c1b3062100d601a8310801300241884005800a0c42038c07106210416352931081930324188408181020c4207dc6a51bed033e1088310817b149c18840bbaa160c4205bc4ad062102d6808831081531a9474540a7a6460c42049cf810621022e16f831080ff1964188407d8f320c4203bc6cb062101be35f831080db1ae418840678cf60c42025c607062101263668310808b184c18840298c1e0c42013c6c50621001e003800f004707f4027400780de001c0f08026800f01bc003801d004601240228041009600942f48477056a116400a82030d9202dc014821303261b7c033872d2aa2536c10781f50bb2024c201882710fe1bcc368835d0509012e0378041009601fc00a806c80df001c0b8806f08f63ff403e406f800e010c0154027804e01dc037807f8096001c04b800f06220294329810f17d101be037800e80ef012c007801500de01b636582c48097001c007847b202a3ff43648104804f009c3638027000e11ec23b800f0326005412f8279032e)) (q (ReplayFast.packedGroup 4 0xefc6c04009800a0bc40008007018a002c007826105f607fc51f8cea800f001400f83390012001c1768001003a12e4026834f0016024c2d5826d001e09840018015011204640328079061e0bc494d8135039e055c27782e102d215146bc800d00b6005c18094450031005e178830f00d2331c11594290fda005c44680ee803f0014004800705da000400e84b9009a0d3c00580930b5609b40b6806500f2113c9c18134800f00040198006803b02240058003002a06446ab400b800a003c001807307320bb400a80010966002c04f804d0cea17c4290801c801700040cb80050016000408084b30023001418780a505da09b40018073002a000402781691fd2007c1bd801108be0cbc0638e7f025a0bc200fc001009e05a4187855f04da003c130800306022f2473f93b100b2197401c82910e3e13da008c00300e602943a4800f0732000400a837b07c2205c40d8e731e521dac28c85210215002e007800300e60e640058f5d0149002e00284b305da229c41c8e630015003e19f80230001002e00a80010ace0292001c0ed000500260cb80008007013c000c0010006002403e80ab061d002604c8074800703b4000c00f05ae003c17081030012000c000807500e6003c170839b0022002c19f801301be09b406c80211e9a031c7a780e7014a) (q (ReplayFast.packedGroup 2 0x400380c50016002400a833900060c9c6994003800a000400380c5001e000c03983990022004a00ac08500f6002c0008007009e003c00180730732004c136829f01d2006a004c0050002001c062800f000601cc1cc801305e2002419e8010801300140058001000e0314027800f000601cc1cc80090672) (ReplayFast.packedGroup 1 0x3a80a5000a0004a428094800301d40008197000a000400380c50016079c001830106f60292001c00d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33423 : (runProg 6 (evenMask 217) (s33423,get4 s33423 0) p33423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h24 h48 h78 h88 h92 h93 h112 h116 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s33423 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z954,(R (R Z5287 u48 48) u112 112),Z954,Z954⟩,⟨Z1755,(R Z7000 u92 92),Z1755,Z1755⟩,(R u113 Z2617 113)⟩,⟨⟨Z179,Z3848,Z179,Z179⟩,⟨Z1191,(R (R Z5644 u48 48) u112 112),Z1191,Z1191⟩,⟨Z1988,Z7271,Z1988,Z1988⟩,Z2819⟩,⟨⟨Z353,(R (R Z4700 u48 48) u112 112),Z353,Z353⟩,⟨Z1365,Z6086,Z1365,Z1365⟩,⟨Z2196,(R (R Z7571 u24 24) u88 88),Z2196,Z2196⟩,Z2988⟩,⟨⟨Z579,(R Z5060 u78 78),Z579,Z579⟩,⟨Z1535,Z6727,Z1535,Z1535⟩,⟨(R u109 Z2319 109),(R Z7742 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z991,Z5376,Z991,Z991⟩,⟨(R u107 Z1827 107),(R (R Z7112 u24 24) u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u116 Z2674 116)⟩,⟨⟨(R u65 Z226 65),Z3879,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1284,(R (R Z5763 u48 48) u112 112),Z1284,Z1284⟩,⟨Z2029,(R (R Z7427 u24 24) u88 88),Z2029,Z2029⟩,Z2838⟩,⟨⟨(R Z401 u80 80),(R (R Z4863 u48 48) u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1417,Z6316,Z1417,Z1417⟩,⟨(R u43 Z2222 43),Z7629,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5117 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1591,(R Z6839 u92 92),Z1591,Z1591⟩,⟨(R u109 Z2360 109),Z7792,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3680,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1088 93),(R Z5417 u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u116 Z1882 116),Z7200,(R u116 Z1882 116),(R u116 Z1882 116)⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z295 u78 78),(R (R Z4104 u48 48) u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1315,(R (R (R Z5809 u48 48) u112 112) u126 126),Z1315,Z1315⟩,⟨Z2061,(R Z7451 u92 92),Z2061,Z2061⟩,(R u116 Z2872 116)⟩,⟨⟨Z480,(R (R Z4932 u48 48) u112 112),Z480,Z480⟩,⟨Z1433,(R (R Z6466 u24 24) u88 88),Z1433,Z1433⟩,⟨(R u107 Z2239 107),(R (R Z7654 u24 24) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u116 Z3089 116)⟩,⟨⟨(R Z775 u80 80),(R (R (R Z5160 u48 48) u78 78) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1611 93),(R (R Z6934 u24 24) u88 88),(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R u113 Z2512 113),Z3417⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z5590,Z1148,Z1148⟩,⟨Z1967,Z7239,Z1967,Z1967⟩,(R Z2783 u86 86)⟩,⟨⟨Z334,(R (R Z4452 u48 48) u112 112),Z334,Z334⟩,⟨Z1339,(R (R Z5863 u48 48) u112 112),Z1339,Z1339⟩,⟨(R Z2097 u112 112),(R (R Z7508 u24 24) u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2946⟩,⟨⟨(R u43 Z519 43),Z5018,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1506 93),(R Z6568 u92 92),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R Z2294 u112 112),(R (R Z7686 u24 24) u88 88),(R Z2294 u112 112),(R Z2294 u112 112)⟩,Z3182⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5230 u48 48) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1647 u24 24),(R (R Z6973 u24 24) u88 88),(R Z1647 u24 24),(R Z1647 u24 24)⟩,(R u116 (R u113 Z2551 113) 116),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z968,(R Z5301 u126 126),Z968,Z968⟩,⟨Z1771,Z7012,Z1771,Z1771⟩,(R u116 Z2662 116)⟩,⟨⟨Z184,Z3860,Z184,Z184⟩,⟨(R Z1196 u88 88),Z5669,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1992,(R (R Z7399 u24 24) u88 88),Z1992,Z1992⟩,Z2823⟩,⟨⟨(R u16 Z358 16),(R (R Z4706 u48 48) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1397,(R (R Z6124 u24 24) u88 88),Z1397,Z1397⟩,⟨Z2201,(R (R Z7576 u24 24) u88 88),Z2201,Z2201⟩,(R Z2995 u126 126)⟩,⟨⟨Z606,(R (R Z5071 u78 78) u126 126),Z606,Z606⟩,⟨(R u22 Z1539 22),Z6760,(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u109 Z2323 109),(R Z7747 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1012 u24 24) u52 52),Z5381,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨Z1850,Z7125,Z1850,Z1850⟩,(R u116 Z2678 116)⟩,⟨⟨(R u65 Z233 65),Z3883,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),Z5776,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2043,(R (R Z7432 u24 24) u88 88),Z2043,Z2043⟩,Z2843⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4884 u48 48) u112 112),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1421,(R (R Z6354 u24 24) u88 88),Z1421,Z1421⟩,⟨(R u107 Z2226 107),(R (R Z7641 u24 24) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u16 Z682 16),(R Z5128 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1599 93),Z6852,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7839,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1102 22),Z5544,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1913,Z7216,Z1913,Z1913⟩,Z2736⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (R Z4170 u48 48) u78 78) u112 112),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1319,(R (R Z5829 u48 48) u112 112),Z1319,Z1319⟩,⟨(R Z2073 u48 48),Z7460,(R Z2073 u48 48),(R Z2073 u48 48)⟩,Z2880⟩,⟨⟨Z489,(R (R Z4974 u48 48) u112 112),Z489,Z489⟩,⟨(R u93 Z1493 93),(R (R Z6480 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u43 Z2244 43),(R (R Z7659 u24 24) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u16 Z780 16),(R Z5177 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1615,Z6939,Z1615,Z1615⟩,(R u113 Z2516 113),Z3451⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨Z1163,Z5610,Z1163,Z1163⟩,⟨Z1973,Z7247,Z1973,Z1973⟩,Z2787⟩,⟨⟨Z341,(R (R Z4570 u48 48) u112 112),Z341,Z341⟩,⟨Z1350,(R (R Z5867 u48 48) u112 112),Z1350,Z1350⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7523 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2959⟩,⟨⟨(R u107 Z545 107),Z5032,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1513 93),Z6594,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2301 45),(R Z7691 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3232⟩,⟨⟨Z883,(R Z5245 u126 126),Z883,Z883⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R Z6978 u24 24) u88 88),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,(R u113 Z2555 113),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3606,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,(R (R Z5306 u48 48) u112 112),Z979,Z979⟩,⟨Z1780,Z7036,Z1780,Z1780⟩,(R u116 Z2666 116)⟩,⟨⟨Z188,Z3866,Z188,Z188⟩,⟨Z1254,(R (R Z5688 u48 48) u112 112),Z1254,Z1254⟩,⟨Z1996,Z7414,Z1996,Z1996⟩,Z2830⟩,⟨⟨Z366,(R (R (R Z4763 u48 48) u78 78) u112 112),Z366,Z366⟩,⟨(R Z1407 u92 92),Z6198,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2205,Z7587,Z2205,Z2205⟩,Z2999⟩,⟨⟨(R Z615 u92 92),(R (R (R Z5083 u48 48) u78 78) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1577,(R (R Z6794 u24 24) u88 88),Z1577,Z1577⟩,⟨(R u109 Z2327 109),(R Z7767 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3275⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 Z1019 116),Z5399,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1863 u52 52),(R (R Z7190 u24 24) u88 88),(R Z1863 u52 52),(R Z1863 u52 52)⟩,(R u49 Z2694 49)⟩,⟨⟨Z247,Z3976,Z247,Z247⟩,⟨Z1307,(R (R (R Z5781 u48 48) u112 112) u126 126),Z1307,Z1307⟩,⟨Z2048,Z7438,Z2048,Z2048⟩,(R (R Z2862 u24 24) u52 52)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4896 u48 48) u112 112) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1425,(R (R Z6450 u24 24) u88 88),Z1425,Z1425⟩,⟨(R u107 Z2230 107),(R (R (R Z7645 u24 24) u88 88) u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3073 u52 52)⟩,⟨⟨Z696,(R (R Z5136 u78 78) u126 126),Z696,Z696⟩,⟨Z1603,Z6892,Z1603,Z1603⟩,(R u49 Z2496 49),Z3337⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1112 22),(R (R Z5572 u48 48) u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u109 Z1930 109),(R (R Z7227 u24 24) u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2748⟩,⟨⟨Z314,(R (R Z4234 u48 48) u112 112),Z314,Z314⟩,⟨Z1323,(R (R Z5843 u48 48) u112 112),Z1323,Z1323⟩,⟨Z2081,Z7485,Z2081,Z2081⟩,(R u49 Z2902 49)⟩,⟨⟨Z501,(R (R Z4986 u48 48) u112 112),Z501,Z501⟩,⟨(R u93 Z1497 93),(R (R Z6490 u24 24) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u43 Z2251 43),(R (R Z7672 u24 24) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u16 Z788 16),(R (R (R Z5184 u48 48) u78 78) u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1623,Z6955,Z1623,Z1623⟩,(R u113 Z2520 113),Z3456⟩⟩,⟨⟨⟨Z164,Z3825,Z164,Z164⟩,⟨(R Z1172 u24 24),(R Z5615 u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1980,(R Z7253 u92 92),Z1980,Z1980⟩,Z2797⟩,⟨⟨Z345,(R (R Z4632 u48 48) u112 112),Z345,Z345⟩,⟨(R Z1354 u92 92),(R (R Z5984 u24 24) u88 88),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7531,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2965⟩,⟨⟨(R u107 Z554 107),(R Z5045 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1517 93),Z6646,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2310 45),Z7701,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3237⟩,⟨⟨Z924,Z5257,Z924,Z924⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6983,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2588 49),Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z985,Z5336,Z985,Z985⟩,⟨(R u43 Z1789 43),Z7092,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u116 Z2670 116)⟩,⟨⟨Z193,Z3875,Z193,Z193⟩,⟨(R Z1279 u29 29),(R (R (R Z5700 u48 48) u112 112) u126 126),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2020,(R (R Z7423 u24 24) u88 88),Z2020,Z2020⟩,Z2834⟩,⟨⟨Z383,(R (R Z4794 u48 48) u112 112),Z383,Z383⟩,⟨(R Z1411 u92 92),(R (R Z6304 u24 24) u88 88),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2213 43),Z7601,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u45 Z622 45),(R Z5108 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1581,(R (R Z6820 u24 24) u88 88),Z1581,Z1581⟩,⟨(R u45 Z2336 45),Z7774,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,(R (R Z5409 u48 48) u112 112),Z1042,Z1042⟩,⟨(R u116 Z1875 116),Z7194,(R u116 Z1875 116),(R u116 Z1875 116)⟩,(R u113 Z2714 113)⟩,⟨⟨Z269,(R (R Z4032 u48 48) u112 112),Z269,Z269⟩,⟨Z1311,(R (R Z5791 u48 48) u112 112),Z1311,Z1311⟩,⟨Z2053,(R Z7444 u92 92),Z2053,Z2053⟩,(R u116 Z2867 116)⟩,⟨⟨Z471,(R Z4911 u78 78),Z471,Z471⟩,⟨Z1429,(R (R Z6458 u24 24) u88 88),Z1429,Z1429⟩,⟨(R u107 Z2235 107),(R (R (R Z7650 u24 24) u88 88) u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3077 u52 52)⟩,⟨⟨Z764,(R Z5153 u78 78),Z764,Z764⟩,⟨Z1607,Z6915,Z1607,Z1607⟩,(R u113 Z2508 113),Z3357⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u22 Z1116 22) u24 24),(R (R Z5580 u48 48) u112 112),(R (R u22 Z1116 22) u24 24),(R (R u22 Z1116 22) u24 24)⟩,⟨Z1943,(R (R Z7235 u24 24) u88 88),Z1943,Z1943⟩,Z2763⟩,⟨⟨Z330,(R (R Z4296 u48 48) u112 112),Z330,Z330⟩,⟨Z1327,(R (R Z5853 u48 48) u112 112),Z1327,Z1327⟩,⟨Z2088,(R (R (R Z7502 u24 24) u88 88) u92 92),Z2088,Z2088⟩,(R u113 Z2930 113)⟩,⟨⟨(R Z508 u78 78),Z4999,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1501 93),Z6528,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u107 Z2272 107),(R (R Z7682 u24 24) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3176⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5189 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1637 16),Z6963,(R u16 Z1637 16),(R u16 Z1637 16)⟩,(R u49 Z2530 49),Z3463⟩⟩,⟨⟨⟨Z174,Z3829,Z174,Z174⟩,⟨Z1187,(R (R Z5633 u48 48) u112 112),Z1187,Z1187⟩,⟨Z1984,Z7261,Z1984,Z1984⟩,Z2815⟩,⟨⟨Z349,(R (R Z4676 u48 48) u112 112),Z349,Z349⟩,⟨(R Z1359 u92 92),(R (R Z6054 u24 24) u88 88),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2177,(R (R Z7567 u24 24) u88 88),Z2177,Z2177⟩,Z2976⟩,⟨⟨Z559,(R (R Z5050 u48 48) u112 112),Z559,Z559⟩,⟨Z1531,Z6718,Z1531,Z1531⟩,⟨(R u109 Z2314 109),Z7732,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3258⟩,⟨⟨Z933,Z5274,Z933,Z933⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6992 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u116 (R u113 Z2605 113) 116),Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z959,(R (R Z5293 u48 48) u112 112),Z959,Z959⟩,⟨Z1756,Z7005,Z1756,Z1756⟩,(R u116 Z2659 116)⟩,⟨⟨Z180,Z3854,Z180,Z180⟩,⟨Z1192,(R (R (R Z5645 u48 48) u112 112) u126 126),Z1192,Z1192⟩,⟨Z1989,Z7279,Z1989,Z1989⟩,Z2820⟩,⟨⟨Z354,(R (R (R Z4702 u48 48) u112 112) u126 126),Z354,Z354⟩,⟨Z1371,Z6094,Z1371,Z1371⟩,⟨Z2197,(R (R Z7572 u24 24) u88 88),Z2197,Z2197⟩,Z2992⟩,⟨⟨(R u16 Z582 16),(R Z5063 u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u22 Z1536 22),(R (R Z6736 u24 24) u88 88),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u109 Z2320 109),(R Z7744 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3264⟩⟩,⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨Z992,(R (R Z5377 u48 48) u112 112),Z992,Z992⟩,⟨(R u107 Z1828 107),(R (R Z7114 u24 24) u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u116 Z2675 116)⟩,⟨⟨(R u65 Z227 65),Z3880,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),(R (R Z5769 u48 48) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2032,(R (R Z7428 u24 24) u88 88),Z2032,Z2032⟩,Z2839⟩,⟨⟨(R Z402 u88 88),(R (R Z4871 u48 48) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1418,Z6336,Z1418,Z1418⟩,⟨(R u43 Z2223 43),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5121 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1592,(R Z6844 u92 92),Z1592,Z1592⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z7793,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,(R (R Z3313 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3683,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1091 u86 86),Z5515,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1885,Z7201,Z1885,Z1885⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z296 u86 86),(R Z4115 u126 126),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1316,(R (R Z5810 u48 48) u112 112),Z1316,Z1316⟩,⟨Z2062,(R Z7452 u92 92),Z2062,Z2062⟩,Z2874⟩,⟨⟨Z483,(R (R Z4947 u48 48) u112 112),Z483,Z483⟩,⟨Z1434,(R (R Z6470 u24 24) u88 88),Z1434,Z1434⟩,⟨(R u107 Z2240 107),(R (R Z7656 u24 24) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u116 Z3092 116)⟩,⟨⟨Z776,(R (R (R Z5167 u48 48) u78 78) u112 112),Z776,Z776⟩,⟨(R u93 Z1612 93),(R Z6936 u92 92),(R u93 Z1612 93),(R u93 Z1612 93)⟩,(R u113 Z2513 113),Z3418⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1159,(R (R Z5593 u48 48) u112 112),Z1159,Z1159⟩,⟨Z1969,Z7242,Z1969,Z1969⟩,(R (R Z2784 u86 86) u126 126)⟩,⟨⟨Z335,(R (R Z4494 u48 48) u112 112),Z335,Z335⟩,⟨Z1341,(R (R (R Z5864 u48 48) u112 112) u126 126),Z1341,Z1341⟩,⟨(R Z2099 u112 112),(R (R Z7509 u24 24) u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2949⟩,⟨⟨(R u43 Z522 43),(R Z5019 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1507 93),Z6569,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2298 45),(R (R Z7687 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3184⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5241,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1655,(R (R Z6974 u24 24) u88 88),Z1655,Z1655⟩,(R u116 (R u113 Z2552 113) 116),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R (R Z5303 u48 48) u112 112),Z969,Z969⟩,⟨Z1772,Z7026,Z1772,Z1772⟩,(R u116 Z2663 116)⟩,⟨⟨Z185,Z3861,Z185,Z185⟩,⟨(R Z1197 u88 88),(R Z5670 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1993,Z7402,Z1993,Z1993⟩,Z2827⟩,⟨⟨Z360,(R (R Z4708 u48 48) u112 112),Z360,Z360⟩,⟨Z1400,Z6156,Z1400,Z1400⟩,⟨Z2202,(R (R Z7577 u24 24) u88 88),Z2202,Z2202⟩,Z2996⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5072 u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1546 93),(R (R Z6781 u24 24) u88 88),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u109 Z2324 109),(R Z7755 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3269⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1014 u24 24) u52 52),(R (R Z5385 u48 48) u112 112),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R Z1858 u52 52),(R Z7134 u92 92),(R Z1858 u52 52),(R Z1858 u52 52)⟩,(R u116 Z2679 116)⟩,⟨⟨(R u65 Z237 65),Z3884,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u93 Z1293 93),(R Z5777 u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2044,(R (R Z7433 u24 24) u88 88),Z2044,Z2044⟩,Z2848⟩,⟨⟨Z406,(R (R Z4889 u48 48) u112 112),Z406,Z406⟩,⟨Z1422,(R (R Z6356 u24 24) u88 88),Z1422,Z1422⟩,⟨(R u107 Z2227 107),(R (R Z7642 u24 24) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3047⟩,⟨⟨(R u16 Z683 16),(R Z5132 u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1600 93),Z6855,(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7842,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3317⟩⟩,⟨⟨⟨Z87,Z3707,Z87,Z87⟩,⟨(R u22 Z1103 22),(R (R Z5546 u48 48) u112 112),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u109 Z1918 109),(R Z7217 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u22 Z2743 22)⟩,⟨⟨Z300,(R (R (R Z4171 u48 48) u78 78) u112 112),Z300,Z300⟩,⟨Z1320,(R (R (R Z5830 u48 48) u112 112) u126 126),Z1320,Z1320⟩,⟨Z2076,Z7464,Z2076,Z2076⟩,(R u116 Z2883 116)⟩,⟨⟨Z495,(R Z4977 u126 126),Z495,Z495⟩,⟨(R u93 Z1494 93),(R (R Z6482 u24 24) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u43 Z2245 43),(R (R Z7663 u24 24) u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u16 Z782 16),(R (R (R Z5178 u48 48) u78 78) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1616,Z6942,Z1616,Z1616⟩,(R u113 Z2517 113),Z3452⟩⟩,⟨⟨⟨Z160,Z3769,Z160,Z160⟩,⟨Z1164,Z5611,Z1164,Z1164⟩,⟨Z1975,(R Z7248 u92 92),Z1975,Z1975⟩,Z2789⟩,⟨⟨Z342,(R (R Z4572 u48 48) u112 112),Z342,Z342⟩,⟨Z1351,(R (R (R Z5868 u48 48) u112 112) u126 126),Z1351,Z1351⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7525 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2960⟩,⟨⟨(R u107 Z547 107),(R Z5034 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1514 93),Z6600,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2306 45),(R Z7693 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3234⟩,⟨⟨(R u22 Z894 22),Z5248,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R Z6979 u24 24) u88 88),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,(R u113 Z2556 113),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3608,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,(R Z5310 u126 126),Z980,Z980⟩,⟨Z1781,(R (R Z7070 u24 24) u88 88),Z1781,Z1781⟩,(R u116 Z2667 116)⟩,⟨⟨Z190,Z3868,Z190,Z190⟩,⟨Z1258,(R (R Z5693 u48 48) u112 112),Z1258,Z1258⟩,⟨Z2006,Z7415,Z2006,Z2006⟩,Z2831⟩,⟨⟨(R u16 Z368 16),(R Z4765 u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1408 u92 92),Z6218,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2206,(R Z7595 u92 92),Z2206,Z2206⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z5085 u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1578,Z6797,Z1578,Z1578⟩,⟨(R u109 Z2328 109),(R Z7768 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 Z1025 116),Z5402,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1866 116),Z7191,(R u116 Z1866 116),(R u116 Z1866 116)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u22 Z261 22),(R Z3980 u78 78),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1308,(R (R Z5782 u48 48) u112 112),Z1308,Z1308⟩,⟨Z2049,Z7440,Z2049,Z2049⟩,(R Z2864 u24 24)⟩,⟨⟨(R u65 Z440 65),(R (R Z4897 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1426,(R (R Z6452 u24 24) u88 88),Z1426,Z1426⟩,⟨(R u107 Z2232 107),(R (R (R Z7646 u24 24) u88 88) u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3074 u52 52)⟩,⟨⟨Z724,(R Z5150 u78 78),Z724,Z724⟩,⟨Z1604,(R (R Z6905 u24 24) u88 88),Z1604,Z1604⟩,(R u49 Z2505 49),Z3351⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3713,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1113 22),(R (R Z5577 u48 48) u112 112),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u109 Z1931 109),(R (R (R Z7228 u24 24) u88 88) u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u22 Z2749 22)⟩,⟨⟨Z320,(R (R Z4236 u48 48) u112 112),Z320,Z320⟩,⟨Z1324,(R (R Z5844 u48 48) u112 112),Z1324,Z1324⟩,⟨Z2082,Z7488,Z2082,Z2082⟩,(R u113 Z2921 113)⟩,⟨⟨Z505,Z4988,Z505,Z505⟩,⟨(R u93 Z1498 93),(R (R Z6492 u24 24) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u43 Z2252 43),(R (R Z7674 u24 24) u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 Z789 16),(R (R (R (R Z5185 u48 48) u78 78) u112 112) u126 126),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1625,Z6956,Z1625,Z1625⟩,(R u113 Z2521 113),Z3458⟩⟩,⟨⟨⟨Z165,Z3826,Z165,Z165⟩,⟨(R Z1173 u24 24),(R (R Z5620 u48 48) u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1981,(R Z7255 u92 92),Z1981,Z1981⟩,Z2801⟩,⟨⟨Z346,(R (R Z4654 u48 48) u112 112),Z346,Z346⟩,⟨(R Z1355 u92 92),Z5994,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2155,Z7535,Z2155,Z2155⟩,Z2970⟩,⟨⟨(R u107 Z556 107),(R (R Z5047 u48 48) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1518 93),Z6694,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2311 45),Z7703,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3244⟩,⟨⟨(R Z930 u86 86),Z5269,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6984,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u116 (R u113 Z2602 113) 116),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,Z5339,Z986,Z986⟩,⟨(R u43 Z1792 43),(R (R Z7095 u24 24) u88 88),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u116 Z2671 116)⟩,⟨⟨Z194,Z3876,Z194,Z194⟩,⟨(R Z1280 u29 29),(R (R Z5701 u48 48) u112 112),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2021,(R (R (R Z7424 u24 24) u88 88) u92 92),Z2021,Z2021⟩,Z2835⟩,⟨⟨Z386,(R (R Z4821 u48 48) u112 112),Z386,Z386⟩,⟨Z1414,Z6308,Z1414,Z1414⟩,⟨(R u43 Z2214 43),Z7602,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u45 Z627 45),(R (R (R Z5110 u48 48) u78 78) u112 112),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1582,(R (R Z6823 u24 24) u88 88),Z1582,Z1582⟩,⟨(R u45 Z2337 45),Z7781,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1068 u29 29),(R (R (R Z5410 u48 48) u112 112) u126 126),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R u116 Z1877 116),Z7196,(R u116 Z1877 116),(R u116 Z1877 116)⟩,(R u113 Z2718 113)⟩,⟨⟨Z277,(R Z4052 u78 78),Z277,Z277⟩,⟨Z1312,(R (R Z5797 u48 48) u112 112),Z1312,Z1312⟩,⟨Z2055,(R Z7445 u92 92),Z2055,Z2055⟩,Z2868⟩,⟨⟨Z472,(R Z4915 u78 78),Z472,Z472⟩,⟨Z1430,(R (R Z6460 u24 24) u88 88),Z1430,Z1430⟩,⟨(R u107 Z2236 107),(R (R (R Z7651 u24 24) u88 88) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3078 u52 52)⟩,⟨⟨(R Z772 u80 80),(R Z5154 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1608,Z6916,Z1608,Z1608⟩,(R u113 Z2509 113),Z3359⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u22 Z1119 22) u24 24),(R Z5582 u126 126),(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨Z1962,(R (R Z7236 u24 24) u88 88),Z1962,Z1962⟩,Z2772⟩,⟨⟨Z331,(R (R Z4402 u48 48) u112 112),Z331,Z331⟩,⟨Z1330,(R (R Z5854 u48 48) u112 112),Z1330,Z1330⟩,⟨Z2091,(R (R Z7503 u24 24) u88 88),Z2091,Z2091⟩,(R u113 Z2934 113)⟩,⟨⟨Z509,(R Z5000 u126 126),Z509,Z509⟩,⟨(R u93 Z1503 93),Z6532,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2276 107),(R (R Z7683 u24 24) u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3179⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5196,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1638,Z6967,Z1638,Z1638⟩,(R u49 Z2532 49),Z3464⟩⟩,⟨⟨⟨Z175,Z3830,Z175,Z175⟩,⟨Z1188,(R Z5636 u126 126),Z1188,Z1188⟩,⟨Z1985,Z7263,Z1985,Z1985⟩,Z2816⟩,⟨⟨Z350,(R (R Z4694 u48 48) u112 112),Z350,Z350⟩,⟨Z1360,(R (R Z6056 u24 24) u88 88),Z1360,Z1360⟩,⟨Z2178,(R (R (R Z7568 u24 24) u88 88) u92 92),Z2178,Z2178⟩,Z2982⟩,⟨⟨Z565,(R Z5052 u126 126),Z565,Z565⟩,⟨Z1532,(R (R Z6719 u24 24) u88 88),Z1532,Z1532⟩,⟨(R u109 Z2315 109),(R Z7737 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3260⟩,⟨⟨(R Z934 u86 86),(R Z5275 u126 126),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1731,(R Z6993 u92 92),Z1731,Z1731⟩,(R u113 Z2613 113),Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,(R (R Z5298 u48 48) u112 112),Z960,Z960⟩,⟨Z1768,Z7007,Z1768,Z1768⟩,(R u116 Z2660 116)⟩,⟨⟨Z181,Z3858,Z181,Z181⟩,⟨Z1193,(R (R Z5646 u48 48) u112 112),Z1193,Z1193⟩,⟨Z1990,Z7288,Z1990,Z1990⟩,Z2821⟩,⟨⟨(R u16 Z355 16),(R (R (R Z4704 u48 48) u112 112) u126 126),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1383,Z6100,Z1383,Z1383⟩,⟨Z2199,(R (R Z7574 u24 24) u88 88),Z2199,Z2199⟩,(R Z2993 u126 126)⟩,⟨⟨Z589,(R Z5065 u78 78),Z589,Z589⟩,⟨(R u22 Z1537 22),Z6739,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u109 Z2321 109),(R Z7745 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3265⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z997,Z5379,Z997,Z997⟩,⟨Z1833,(R (R Z7115 u24 24) u88 88),Z1833,Z1833⟩,(R u116 Z2676 116)⟩,⟨⟨(R u65 Z231 65),Z3881,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u93 Z1287 93),(R Z5772 u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2035,(R (R Z7430 u24 24) u88 88),Z2035,Z2035⟩,Z2840⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4878 u48 48) u112 112),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1419,Z6344,Z1419,Z1419⟩,⟨(R u43 Z2224 43),(R (R Z7634 u24 24) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5122 u48 48) u78 78) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1593 u29 29),(R Z6847 u92 92),(R Z1593 u29 29),(R Z1593 u29 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7795,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1100 22),(R (R Z5516 u48 48) u112 112),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1890,(R (R Z7203 u24 24) u88 88),Z1890,Z1890⟩,Z2731⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4152 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1317,(R (R Z5823 u48 48) u112 112),Z1317,Z1317⟩,⟨Z2065,Z7457,Z2065,Z2065⟩,(R u116 Z2877 116)⟩,⟨⟨Z485,Z4966,Z485,Z485⟩,⟨Z1436,(R (R Z6472 u24 24) u88 88),Z1436,Z1436⟩,⟨(R u107 Z2241 107),(R (R Z7657 u24 24) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u116 Z3095 116)⟩,⟨⟨(R u16 Z778 16),(R Z5169 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1613 93),Z6937,(R u93 Z1613 93),(R u93 Z1613 93)⟩,(R u113 Z2514 113),Z3434⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,Z5595,Z1160,Z1160⟩,⟨Z1970,Z7244,Z1970,Z1970⟩,(R (R Z2785 u86 86) u126 126)⟩,⟨⟨Z336,(R (R Z4496 u48 48) u112 112),Z336,Z336⟩,⟨Z1342,(R (R Z5865 u48 48) u112 112),Z1342,Z1342⟩,⟨(R Z2100 u112 112),(R (R Z7511 u24 24) u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2952⟩,⟨⟨(R u43 Z531 43),(R (R Z5024 u48 48) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1509 93),Z6574,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2299 45),(R Z7688 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5242 u48 48) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R Z6975 u24 24) u88 88),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,(R u113 Z2553 113),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3581,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,(R (R Z5304 u48 48) u112 112),Z970,Z970⟩,⟨Z1774,Z7031,Z1774,Z1774⟩,(R u116 Z2664 116)⟩,⟨⟨Z186,Z3862,Z186,Z186⟩,⟨(R Z1198 u88 88),(R (R Z5675 u48 48) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1994,Z7409,Z1994,Z1994⟩,Z2828⟩,⟨⟨(R u16 Z362 16),(R (R Z4746 u48 48) u112 112),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1403,Z6160,Z1403,Z1403⟩,⟨Z2203,(R Z7578 u92 92),Z2203,Z2203⟩,(R Z2997 u126 126)⟩,⟨⟨(R Z613 u80 80),(R Z5076 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),Z6784,(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,⟨(R u109 Z2325 109),(R Z7764 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3271⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1015 u24 24) u52 52),(R (R Z5392 u48 48) u112 112),(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨Z1859,Z7141,Z1859,Z1859⟩,(R u116 Z2680 116)⟩,⟨⟨(R u65 Z239 65),Z3885,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1299 93),(R (R Z5779 u48 48) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2046,(R Z7434 u92 92),Z2046,Z2046⟩,Z2854⟩,⟨⟨(R u1 Z414 1),(R (R Z4894 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1423,(R (R Z6402 u24 24) u88 88),Z1423,Z1423⟩,⟨(R u107 Z2228 107),(R (R (R Z7643 u24 24) u88 88) u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3052⟩,⟨⟨(R u16 Z685 16),(R (R (R Z5133 u48 48) u78 78) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1601 93),Z6873,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7850,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1104 22),(R (R Z5554 u48 48) u112 112),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u109 Z1924 109),Z7223,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2745⟩,⟨⟨Z309,(R (R (R Z4172 u48 48) u78 78) u112 112),Z309,Z309⟩,⟨Z1321,(R (R Z5831 u48 48) u112 112),Z1321,Z1321⟩,⟨Z2078,Z7475,Z2078,Z2078⟩,(R Z2890 u88 88)⟩,⟨⟨Z499,Z4979,Z499,Z499⟩,⟨(R u93 Z1495 93),(R (R Z6484 u24 24) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u43 Z2246 43),(R (R Z7665 u24 24) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u16 Z783 16),(R (R Z5181 u78 78) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1617,Z6945,Z1617,Z1617⟩,(R u113 Z2518 113),Z3454⟩⟩,⟨⟨⟨Z161,Z3773,Z161,Z161⟩,⟨Z1166,(R (R Z5612 u48 48) u112 112),Z1166,Z1166⟩,⟨Z1976,(R Z7249 u92 92),Z1976,Z1976⟩,Z2795⟩,⟨⟨Z343,Z4576,Z343,Z343⟩,⟨Z1352,(R Z5872 u126 126),Z1352,Z1352⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7528 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2962⟩,⟨⟨(R u107 Z548 107),(R (R Z5037 u48 48) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1515 93),Z6620,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2307 45),(R Z7695 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3235⟩,⟨⟨Z907,(R (R Z5253 u48 48) u112 112),Z907,Z907⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R Z6980 u24 24) u88 88),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,(R u113 Z2557 113),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z983,Z5333,Z983,Z983⟩,⟨Z1782,Z7078,Z1782,Z1782⟩,(R u116 Z2668 116)⟩,⟨⟨Z191,Z3873,Z191,Z191⟩,⟨(R Z1276 u29 29),(R (R Z5698 u48 48) u112 112),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2017,Z7419,Z2017,Z2017⟩,Z2832⟩,⟨⟨(R u16 Z371 16),(R Z4767 u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1409 u92 92),Z6226,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2210 43),(R Z7596 u92 92),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z5102 u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1579,(R (R Z6806 u24 24) u88 88),Z1579,Z1579⟩,⟨(R u45 Z2334 45),Z7772,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3279⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1031 116),(R (R Z5403 u48 48) u112 112),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1869 116),(R Z7192 u92 92),(R u116 Z1869 116),(R u116 Z1869 116)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u22 Z263 22),Z4012,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1309,(R Z5784 u126 126),Z1309,Z1309⟩,⟨Z2050,Z7442,Z2050,Z2050⟩,(R (R Z2865 u24 24) u52 52)⟩,⟨⟨Z455,(R Z4907 u78 78),Z455,Z455⟩,⟨Z1427,(R (R (R Z6454 u24 24) u88 88) u92 92),Z1427,Z1427⟩,⟨(R u107 Z2233 107),(R (R (R Z7648 u24 24) u88 88) u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3075⟩,⟨⟨(R u16 Z732 16),(R Z5151 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1605,Z6913,Z1605,Z1605⟩,(R u113 Z2506 113),Z3352⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1114 22),(R (R Z5578 u48 48) u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u109 Z1936 109),(R (R Z7229 u24 24) u88 88),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u22 Z2750 22)⟩,⟨⟨Z328,Z4276,Z328,Z328⟩,⟨Z1325,(R (R (R Z5845 u48 48) u112 112) u126 126),Z1325,Z1325⟩,⟨Z2085,(R (R Z7489 u24 24) u88 88),Z2085,Z2085⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z506 u78 78),Z4992,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1499 93),(R Z6496 u92 92),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u107 Z2270 107),(R (R Z7675 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3169⟩,⟨⟨(R u16 Z791 16),(R (R (R Z5186 u48 48) u78 78) u112 112),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u16 Z1628 16),(R (R Z6959 u24 24) u88 88),(R u16 Z1628 16),(R u16 Z1628 16)⟩,(R u49 Z2528 49),Z3460⟩⟩,⟨⟨⟨Z172,Z3827,Z172,Z172⟩,⟨Z1185,(R (R Z5627 u48 48) u112 112),Z1185,Z1185⟩,⟨Z1982,(R Z7256 u92 92),Z1982,Z1982⟩,Z2807⟩,⟨⟨Z347,(R (R Z4656 u48 48) u112 112),Z347,Z347⟩,⟨(R Z1356 u92 92),Z6034,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2175,Z7536,Z2175,Z2175⟩,Z2971⟩,⟨⟨(R u107 Z557 107),(R (R Z5048 u48 48) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1519,Z6708,Z1519,Z1519⟩,⟨(R u45 Z2312 45),Z7704,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3246⟩,⟨⟨(R Z931 u86 86),Z5271,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6988,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u116 (R u113 Z2603 113) 116),Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,(R (R Z5347 u48 48) u112 112),Z988,Z988⟩,⟨(R u107 Z1815 107),(R (R (R Z7108 u24 24) u88 88) u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u116 Z2672 116)⟩,⟨⟨(R u65 Z221 65),Z3877,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),(R Z5707 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2022,(R (R Z7425 u24 24) u88 88),Z2022,Z2022⟩,Z2836⟩,⟨⟨Z392,(R (R Z4833 u48 48) u112 112),Z392,Z392⟩,⟨Z1415,(R Z6310 u92 92),Z1415,Z1415⟩,⟨(R u43 Z2216 43),Z7604,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u109 Z657 109),(R Z5114 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1589,(R (R Z6825 u24 24) u88 88),Z1589,Z1589⟩,⟨(R u45 Z2338 45),Z7783,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1082 93),(R (R Z5411 u48 48) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u116 Z1879 116),Z7198,(R u116 Z1879 116),(R u116 Z1879 116)⟩,(R u113 Z2719 113)⟩,⟨⟨Z286,Z4084,Z286,Z286⟩,⟨Z1313,(R (R Z5802 u48 48) u112 112),Z1313,Z1313⟩,⟨Z2056,(R Z7447 u92 92),Z2056,Z2056⟩,Z2869⟩,⟨⟨Z475,(R (R (R Z4916 u48 48) u78 78) u112 112),Z475,Z475⟩,⟨Z1431,(R (R Z6462 u24 24) u88 88),Z1431,Z1431⟩,⟨(R u107 Z2237 107),(R (R Z7652 u24 24) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u116 Z3080 116)⟩,⟨⟨(R Z773 u80 80),(R (R Z5155 u78 78) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1609 93),Z6932,(R u93 Z1609 93),(R u93 Z1609 93)⟩,(R u113 Z2510 113),Z3380⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3721,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1120 22),Z5583,(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z1964,(R (R Z7237 u24 24) u88 88),Z1964,Z1964⟩,(R Z2781 u126 126)⟩,⟨⟨Z332,(R (R Z4404 u48 48) u112 112),Z332,Z332⟩,⟨Z1333,(R (R (R Z5855 u48 48) u112 112) u126 126),Z1333,Z1333⟩,⟨Z2094,(R (R Z7504 u24 24) u88 88),Z2094,Z2094⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z510 u78 78),Z5015,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1504 93),(R Z6534 u92 92),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u107 Z2277 107),(R (R Z7684 u24 24) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3180⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5198,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u16 Z1641 16),(R (R Z6971 u24 24) u88 88),(R u16 Z1641 16),(R u16 Z1641 16)⟩,(R u116 (R u113 Z2549 113) 116),Z3465⟩⟩,⟨⟨⟨Z176,Z3831,Z176,Z176⟩,⟨Z1189,(R (R Z5638 u48 48) u112 112),Z1189,Z1189⟩,⟨Z1986,Z7264,Z1986,Z1986⟩,Z2817⟩,⟨⟨Z351,(R (R Z4696 u48 48) u112 112),Z351,Z351⟩,⟨Z1361,Z6066,Z1361,Z1361⟩,⟨Z2180,(R (R Z7569 u24 24) u88 88),Z2180,Z2180⟩,Z2986⟩,⟨⟨(R u16 Z576 16),(R Z5054 u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u22 Z1533 22),Z6722,(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u109 Z2316 109),(R Z7739 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3261⟩,⟨⟨Z936,Z5276,Z936,Z936⟩,⟨Z1742,(R Z6997 u92 92),Z1742,Z1742⟩,(R u113 Z2614 113),Z3557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,Z5300,Z967,Z967⟩,⟨Z1770,Z7008,Z1770,Z1770⟩,(R u116 Z2661 116)⟩,⟨⟨Z182,Z3859,Z182,Z182⟩,⟨(R Z1195 u88 88),(R (R Z5667 u48 48) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1991,Z7292,Z1991,Z1991⟩,Z2822⟩,⟨⟨Z357,(R (R Z4705 u48 48) u112 112),Z357,Z357⟩,⟨Z1385,(R (R Z6122 u24 24) u88 88),Z1385,Z1385⟩,⟨Z2200,(R (R Z7575 u24 24) u88 88),Z2200,Z2200⟩,(R Z2994 u126 126)⟩,⟨⟨Z593,(R (R (R Z5068 u48 48) u78 78) u112 112),Z593,Z593⟩,⟨Z1538,Z6755,Z1538,Z1538⟩,⟨(R u109 Z2322 109),(R Z7746 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3266⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1003,(R Z5380 u126 126),Z1003,Z1003⟩,⟨Z1837,(R (R Z7117 u24 24) u88 88),Z1837,Z1837⟩,(R u116 Z2677 116)⟩,⟨⟨(R u65 Z232 65),Z3882,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1290,(R (R Z5774 u48 48) u112 112),Z1290,Z1290⟩,⟨Z2038,(R (R Z7431 u24 24) u88 88),Z2038,Z2038⟩,Z2842⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4880,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1420,Z6348,Z1420,Z1420⟩,⟨(R u43 Z2225 43),(R (R Z7639 u24 24) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u16 Z672 16),(R Z5124 u78 78),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R Z1594 u29 29),Z6849,(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7796,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3315 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1101 22),(R (R Z5527 u48 48) u112 112),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u45 Z1892 45),(R (R Z7215 u24 24) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2734⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R Z4169 u48 48) u78 78) u112 112),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1318,(R (R Z5828 u48 48) u112 112),Z1318,Z1318⟩,⟨Z2068,Z7459,Z2068,Z2068⟩,(R u116 Z2878 116)⟩,⟨⟨Z488,Z4967,Z488,Z488⟩,⟨Z1437,(R (R Z6478 u24 24) u88 88),Z1437,Z1437⟩,⟨Z2242,(R (R Z7658 u24 24) u88 88),Z2242,Z2242⟩,(R Z3101 u92 92)⟩,⟨⟨(R u16 Z779 16),(R (R (R Z5173 u48 48) u78 78) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1614 93),Z6938,(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2515 113),Z3437⟩⟩,⟨⟨⟨Z139,Z3763,Z139,Z139⟩,⟨Z1161,(R Z5596 u126 126),Z1161,Z1161⟩,⟨Z1972,Z7246,Z1972,Z1972⟩,(R (R Z2786 u86 86) u126 126)⟩,⟨⟨Z340,(R (R Z4569 u48 48) u112 112),Z340,Z340⟩,⟨Z1343,(R (R (R Z5866 u48 48) u112 112) u126 126),Z1343,Z1343⟩,⟨(R Z2101 u112 112),(R Z7522 u92 92),(R Z2101 u112 112),(R Z2101 u112 112)⟩,Z2958⟩,⟨⟨(R u107 Z542 107),(R (R Z5031 u48 48) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1510 93),Z6586,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2300 45),(R Z7689 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3220⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5244,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1673 u88 88) u92 92),(R (R Z6976 u24 24) u88 88),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,(R u113 Z2554 113),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3585,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z971,(R (R (R Z5305 u48 48) u112 112) u126 126),Z971,Z971⟩,⟨Z1775,Z7033,Z1775,Z1775⟩,(R u116 Z2665 116)⟩,⟨⟨Z187,Z3863,Z187,Z187⟩,⟨(R Z1199 u88 88),(R (R Z5682 u48 48) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1995,(R (R Z7411 u24 24) u88 88),Z1995,Z1995⟩,Z2829⟩,⟨⟨(R u16 Z364 16),(R Z4754 u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1404,(R (R Z6186 u24 24) u88 88),Z1404,Z1404⟩,⟨Z2204,Z7586,Z2204,Z2204⟩,(R Z2998 u126 126)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z5078 u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1572,Z6786,Z1572,Z1572⟩,⟨(R u109 Z2326 109),(R Z7765 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3273⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,(R (R Z5398 u48 48) u112 112),Z1018,Z1018⟩,⟨(R Z1862 u52 52),Z7189,(R Z1862 u52 52),(R Z1862 u52 52)⟩,Z2681⟩,⟨⟨Z244,Z3886,Z244,Z244⟩,⟨Z1304,(R (R Z5780 u48 48) u112 112),Z1304,Z1304⟩,⟨Z2047,Z7435,Z2047,Z2047⟩,(R Z2861 u52 52)⟩,⟨⟨(R u65 Z434 65),(R (R Z4895 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1424,(R (R Z6404 u24 24) u88 88),Z1424,Z1424⟩,⟨(R u107 Z2229 107),(R (R (R Z7644 u24 24) u88 88) u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3065⟩,⟨⟨Z688,(R Z5135 u78 78),Z688,Z688⟩,⟨(R u93 Z1602 93),(R (R Z6889 u24 24) u88 88),(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u109 (R u107 Z2421 107) 109),Z3326⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1105 22),(R (R Z5567 u48 48) u112 112),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u109 Z1925 109),Z7225,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u22 Z2747 22)⟩,⟨⟨Z310,(R (R Z4233 u48 48) u112 112),Z310,Z310⟩,⟨Z1322,(R (R Z5838 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2079,Z7484,Z2079,Z2079⟩,Z2893⟩,⟨⟨Z500,Z4981,Z500,Z500⟩,⟨(R u93 Z1496 93),(R (R Z6486 u24 24) u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u43 Z2250 43),(R (R Z7669 u24 24) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u16 Z785 16),(R (R (R Z5183 u48 48) u78 78) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1618,(R (R Z6947 u24 24) u88 88),Z1618,Z1618⟩,(R u113 Z2519 113),Z3455⟩⟩,⟨⟨⟨Z162,Z3823,Z162,Z162⟩,⟨Z1167,Z5614,Z1167,Z1167⟩,⟨Z1979,(R Z7251 u92 92),Z1979,Z1979⟩,Z2796⟩,⟨⟨Z344,(R (R Z4604 u48 48) u112 112),Z344,Z344⟩,⟨Z1353,(R (R Z5982 u24 24) u88 88),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7530 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2963⟩,⟨⟨(R u107 Z551 107),(R (R Z5042 u48 48) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1516 93),Z6638,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2309 45),(R Z7696 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3236⟩,⟨⟨Z923,(R Z5256 u126 126),Z923,Z923⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R Z6981 u24 24) u88 88),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,(R u113 Z2558 113),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z984,(R (R Z5335 u48 48) u112 112),Z984,Z984⟩,⟨Z1784,(R (R Z7083 u24 24) u88 88),Z1784,Z1784⟩,(R u116 Z2669 116)⟩,⟨⟨Z192,Z3874,Z192,Z192⟩,⟨Z1278,(R (R Z5699 u48 48) u112 112),Z1278,Z1278⟩,⟨Z2018,Z7422,Z2018,Z2018⟩,Z2833⟩,⟨⟨Z380,(R (R Z4779 u48 48) u112 112),Z380,Z380⟩,⟨(R Z1410 u92 92),(R (R Z6302 u24 24) u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2212 43),Z7597,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3018 43)⟩,⟨⟨Z618,(R Z5105 u78 78),Z618,Z618⟩,⟨Z1580,(R (R (R Z6819 u24 24) u88 88) u92 92),Z1580,Z1580⟩,⟨(R u45 Z2335 45),Z7773,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5408 u48 48) u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u116 Z1873 116),Z7193,(R u116 Z1873 116),(R u116 Z1873 116)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u22 Z267 22),(R (R Z4030 u48 48) u112 112),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1310,(R Z5786 u126 126),Z1310,Z1310⟩,⟨Z2052,Z7443,Z2052,Z2052⟩,(R (R Z2866 u24 24) u52 52)⟩,⟨⟨Z459,(R Z4908 u78 78),Z459,Z459⟩,⟨Z1428,(R (R (R Z6456 u24 24) u88 88) u92 92),Z1428,Z1428⟩,⟨(R u107 Z2234 107),(R (R (R Z7649 u24 24) u88 88) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3076 u52 52)⟩,⟨⟨Z750,(R (R (R Z5152 u48 48) u78 78) u112 112),Z750,Z750⟩,⟨Z1606,Z6914,Z1606,Z1606⟩,(R u113 Z2507 113),Z3355⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1115 22),(R (R (R Z5579 u48 48) u112 112) u126 126),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1939,(R (R Z7234 u24 24) u88 88),Z1939,Z1939⟩,(R u22 Z2754 22)⟩,⟨⟨Z329,(R (R Z4294 u48 48) u112 112),Z329,Z329⟩,⟨Z1326,(R (R Z5846 u48 48) u112 112),Z1326,Z1326⟩,⟨Z2087,Z7492,Z2087,Z2087⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z507 u78 78),(R (R Z4997 u48 48) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1500 93),Z6520,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u107 Z2271 107),(R (R Z7677 u24 24) u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3171⟩,⟨⟨(R u16 Z794 16),(R (R Z5188 u78 78) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u16 Z1631 16),Z6962,(R u16 Z1631 16),(R u16 Z1631 16)⟩,(R u49 Z2529 49),Z3462⟩⟩,⟨⟨⟨Z173,Z3828,Z173,Z173⟩,⟨Z1186,(R Z5630 u126 126),Z1186,Z1186⟩,⟨Z1983,Z7257,Z1983,Z1983⟩,Z2809⟩,⟨⟨Z348,(R (R Z4674 u48 48) u112 112),Z348,Z348⟩,⟨Z1358,Z6044,Z1358,Z1358⟩,⟨Z2176,Z7565,Z2176,Z2176⟩,Z2975⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5049 u48 48) u112 112) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u22 Z1530 22),Z6716,(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u109 Z2313 109),Z7728,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3255⟩,⟨⟨(R Z932 u86 86),(R (R Z5272 u48 48) u112 112),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6991,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u116 (R u113 Z2604 113) 116),Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,(R (R Z5358 u48 48) u112 112),Z989,Z989⟩,⟨(R u107 Z1819 107),(R (R Z7109 u24 24) u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u116 Z2673 116)⟩,⟨⟨(R u65 Z225 65),Z3878,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1283,(R (R Z5756 u48 48) u112 112),Z1283,Z1283⟩,⟨Z2025,(R (R Z7426 u24 24) u88 88),Z2025,Z2025⟩,Z2837⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4844 u48 48) u112 112),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1416,(R Z6312 u92 92),Z1416,Z1416⟩,⟨(R u43 Z2217 43),Z7608,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u109 Z659 109),(R Z5115 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1590,(R (R Z6828 u24 24) u88 88),Z1590,Z1590⟩,⟨(R u45 Z2339 45),Z7786,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),Z5414,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u116 Z1880 116),Z7199,(R u116 Z1880 116),(R u116 Z1880 116)⟩,(R u113 Z2720 113)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4102 u48 48) u112 112),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1314,(R (R Z5808 u48 48) u112 112),Z1314,Z1314⟩,⟨Z2059,(R Z7449 u92 92),Z2059,Z2059⟩,(R u116 Z2871 116)⟩,⟨⟨Z478,(R (R Z4919 u78 78) u126 126),Z478,Z478⟩,⟨Z1432,(R (R Z6464 u24 24) u88 88),Z1432,Z1432⟩,⟨(R u107 Z2238 107),(R (R Z7653 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u116 Z3083 116)⟩,⟨⟨(R Z774 u80 80),(R Z5156 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1610 93),Z6933,(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R u113 Z2511 113),Z3412⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u22 Z1121 22) u24 24),Z5588,(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z1965,(R Z7238 u92 92),Z1965,Z1965⟩,(R (R Z2782 u86 86) u126 126)⟩,⟨⟨Z333,(R (R Z4450 u48 48) u112 112),Z333,Z333⟩,⟨Z1338,(R (R Z5856 u48 48) u112 112),Z1338,Z1338⟩,⟨(R Z2096 u112 112),(R (R Z7506 u24 24) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2942⟩,⟨⟨(R Z511 u78 78),(R (R Z5016 u48 48) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1505 93),(R Z6564 u92 92),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u107 Z2278 107),(R (R Z7685 u24 24) u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3181⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5203 u48 48) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1644 16),(R (R (R Z6972 u24 24) u88 88) u92 92),(R u16 Z1644 16),(R u16 Z1644 16)⟩,(R u116 (R u113 Z2550 113) 116),Z3467⟩⟩,⟨⟨⟨Z178,Z3847,Z178,Z178⟩,⟨Z1190,(R (R Z5643 u48 48) u112 112),Z1190,Z1190⟩,⟨Z1987,Z7270,Z1987,Z1987⟩,Z2818⟩,⟨⟨Z352,(R (R Z4698 u48 48) u112 112),Z352,Z352⟩,⟨Z1362,Z6074,Z1362,Z1362⟩,⟨Z2195,(R (R Z7570 u24 24) u88 88),Z2195,Z2195⟩,Z2987⟩,⟨⟨(R u16 Z577 16),(R Z5059 u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u22 Z1534 22),Z6724,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2317 109),(R Z7740 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3262⟩,⟨⟨Z941,(R (R Z5280 u48 48) u112 112),Z941,Z941⟩,⟨Z1754,(R Z6999 u92 92),Z1754,Z1754⟩,(R u113 Z2616 113),Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33423 ok33423)
