import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s30675 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 57349) (lf 57349)) (node (lf 57727649128485) (lf 927843783054745658) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 1144024268058640456) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 104457765781516) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 92918464454789) (lf 3490133) (lf 92918464454789) (lf 92918464454789)) (node (lf 167133284016168) (lf 1080956279210246184) (lf 167133284016168) (lf 167133284016168)) (node (lf 123709085573321) (lf 138554572243056) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503521126143666995278) (lf 17181327410) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 46730922074131) (lf 1179715) (lf 46730922074131) (lf 46730922074131)) (node (lf 9224227824150619963546) (lf 112160387203096) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973385241) (lf 9372081006510169096264) (lf 5973385241) (lf 5973385241)) (node (lf 8523800691) (lf 7674674288259443916838) (lf 8523800691) (lf 8523800691))) (node (node (lf 14765211796) (lf 1597612) (lf 14765211796) (lf 14765211796)) (node (lf 565315) (lf 9297996769550045495326) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 882780298318807048) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 8707800059272789360708) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (node (lf 128105521160329) (lf 1144021520621748288) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132458639373) (lf 113261912113206) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449976939) (lf 140753461166092) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 3539297) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730988573316399126) (lf 16107307120) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8855378520966094717072) (lf 9371864823832450269238) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974385) (lf 130854635290686) (lf 1974385) (lf 1974385))) (node (node (lf 10268893331) (lf 94568939978776) (lf 10268893331) (lf 10268893331)) (node (lf 1135012671898730668) (lf 8855301930079440338968) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 761883) (lf 1004392885984198664) (lf 761883) (lf 761883)) (node (lf 17249001705) (lf 855785088431358000) (lf 17249001705) (lf 17249001705))) (node (node (lf 999903581552427150) (lf 12214362166) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 125908377215173) (lf 9298086841542593069086) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 1153011673687425032) (lf 1876163) (lf 1876163)) (node (lf 9445881521099734106334) (lf 1153052362060709992) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (node (lf 129204227498123) (lf 1008919579315667022) (lf 129204227498123) (lf 129204227498123)) (node (lf 1062970472298815684) (lf 112163071557696) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68726792429645) (lf 140747420860436) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1216014781350232070) (lf 3228021) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 9076653868811560468630) (lf 1080973871396290632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 9371873833230728282170) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107217) (lf 747687701318516772) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028832560988168) (lf 1144021517937393688) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691372703) (lf 6862945487022662680606) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728715) (lf 14966882372) (lf 1728715) (lf 1728715)) (node (lf 1153055660596461752) (lf 1062963868517138480) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 774711505958748292) (lf 13825761358) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15503843527) (lf 138549740404776) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 8560117987306438590472) (lf 7852630117) (lf 7852630117)) (lf 17248952513))) (node (node (node (lf 13356032135) (lf 3424585) (lf 13356032135) (lf 13356032135)) (node (lf 16040419495) (lf 94568201715736) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125265038) (lf 123158993305676) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127590605) (lf 97867943788586) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13892837519) (lf 3473791) (lf 13892837519) (lf 13892837519)) (node (lf 864792845495894168) (lf 92369177608216) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777863) (lf 9298086860234290741312) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 7674674287159932289060) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080595979) (lf 1008913529518686238) (lf 2080595979) (lf 2080595979)) (node (lf 35738356260921) (lf 116558836432926) (lf 35738356260921) (lf 35738356260921)) (node (lf 16980386013) (lf 127558314950704) (lf 16980386013) (lf 16980386013)) (node (lf 16846250171) (lf 7674728343549600366652) (lf 16846250171) (lf 16846250171))) (node (node (lf 15503515783) (lf 17046683715) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614601) (lf 16107536496) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 9529573388) (lf 7047274535) (lf 7047274535)) (lf 3293449)))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 1106053) (lf 1106053)) (node (lf 31339370061833) (lf 1008913531397734458) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893214411) (lf 1080976072298594380) (lf 13893214411) (lf 13893214411)) (node (lf 15638257865) (lf 882808885621522444) (lf 15638257865) (lf 15638257865))) (node (node (lf 110512261111941) (lf 3490135) (lf 110512261111941) (lf 110512261111941)) (node (lf 102816619585683) (lf 102266125287482) (lf 102816619585683) (lf 102816619585683)) (node (lf 132505178595473) (lf 7379535399074901999670) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735783) (lf 129754720993336) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108257235091) (lf 102265521307706) (lf 117108257235091) (lf 117108257235091)) (node (lf 68723839311931) (lf 131951596797976) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101272277) (lf 9372026965513663807564) (lf 15101272277) (lf 15101272277)) (node (lf 7986798647) (lf 7674692302657953431590) (lf 7986798647) (lf 7986798647))) (node (node (lf 14765490324) (lf 107214867365946) (lf 14765490324) (lf 14765490324)) (node (lf 1630403) (lf 7600923336363444011038) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 9127198728) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9335178535360133824700) (lf 1153051260133146692) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468488) (lf 1008916280780783688) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827885064449117683724) (lf 138550679928886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 107761669537806) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033517067) (lf 3342691) (lf 5033517067) (lf 5033517067)) (node (lf 105015777091751) (lf 1008906381753581622) (lf 105015777091751) (lf 105015777091751)) (node (lf 942163) (lf 7379562422871689527354) (lf 942163) (lf 942163)) (node (lf 62129856913489) (lf 17181474884) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546515) (lf 13087473688) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956091) (lf 9298059816646293913624) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007691) (lf 1004407179635572744) (lf 1007691) (lf 1007691)) (node (lf 17248985273) (lf 882808885621522480) (lf 17248985273) (lf 17248985273))) (node (node (lf 352291) (lf 12482797626) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 9372026940224896368670) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 7010510420318724866056) (lf 1892547) (lf 1892547)) (node (lf 9408965512754617893054) (lf 1153055660998295662) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (node (lf 103915460059301) (lf 1080980471888609364) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028197556239) (lf 131954281152576) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104396091627) (lf 91270471270436) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 87420906365063) (lf 3449251) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339772715033) (lf 1080976070419546188) (lf 31339772715033) (lf 31339772715033)) (node (lf 729171) (lf 9372026955618059157562) (lf 729171) (lf 729171)) (node (lf 132507057856721) (lf 7674593222366639472676) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715094462601) (lf 10603487262) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200686117023) (lf 819749700785061918) (lf 140200686117023) (lf 140200686117023)) (node (lf 1663131) (lf 2097375) (lf 1663131) (lf 1663131)) (node (lf 8389615675) (lf 1071984262045827120) (lf 8389615675) (lf 8389615675))) (node (node (lf 1026915284114751620) (lf 15033172003) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 9371783751342576058408) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 8560145008904202862600) (lf 15906709733) (lf 15906709733)) (lf 3195139))) (node (node (node (lf 40133852209157) (lf 3375437) (lf 40133852209157) (lf 40133852209157)) (node (lf 12819161231) (lf 918817896531591192) (lf 12819161231) (lf 12819161231)) (node (lf 53331750412365) (lf 116562057658446) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167116) (lf 17181261866) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 114358941237384) (lf 107212987195422) (lf 114358941237384) (lf 114358941237384)) (node (lf 33539064487979) (lf 837764098891923480) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023635) (lf 9371900858127027437632) (lf 2023635) (lf 2023635)) (node (lf 1675407238955417700) (lf 8560145024297365651492) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1302683) (lf 1144021518340046878) (lf 1302683) (lf 1302683)) (node (lf 11806208975238779568176) (lf 139648580960286) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810645) (lf 1044957721445335096) (lf 1810645) (lf 1810645)) (node (lf 68727329366077) (lf 8781587031169715273788) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 26940786663461) (lf 900819991971561526) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906181) (lf 918834391085056054) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 393228) (lf 16040927463) (lf 16040927463)) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1597573) (lf 1597573)) (node (lf 101716168335525) (lf 1144021520219095098) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893197963) (lf 1144027566593523790) (lf 13893197963) (lf 13893197963)) (node (lf 15638241481) (lf 1044939574134423564) (lf 15638241481) (lf 15638241481))) (node (node (lf 110512261243017) (lf 3490139) (lf 110512261243017) (lf 110512261243017)) (node (lf 1089971177395601554) (lf 12214992950) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353741) (lf 7600923349557583544374) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114734831) (lf 114361826410556) (lf 17114734831) (lf 17114734831))) (node (node (lf 117108257235077) (lf 109964250185800) (lf 117108257235077) (lf 117108257235077)) (node (lf 139101174472891) (lf 9297978751853001097240) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101272265) (lf 9298239990318203011150) (lf 15101272265) (lf 15101272265)) (node (lf 2023607) (lf 140748897255466) (lf 2023607) (lf 2023607))) (node (node (lf 10551960982613777399830) (lf 113261241720910) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 55530505183301) (lf 9298023791147809767454) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976714764496) (lf 6125057697579801018376) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14093884496544902398014) (lf 1153049061915164752) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483134469) (lf 3277107) (lf 2483134469) (lf 2483134469)) (node (lf 1342130966965346338) (lf 1135017070347386952) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 121510062301381) (lf 112162668904506) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846282987) (lf 6125057700878335901710) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624500363) (lf 3244397) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 918836588229263418) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990867) (lf 9298023806540972556346) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 17181573200) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282159239) (lf 900827138058944536) (lf 12282159239) (lf 12282159239)) (node (lf 34638576148511) (lf 9371864807339775852568) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827037) (lf 950363984912433172) (lf 1827037) (lf 1827037)) (node (lf 17248886969) (lf 140750105313328) (lf 17248886969) (lf 17248886969))) (node (node (lf 1400995) (lf 12885450816) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 102265856147496) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 828737101985349640) (lf 1925283) (lf 1925283)) (lf 17249067249))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9597689991) (lf 9597689991)) (node (lf 103365704237220) (lf 1135030262339436640) (lf 103365704237220) (lf 103365704237220)) (node (lf 100949364644900102929465358) (lf 113263120072776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 114360215797796) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113810124972175) (lf 3391869) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953526455) (lf 1135039057157390448) (lf 12953526455) (lf 12953526455)) (node (lf 680007) (lf 9298059838636526469184) (lf 680007) (lf 680007)) (node (lf 1085498367919587536) (lf 828752495148138532) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 828746454143238280) (lf 819744752982736926) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819325087) (lf 1080958479173025822) (lf 12819325087) (lf 12819325087)) (node (lf 6510321749) (lf 1044951123033391140) (lf 6510321749) (lf 6510321749)) (node (lf 17114833147) (lf 140753461166128) (lf 17114833147) (lf 17114833147))) (node (node (lf 12282306727) (lf 16107044899) (lf 12282306727) (lf 12282306727)) (node (lf 57729796874249) (lf 12215222326) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 1153029265873731592) (lf 16443613413) (lf 16443613413)) (lf 3285391))) (node (node (node (lf 9740205152083657170948) (lf 3408207) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 104465014505614) (lf 10604380190) (lf 104465014505614) (lf 104465014505614)) (node (lf 62128917192783) (lf 139651802185806) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007367613317292) (lf 13153894448) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13959831688) (lf 139651063988259) (lf 13959831688) (lf 13959831688)) (node (lf 94905178124557991190806554) (lf 954857689203769368) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826967) (lf 9372026958916594040896) (lf 1826967) (lf 1826967)) (node (lf 16443662549) (lf 8781587017975575740452) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671579283) (lf 878307491728326696) (lf 10671579283) (lf 10671579283)) (node (lf 1441187618913452080) (lf 9297978755151535980574) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 794719) (lf 1044951124778221630) (lf 794719) (lf 794719)) (node (lf 14020088513050138345532) (lf 1153051259596275772) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 31339370061863) (lf 1008913531129298998) (lf 31339370061863) (lf 31339370061863)) (node (lf 119311039013001) (lf 900822191598796858) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911047) (lf 2097164) (lf 16040911047) (lf 16040911047)) (lf 3178773)))) (node (node (node (node (lf 1597575) (lf 3260711) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 1008913531800387648) (lf 128104447402121) (lf 128104447402121)) (node (lf 42336231399437) (lf 102266795671606) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789159081) (lf 140750642249740) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454317793297612932) (lf 3440993) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 93694038668630720082395158) (lf 13691387980) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085524113) (lf 7822320307239519846454) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718439) (lf 17181409340) (lf 17114718439) (lf 17114718439))) (node (node (lf 2080579607) (lf 138551552508028) (lf 2080579607) (lf 2080579607)) (node (lf 12953559213) (lf 7527136356769936703512) (lf 12953559213) (lf 12953559213)) (node (lf 14564270233) (lf 9372081013107238862932) (lf 14564270233) (lf 14564270233)) (node (lf 17114783927) (lf 1153029268155433002) (lf 17114783927) (lf 17114783927))) (node (node (lf 105014031999119) (lf 139649520787582) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681079912863791333380) (lf 9298059819944828796958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 7010501413119470108680) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358985975) (lf 1153052360450097232) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 10000343173) (lf 10000343173)) (node (lf 11611234443) (lf 1080976073842098252) (lf 11611234443) (lf 11611234443)) (node (lf 990906280989769924) (lf 131953878499386) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1941613) (lf 7010510423617259749390) (lf 1941613) (lf 1941613))) (node (node (lf 147339658502148) (lf 3457393) (lf 147339658502148) (lf 147339658502148)) (node (lf 9076653869361651925158) (lf 1135009370343440442) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632900) (lf 9298059835337991585850) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510795824) (lf 130857722298476) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10330428896601853558792) (lf 1008913529116033048) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115691405495) (lf 9298167903037351002136) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810587) (lf 14161510460) (lf 1810587) (lf 1810587)) (node (lf 1153056760913526968) (lf 1044942872669356080) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10773348921001831055364) (lf 13423370312) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302181895) (lf 113260972589096) (lf 5302181895) (lf 5302181895)) (node (lf 8929278100447367282850) (lf 936823494652854280) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17249050849))) (node (node (node (lf 10134610055) (lf 3260741) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674276) (lf 1135039060579942512) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 131405666967695) (lf 138551887888456) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 11140464678) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892706443) (lf 3359103) (lf 13892706443) (lf 13892706443)) (node (lf 106115288604825) (lf 86871619387416) (lf 106115288604825) (lf 106115288604825)) (node (lf 974919) (lf 9298077853035035983936) (lf 974919) (lf 974919)) (node (lf 16846332147) (lf 1044925280483147812) (lf 16846332147) (lf 16846332147))) (node (node (lf 972878684850667656) (lf 878307491057238046) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 140200551833759) (lf 105563719991326) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369941) (lf 1004407181648838694) (lf 8389369941) (lf 8389369941)) (node (lf 17114816755) (lf 8707746009480191049784) (lf 17114816755) (lf 17114816755))) (node (node (lf 127005875314855) (lf 16912769148) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485861384) (lf 13691617356) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 8781713103371979554824) (lf 16443547813) (lf 16443547813)) (lf 3547567))) (node (node (node (lf 92919001325703) (lf 3375445) (lf 92919001325703) (lf 92919001325703)) (node (lf 130854635749518) (lf 1008893187614048286) (lf 130854635749518) (lf 130854635749518)) (node (lf 62128917192777) (lf 139652204838996) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856897103) (lf 15972810800) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013707411) (lf 11544060048) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648939) (lf 100065759117336) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798002143725928598) (lf 8855392028460266979400) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443547861) (lf 936839987327270950) (lf 16443547861) (lf 16443547861))) (node (node (lf 12550627467) (lf 1144021519011135528) (lf 12550627467) (lf 12550627467)) (node (lf 140750441922748) (lf 7527109338470707314718) (lf 140750441922748) (lf 140750441922748)) (node (lf 1843423) (lf 140753059438696) (lf 1843423) (lf 1843423)) (node (lf 139105067245805) (lf 8781695118660283990078) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57728185999399) (lf 900827140340645946) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560226109437932765320) (lf 918844286689706056) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 1071946878649925644) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473689))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 90117) (lf 90117)) (node (lf 31338833158153) (lf 954865381221548067) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302231115) (lf 927853684967718988) (lf 5302231115) (lf 5302231115)) (node (lf 13282128667113555558440) (lf 130849266073612) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110510650499205) (lf 3539285) (lf 110510650499205) (lf 110510650499205)) (node (lf 1466419) (lf 1134999474738790440) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 139654083887216) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735787) (lf 103366441533496) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46730922074117) (lf 1597584) (lf 46730922074117) (lf 46730922074117)) (node (lf 9224218816401005428890) (lf 113259898847256) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288969) (lf 9298086866831360507980) (lf 6510288969) (lf 6510288969)) (node (lf 7986896951) (lf 8560118003799113007142) (lf 7986896951) (lf 7986896951))) (node (node (lf 120958896783508) (lf 100067102187574) (lf 120958896783508) (lf 120958896783508)) (node (lf 581699) (lf 9371783745845017919518) (lf 581699) (lf 581699)) (node (lf 53332555800657) (lf 140746615259144) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445872513900345131196) (lf 1153035866970128452) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (node (lf 828755251310133384) (lf 918844288233209928) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928551661581) (lf 116560447045686) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 140753863868428) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 3162467) (lf 2885787659) (lf 2885787659)) (node (lf 105015777091763) (lf 16912613500) (lf 105015777091763) (lf 105015777091763)) (node (lf 8855446076609906966672) (lf 9298086854736732602422) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946281) (lf 17181425726) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671562903) (lf 107213927677976) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 9298023787849274884120) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 1004393985495842824) (lf 680011) (lf 680011)) (node (lf 17249001657) (lf 936849882931986480) (lf 17249001657) (lf 17249001657))) (node (node (lf 8191210140077751713934) (lf 13087719478) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 9298113863140357341214) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 747672308155727880) (lf 1876131) (lf 1876131)) (node (lf 9445881521099733975230) (lf 1153055660595642472) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 13221798021) (lf 13221798021)) (node (lf 12550758539) (lf 1135020366734786638) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 113262583201856) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630988) (lf 8707800032884510294036) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 87420906365067) (lf 3277173) (lf 87420906365067) (lf 87420906365067)) (node (lf 1515577) (lf 1135017066924834888) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 9371900854828492554298) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 6789149506826970382372) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330573028832560971784) (lf 878294296917508126) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140200686117047) (lf 7084306415907579953182) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056403) (lf 14161674320) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 1071971067906097200) (lf 2056315) (lf 2056315))) (node (node (lf 1026915284316102818) (lf 13826023502) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893165191) (lf 139649252048936) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 8781478916191355863048) (lf 7315693637) (lf 7315693637)) (lf 17248821441))) (node (node (node (lf 7305658333200028598407) (lf 3457353) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819193999) (lf 10201727000) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092016033906830) (lf 131955086458956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590573) (lf 103365502009386) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7600770206283894702214) (lf 3506559) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1531963) (lf 7084306412609045069848) (lf 1531963) (lf 1531963)) (node (lf 2023641) (lf 9371873836529263165504) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 8560118002699601379364) (lf 2007157) (lf 2007157))) (node (node (lf 3959676955) (lf 1080971123556745246) (lf 3959676955) (lf 3959676955)) (node (lf 35738356260913) (lf 123155906297886) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843421) (lf 129749620514864) (lf 1843421) (lf 1843421)) (node (lf 9372081034555501134010) (lf 8781532987974186729532) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 127005875298439) (lf 17047249022) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147913) (lf 16912842876) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 738668406630367244) (lf 7449927751) (lf 7449927751)) (lf 3178765)))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 1138821) (lf 1138821)) (node (lf 57728186064937) (lf 1080971125435793466) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772262603) (lf 1144026467081896012) (lf 15772262603) (lf 15772262603)) (node (lf 15638257833) (lf 936852081955274764) (lf 15638257833) (lf 15638257833))) (node (node (lf 92919001391241) (lf 3359067) (lf 92919001391241) (lf 92919001391241)) (node (lf 133603213631667) (lf 109962706681928) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085556937) (lf 9297996782744185028662) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192058063) (lf 17181376568) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295408787) (lf 107214867136570) (lf 14295408787) (lf 14295408787)) (node (lf 173731159187514) (lf 138548666662936) (lf 173731159187514) (lf 173731159187514)) (node (lf 14564368585) (lf 9372081008709192351820) (lf 14564368585) (lf 14564368585)) (node (lf 2023667) (lf 8560145025396877279270) (lf 2023667) (lf 2023667))) (node (node (lf 1302559) (lf 109964250415176) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 7822284265248361283614) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 114358336749576) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445872510601273245884) (lf 1153052359644790852) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2483101701) (lf 3326257) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962452104) (lf 1080973869248479267) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939109294114947084) (lf 139650191573046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 130851414065166) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403045515) (lf 3211625) (lf 10403045515) (lf 10403045515)) (node (lf 105015777091735) (lf 1135007171320184886) (lf 105015777091735) (lf 105015777091735)) (node (lf 679955) (lf 7527136375461634375738) (lf 679955) (lf 679955)) (node (lf 62129856913457) (lf 127557308317776) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282159251) (lf 878301993096364056) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211743) (lf 7600977376260437671960) (lf 35738356211743) (lf 35738356211743)) (node (lf 614427) (lf 1044951121154342920) (lf 614427) (lf 614427)) (node (lf 16443580601) (lf 936852081955274800) (lf 16443580601) (lf 16443580601))) (node (node (lf 417827) (lf 13087752250) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 9372080983420424912926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 8560036922513145774088) (lf 1892515) (lf 1892515)) (lf 17249067261))) (node (node (node (lf 2617319431) (lf 3375425) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125925) (lf 1135023667417153620) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197523471) (lf 138551351017536) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057873101) (lf 11006246948) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731956871) (lf 3187075) (lf 9731956871) (lf 9731956871)) (node (lf 35737953443865) (lf 1008919575893114958) (lf 35737953443865) (lf 35737953443865)) (node (lf 729159) (lf 9372080998813587701818) (lf 729159) (lf 729159)) (node (lf 141303419347153) (lf 8560036937906308562980) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101715094446217) (lf 10940039198) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325111) (lf 837764099294576670) (lf 12819325111) (lf 12819325111)) (node (lf 2056347) (lf 1004393987374891044) (lf 2056347) (lf 2056347)) (node (lf 8523833459) (lf 140753058463792) (lf 8523833459) (lf 8523833459))) (node (node (lf 1368103) (lf 15033720928) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 7600923341861002149928) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 8707718961494147710984) (lf 16443580645) (lf 16443580645)) (lf 3227907))) (node (node (node (lf 40134926082057) (lf 3391821) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040583335) (lf 927825095786348568) (lf 16040583335) (lf 16040583335)) (node (lf 62127843434573) (lf 123159127523406) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167084) (lf 12348489776) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 114358941237384) (lf 107213658325027) (lf 114358941237384) (lf 114358941237384)) (node (lf 34638576115755) (lf 900814493675225112) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728663) (lf 8855446067257749012544) (lf 1728663) (lf 1728663)) (node (lf 1675403390463279188) (lf 8781505953182282924068) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1269907) (lf 11275624488) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 6863008537417445982238) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353229) (lf 950373883201585212) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347548) (lf 1153035866433257532) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 31338833174565) (lf 900827140072210486) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502109321) (lf 927841590339813430) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 12616957964) (lf 16577798375) (lf 16577798375)) (lf 3162383)))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 900827140743299136) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772246155) (lf 1008922876307046484) (lf 15772246155) (lf 15772246155)) (node (lf 15638241449) (lf 1062953972912341004) (lf 15638241449) (lf 15638241449))) (node (node (lf 6198790635083801870468) (lf 3318163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1089973376418857106) (lf 12483428410) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085556881) (lf 7822284278442500816950) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194319) (lf 127555966140476) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295408773) (lf 112163273441356) (lf 14295408773) (lf 14295408773)) (node (lf 12685107373) (lf 7379535382582227583000) (lf 12685107373) (lf 12685107373)) (node (lf 1843417) (lf 9372026966613175435342) (lf 1843417) (lf 1843417)) (node (lf 17114783987) (lf 1153022671085568042) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960982613777399822) (lf 113262785298510) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 55531042054213) (lf 9371810767442782191646) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564942040) (lf 738665108900970504) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 14093884496544365527102) (lf 8781713142954398154832) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 4630618117) (lf 4630618117)) (node (lf 1342130965958639626) (lf 1144024269602144328) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130306155323589) (lf 113262180548666) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 7231862345302922264590) (lf 16040943819) (lf 16040943819))) (node (node (lf 909820593553129611) (lf 3211631) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105015642742935) (lf 927843787484020794) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728659) (lf 9371810782835944980538) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 129757942218856) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6715326495144419672198) (lf 918841536568459288) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216705591) (lf 8855364980474223640600) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810643) (lf 1728560) (lf 1810643) (lf 1810643)) (node (lf 17248755897) (lf 1062953972912341040) (lf 17248755897) (lf 17248755897))) (node (node (lf 1466531) (lf 13087801408) (lf 1466531) (lf 1466531)) (node (lf 5302198343) (lf 105564391079976) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 846751500763267080) (lf 1990851) (lf 1990851)) (lf 17249067233))) (node (node (node (lf 10134560903) (lf 3522881) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674276) (lf 1135030264486920288) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929432590) (lf 116561655005256) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307900154029) (lf 127554355527716) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13892722831) (lf 3416479) (lf 13892722831) (lf 13892722831)) (node (lf 101717107875993) (lf 1144046256412147824) (lf 101717107875993) (lf 101717107875993)) (node (lf 974931) (lf 9371846814931498893376) (lf 974931) (lf 974931)) (node (lf 1153054011731804368) (lf 846766893926055972) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 972861642219094152) (lf 878301993499017246) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114325179) (lf 1144008873956327454) (lf 17114325179) (lf 17114325179)) (node (lf 6510321741) (lf 1044957720103157796) (lf 6510321741) (lf 6510321741)) (node (lf 16980599027) (lf 140753863868464) (lf 16980599027) (lf 16980599027))) (node (node (lf 11342766215) (lf 16107462768) (lf 11342766215) (lf 11342766215)) (node (lf 99135754527527676485877828) (lf 12483657786) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 1153035862943596552) (lf 15906676933) (lf 15906676933)) (lf 3293443))) (node (node (node (lf 84122371432583) (lf 3440975) (lf 84122371432583) (lf 84122371432583)) (node (lf 130854635782310) (lf 819742003264143390) (lf 130854635782310) (lf 130854635782310)) (node (lf 53331750395977) (lf 123159530176596) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 13959299120) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 107212585435160) (lf 1204243) (lf 1204243)) (node (lf 105016045559987) (lf 1008900884732313624) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023623) (lf 9372081002112122585152) (lf 2023623) (lf 2023623)) (node (lf 139104664576213) (lf 828753594659766310) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671579275) (lf 900827139132686376) (lf 10671579275) (lf 10671579275)) (node (lf 141300197744825) (lf 9371765731446508404766) (lf 141300197744825) (lf 141300197744825)) (node (lf 778319) (lf 1044957721847988286) (lf 778319) (lf 778319)) (node (lf 14020088509751603462204) (lf 1153052359107919932) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 26940786663433) (lf 1135014320695902262) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035209) (lf 927843789363068986) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 747687700647411724) (lf 16040911015) (lf 16040911015)) (lf 3375385)))) (node (node (node (node (lf 1204363) (lf 3309863) (lf 1204363) (lf 1204363)) (node (lf 101716168319113) (lf 1080971125838446656) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162629) (lf 105565330604086) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638012073) (lf 140751447654412) (lf 15638012073) (lf 15638012073))) (node (node (lf 7379454317793767399558) (lf 3473761) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 93696104730989123407855654) (lf 13825605710) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132505178546321) (lf 9298059833138968330294) (lf 132505178546321) (lf 132505178546321)) (node (lf 16040911055) (lf 114361960628286) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691192343) (lf 139651064135806) (lf 3691192343) (lf 3691192343)) (node (lf 139101174472877) (lf 7600923333064909127704) (lf 139101174472877) (lf 139101174472877)) (node (lf 1777817) (lf 9372081019704308629600) (lf 1777817) (lf 1777817)) (node (lf 16577781943) (lf 1153035865225297962) (lf 16577781943) (lf 16577781943))) (node (node (lf 999886538786652302) (lf 139651064365182) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115941660810297348) (lf 8265060166213724373022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 7231862342004387381256) (lf 1892581) (lf 1892581)) (node (lf 141304358985967) (lf 1153055658985029712) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11074084997) (lf 3506487) (lf 11074084997) (lf 11074084997)) (node (lf 15772000427) (lf 1135019269370642508) (lf 15772000427) (lf 15772000427)) (node (lf 1062963875027697860) (lf 138550948364346) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727060930667) (lf 936826793187737614) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 1144016569598197818) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 9298077849736501100602) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488242360368) (lf 17181802604) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10330573011789929414664) (lf 1080971123154092056) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575611) (lf 9298239960631389061144) (lf 12953575611) (lf 12953575611)) (node (lf 1827019) (lf 14966816828) (lf 1827019) (lf 1827019)) (node (lf 1153056760913395896) (lf 1062957271447273520) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1315106069256880132) (lf 13690830883) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893181639) (lf 116559507521576) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 1044909887320358920) (lf 7315726437) (lf 7315726437)) (lf 17249050817))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (node (lf 129754989961380) (lf 1144046257687216240) (lf 129754989961380) (lf 129754989961380)) (node (lf 8781650092566125297862) (lf 139651399532616) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091597) (lf 101166210285606) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671480967) (lf 3383707) (lf 10671480967) (lf 10671480967)) (node (lf 12953526441) (lf 7084261376612771282968) (lf 12953526441) (lf 12953526441)) (node (lf 581655) (lf 9371864829330008408128) (lf 581655) (lf 581655)) (node (lf 16443662515) (lf 1071946878650023972) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850651272) (lf 900827138461597726) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114325151) (lf 109961766567966) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 122607894986800) (lf 8389369933) (lf 8389369933)) (node (lf 17114816747) (lf 1153029269094957112) (lf 17114816747) (lf 17114816747))) (node (node (lf 127004935774343) (lf 16913031292) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595147973) (lf 13825835086) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 1153051256106614792) (lf 15369543845) (lf 15369543845)) (lf 3178761))) (node (node (node (lf 110511187370119) (lf 3391829) (lf 110511187370119) (lf 110511187370119)) (node (lf 62126769446953) (lf 1134993977180651550) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858317001) (lf 131956428636256) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574799) (lf 2097200) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013723795) (lf 13087637648) (lf 12013723795) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 102264782405656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777753) (lf 9298113886230101524552) (lf 1777753) (lf 1777753)) (node (lf 139104664461525) (lf 1044926379994775590) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12684845205) (lf 1409059) (lf 12684845205) (lf 12684845205)) (node (lf 140750441922744) (lf 7600896314765679738910) (lf 140750441922744) (lf 140750441922744)) (node (lf 1827023) (lf 140753326932051) (lf 1827023) (lf 1827023)) (node (lf 139105067180221) (lf 9003056047545201262654) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 57727112241161) (lf 918836583665713187) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 927851485944463432) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 846767993437601804) (lf 1908841) (lf 1908841)) (lf 3522841))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 90119) (lf 90119)) (node (lf 57728185999397) (lf 954865381221621818) (lf 57728185999397) (lf 57728185999397)) (node (lf 7181279307) (lf 954875282731991116) (lf 7181279307) (lf 7181279307)) (node (lf 16175145191) (lf 17180262412) (lf 16175145191) (lf 16175145191))) (node (node (lf 92919001325701) (lf 3359063) (lf 92919001325701) (lf 92919001325701)) (node (lf 11289920813158002606098) (lf 1409168) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858284177) (lf 139654889193596) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192090831) (lf 104465953177656) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1243039678052057092) (lf 107214598701110) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9224227823600260169882) (lf 116558433779736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288921) (lf 9298167931624653324364) (lf 6510288921) (lf 6510288921)) (node (lf 8523800679) (lf 8781478932684030279718) (lf 8523800679) (lf 8523800679))) (node (node (lf 14765490330) (lf 107214598930486) (lf 14765490330) (lf 14765490330)) (node (lf 614467) (lf 7379562407478526738462) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 6051171642093026263048) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445872513900345000124) (lf 8707908145663846449220) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7158066364012550996100) (lf 3326251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279962468516) (lf 927851487487967304) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344827939109294114947140) (lf 123157516910646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960491) (lf 90169483231246) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 3195235) (lf 2885804043) (lf 2885804043)) (node (lf 101717107957927) (lf 17046831230) (lf 101717107957927) (lf 101717107957927)) (node (lf 8855446076609906933904) (lf 9298167919530025418806) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946257) (lf 114362363281476) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893319) (lf 10200834072) (lf 10268893319) (lf 10268893319)) (node (lf 35738356244535) (lf 9371810764144247308312) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007699) (lf 122604673695752) (lf 1007699) (lf 1007699)) (node (lf 17248985321) (lf 1044936275599491120) (lf 17248985321) (lf 17248985321))) (node (node (lf 303139) (lf 12482723875) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 9298167906335885885470) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 6789149491433807593480) (lf 1925351) (lf 1925351)) (node (lf 9445881521099197104318) (lf 1153052362329145452) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 882795696851320965) (lf 3178813) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 15772115115) (lf 1135020368882270286) (lf 15772115115) (lf 15772115115)) (node (lf 44535523106831) (lf 116561118134336) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429788193594314408036) (lf 1153051256911921172) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956875) (lf 3342709) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558569) (lf 927853683088670796) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406036) (lf 9298167921729048674362) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363537) (lf 6936723459416915230756) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84122774184073) (lf 94568940027934) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575583) (lf 9297915704756752678942) (lf 12953575583) (lf 12953575583)) (node (lf 1728667) (lf 14966980688) (lf 1728667) (lf 1728667)) (node (lf 8523849851) (lf 140751447654448) (lf 8523849851) (lf 8523849851))) (node (node (lf 8412490009117514285188) (lf 14228414548) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503777927) (lf 7084387486198430908456) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 1153022668803866632) (lf 7852564549) (lf 7852564549)) (lf 9482770506746634698944))) (node (node (node (lf 1122313) (lf 3490121) (lf 1122313) (lf 1122313)) (node (lf 16040583339) (lf 837753103238774808) (lf 16040583339) (lf 16040583339)) (node (lf 1712209) (lf 138552156323916) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 104465013653546) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114908697059465) (lf 3539327) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638710399027) (lf 11543969816) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777815) (lf 8265096213702441074752) (lf 1777815) (lf 1777815)) (node (lf 68727329415253) (lf 8781478931584518651940) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3959644179) (lf 1134996726899245086) (lf 3959644179) (lf 3959644179)) (node (lf 35738356228145) (lf 131951999451166) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832804045) (lf 17181696048) (lf 14832804045) (lf 14832804045)) (node (lf 2072701) (lf 1153029269363392572) (lf 2072701) (lf 2072701))) (node (node (lf 8486322021408760414342) (lf 878304194132918326) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035269) (lf 17047060606) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 846754799297871884) (lf 7449927719) (lf 7449927719)) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 1135014320964337722) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980235) (lf 1008919577772163150) (lf 13758980235) (lf 13758980235)) (node (lf 128108608430249) (lf 1071960072789655564) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110511187435657) (lf 3391835) (lf 110511187435657) (lf 110511187435657)) (node (lf 133602945163411) (lf 113261241565262) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178579145) (lf 9371783759039157452854) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 104466221613116) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268876933) (lf 107215269789760) (lf 10268876933) (lf 10268876933)) (node (lf 106115557187757) (lf 139648178307096) (lf 106115557187757) (lf 106115557187757)) (node (lf 1777877) (lf 8855392031758801862734) (lf 1777877) (lf 1777877)) (node (lf 2089207) (lf 1153025969352065062) (lf 2089207) (lf 2089207))) (node (node (lf 34636696870927) (lf 112161730093132) (lf 34636696870927) (lf 34636696870927)) (node (lf 1613893) (lf 8265006123018195828766) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 127552476479496) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2089087) (lf 8707908152260916215888) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 1080973869248479299) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 105565599039546) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 134149948997646) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3342697) (lf 11476787339) (lf 11476787339)) (node (lf 135802505339063) (lf 1144014370574942262) (lf 135802505339063) (lf 135802505339063)) (node (lf 1745107) (lf 7600923351756606799930) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 129756331606096) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546503) (lf 878304192119652376) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956087) (lf 8855355973274968883224) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007643) (lf 116011227922444) (lf 1007643) (lf 1007643)) (node (lf 16443449529) (lf 1044938474622779440) (lf 16443449529) (lf 16443449529))) (node (node (lf 1351843) (lf 12885426211) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 11544100904) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 8781397851398063046664) (lf 1990891) (lf 1990891)) (lf 141304359002353))) (node (node (node (lf 2617368583) (lf 3408193) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884139) (lf 1144030866671910996) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465414) (lf 139650862661696) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873069) (lf 104464611000356) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113809185431687) (lf 3219847) (lf 113809185431687) (lf 113809185431687)) (node (lf 1405154423445192728) (lf 1080977169931173966) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 974937) (lf 7600959383852160712768) (lf 974937) (lf 974937)) (node (lf 141303419314385) (lf 8781397866791225835556) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 119307280490633) (lf 10603749406) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015911309471) (lf 900814494077878302) (lf 105015911309471) (lf 105015911309471)) (node (lf 9224371956932425629850) (lf 122606552743972) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523833451) (lf 1071986461069115440) (lf 8523833451) (lf 8523833451))) (node (node (lf 10847144912192706764834) (lf 15033172035) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 44535120437257) (lf 9371810772940340330536) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 8781505937789120135176) (lf 15638241477) (lf 15638241477)) (lf 3252619))) (node (node (node (lf 9740205152082650513412) (lf 3457357) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040386703) (lf 1134990678645768216) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412361) (lf 131955220676686) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855504637150434525356) (lf 12616958000) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13959831694) (lf 107214597963811) (lf 13959831694) (lf 13959831694)) (node (lf 94905178124558541550665754) (lf 918828892184739864) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827015) (lf 9298167925027583557696) (lf 1827015) (lf 1827015)) (node (lf 1675407238955302996) (lf 1153025969217847332) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 1269899) (lf 878301994170105896) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702576) (lf 7084369466302363254814) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810637) (lf 1071972722408276028) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675347516) (lf 8781695117560772362300) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 22542605918217) (lf 918841538581725238) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 954863188104085558) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 13959299084) (lf 15638257863) (lf 15638257863)) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 918841539252813888) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634004080183119200394) (lf 1144030865128407124) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145161) (lf 1071961172301299724) (lf 16175145161) (lf 16175145161))) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1499191) (lf 12886081600) (lf 1499191) (lf 1499191)) (node (lf 132505178579089) (lf 9298023804341949300790) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718443) (lf 129754989428796) (lf 17114718443) (lf 17114718443))) (node (node (lf 954846693886673028) (lf 123158389719136) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139100906021037) (lf 9297996766251510611992) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272217) (lf 9298239993616737894484) (lf 15101272217) (lf 15101272217)) (node (lf 16577880247) (lf 7674692304856976687146) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960982613777367054) (lf 131954482970736) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 55531042086981) (lf 7822320294045380313118) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564909264) (lf 6789140484234552836104) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 14093884494345342271550) (lf 9003074071839315427408) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630683653) (lf 3326259) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 927853686511222860) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306960629957) (lf 116560715481146) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 8781388847497343172622) (lf 16040943787) (lf 16040943787))) (node (node (lf 147335430619140) (lf 3285391) (lf 147335430619140) (lf 147335430619140)) (node (lf 135802505322663) (lf 1008908580776837178) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 7822320309438543102010) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 130857453863016) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253401) (lf 927848735823216664) (lf 1253401) (lf 1253401)) (node (lf 69823216705567) (lf 9298086838244058185752) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810635) (lf 1826864) (lf 1810635) (lf 1810635)) (node (lf 15638143161) (lf 140750239547440) (lf 15638143161) (lf 15638143161))) (node (node (lf 1315073083908046852) (lf 13422362659) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 4899528711) (lf 109962437656616) (lf 4899528711) (lf 4899528711)) (node (lf 1990819) (lf 855758700152225800) (lf 1990819) (lf 1990819)) (lf 17249067201))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (node (lf 129753983303844) (lf 1144037463741677664) (lf 129753983303844) (lf 129753983303844)) (node (lf 131405666967751) (lf 123158724870216) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091621) (lf 130852890460196) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671480971) (lf 3441021) (lf 10671480971) (lf 10671480971)) (node (lf 12416639145) (lf 1144052853481914492) (lf 12416639145) (lf 12416639145)) (node (lf 679959) (lf 7600977398250670227520) (lf 679959) (lf 679959)) (node (lf 1153054011597586640) (lf 855774093315014692) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 972878684850667668) (lf 878304192522305566) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819292319) (lf 100066161770526) (lf 12819292319) (lf 12819292319)) (node (lf 8389402717) (lf 122606686961702) (lf 8389402717) (lf 8389402717)) (node (lf 16980599019) (lf 1153035865762168882) (lf 16980599019) (lf 16980599019))) (node (node (lf 15503532199) (lf 16107044931) (lf 15503532199) (lf 15503532199)) (node (lf 99135164195684672269221896) (lf 12886310976) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 8707908112678497615880) (lf 15906676901) (lf 15906676901)) (lf 3350935))) (node (node (node (lf 92918464454791) (lf 3457359) (lf 92918464454791) (lf 92918464454791)) (node (lf 130853293572238) (lf 837756401773658142) (lf 130853293572238) (lf 130853293572238)) (node (lf 62127843418185) (lf 131955623329876) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856929871) (lf 15570108464) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10134659219) (lf 107212988088350) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559979) (lf 1080958478770372632) (lf 105016045559979) (lf 105016045559979)) (node (lf 1630359) (lf 8855355999663247949896) (lf 1630359) (lf 1630359)) (node (lf 16980549861) (lf 846767993437683750) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550660251) (lf 918841537642201128) (lf 12550660251) (lf 12550660251)) (node (lf 106115624304824) (lf 7084387480700872769566) (lf 106115624304824) (lf 106115624304824)) (node (lf 1040479) (lf 1098994320306765886) (lf 1040479) (lf 1040479)) (node (lf 141304224768237) (lf 1153029269497610302) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 57727649128487) (lf 1144021519950659638) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 1080966176693944378) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 882795691481792524) (lf 16577781927) (lf 16577781927)) (lf 3408153)))) (node (node (node (node (lf 1335435) (lf 3326247) (lf 1335435) (lf 1335435)) (node (lf 128105521160357) (lf 1135014321366990912) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535388872717) (lf 109963377180726) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 140753058463756) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7379454317793767399556) (lf 3490145) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 93696104730989123407855638) (lf 14228258900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353681) (lf 8265060179407863906358) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718415) (lf 127556100358206) (lf 17114718415) (lf 17114718415))) (node (node (lf 2080563219) (lf 878288798956634136) (lf 2080563219) (lf 2080563219)) (node (lf 16980123837) (lf 7822284261949826400280) (lf 16980123837) (lf 16980123837)) (node (lf 761931) (lf 9372081028500401651824) (lf 761931) (lf 761931)) (node (lf 17249001717) (lf 1153049059365027882) (lf 17249001717) (lf 17249001717))) (node (node (lf 999903581552459926) (lf 12214255651) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747322053) (lf 9298077834343338311710) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 8560027915313891016712) (lf 1925349) (lf 1925349)) (node (lf 141304358985919) (lf 8781713156148537688168) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13221568645) (lf 3178809) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431499) (lf 1144026466477916236) (lf 102815948431499) (lf 102815948431499)) (node (lf 1062970472298815690) (lf 139650460008506) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68726792478797) (lf 1153029266276384782) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43432789794827) (lf 3506545) (lf 43432789794827) (lf 43432789794827)) (node (lf 9076626847213796245654) (lf 1135012668878323776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 9371864826031473524794) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312604388730732592) (lf 17181818990) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10330573028832560988180) (lf 1134996726496591896) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140200686117051) (lf 9372080980121890029592) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056415) (lf 14161526846) (lf 2056415) (lf 2056415)) (node (lf 1108019664322756792) (lf 140750642249776) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 95119098552453) (lf 13691543628) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 123156577386536) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 1071931485487235080) (lf 7047258181) (lf 7047258181)) (lf 141304224686273))) (node (node (node (lf 13355835527) (lf 3375433) (lf 13355835527) (lf 13355835527)) (node (lf 12819194023) (lf 1144052854756982908) (lf 12819194023) (lf 12819194023)) (node (lf 8191291231262545068174) (lf 113263388508236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091565) (lf 114360350015526) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113810124955783) (lf 3408255) (lf 113810124955783) (lf 113810124955783)) (node (lf 12953526425) (lf 7526983234382605828120) (lf 12953526425) (lf 12953526425)) (node (lf 974871) (lf 7822347334334842257472) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 140748494602276) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 918841536971112478) (lf 1269787) (lf 1269787)) (node (lf 9371810785588751548574) (lf 112160789856286) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15101305045) (lf 116011093688368) (lf 15101305045) (lf 15101305045)) (node (lf 17114816699) (lf 1153051259327840312) (lf 17114816699) (lf 17114816699))) (node (node (lf 12282290311) (lf 17046683683) (lf 12282290311) (lf 12282290311)) (node (lf 110514274869385) (lf 14228488276) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 1153052355618258952) (lf 1892455) (lf 1892455)) (lf 3211529))) (node (node (node (lf 110512261111943) (lf 3424597) (lf 110512261111943) (lf 110512261111943)) (node (lf 167130062790696) (lf 11275468840) (lf 167130062790696) (lf 167130062790696)) (node (lf 123709085573325) (lf 138553498501216) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438324303) (lf 103366038880306) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013756563) (lf 1179683) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 105563317338136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288981) (lf 9298239987019668127816) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980628) (lf 140748628820006) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14832607381) (lf 1409187) (lf 14832607381) (lf 14832607381)) (node (lf 140750441906360) (lf 7822257243650597011486) (lf 140750441906360) (lf 140750441906360)) (node (lf 2089183) (lf 140753462091886) (lf 2089183) (lf 2089183)) (node (lf 141304224719085) (lf 1153049060707205182) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31339370061861) (lf 918836583665786938) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262142083443769480) (lf 1008916279237279816) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129454243913) (lf 855775192826560524) (lf 62129454243913) (lf 62129454243913)) (lf 3359007))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 954870335869190202) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167996939) (lf 1008918478260535372) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404841) (lf 140749836845068) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 110511187370117) (lf 3424599) (lf 110511187370117) (lf 110511187370117)) (node (lf 11289920815357025861650) (lf 100067102031926) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085573265) (lf 7084387493895012302902) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194347) (lf 114361557975096) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268876947) (lf 102264245534755) (lf 10268876947) (lf 10268876947)) (node (lf 1548349) (lf 123155503644696) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 9298239989218691383372) (lf 5973286937) (lf 5973286937)) (node (lf 8523800631) (lf 1153022670817132582) (lf 8523800631) (lf 8523800631))) (node (node (lf 120958896783508) (lf 102266125443130) (lf 120958896783508) (lf 120958896783508)) (node (lf 1614019) (lf 7527136360068471586846) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 90169080578056) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445872513899808129212) (lf 1153049061109858372) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 872488965) (lf 3178801) (lf 872488965) (lf 872488965)) (node (lf 1044928033423917192) (lf 954873085252239432) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344237589254090412032012) (lf 131953610063926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7181262891) (lf 9529851918) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033287691) (lf 3309923) (lf 5033287691) (lf 5033287691)) (node (lf 135802102669491) (lf 837769595913191478) (lf 135802102669491) (lf 135802102669491)) (node (lf 696403) (lf 9372080996614564446262) (lf 696403) (lf 696403)) (node (lf 62129856946225) (lf 129755526299716) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12282175639) (lf 10939990040) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244511) (lf 7527172385566955733016) (lf 35738356244511) (lf 35738356244511)) (node (lf 679963) (lf 1004403881100640264) (lf 679963) (lf 679963)) (node (lf 17248985305) (lf 140749836845104) (lf 17248985305) (lf 17248985305))) (node (node (lf 319523) (lf 12483584058) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 9298239963929923944478) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 6936723444023752441864) (lf 1990887) (lf 1990887)) (node (lf 9445881518900173848766) (lf 1153055660864077932) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1105927) (lf 3195197) (lf 1105927) (lf 1105927)) (node (lf 8633913990596238000266) (lf 1008922877850550356) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 43435743043599) (lf 123158187999296) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429734148749317144652) (lf 1153052356423565332) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 113809185431691) (lf 3252619) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737953558553) (lf 1008918476381487180) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 9298239979323086733370) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347177) (lf 7010510435711887654948) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715094462613) (lf 107213927727134) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114341567) (lf 11544018974) (lf 17114341567) (lf 17114341567)) (node (lf 2056395) (lf 2097235) (lf 2056395) (lf 2056395)) (node (lf 8389615731) (lf 1062977062656868400) (lf 8389615731) (lf 8389615731))) (node (node (lf 1026913085091496068) (lf 14228676692) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486430125394151096454) (lf 7379535391378320605224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 1153024867827154952) (lf 6778560549) (lf 6778560549)) (lf 3162371))) (node (node (node (lf 40133852209159) (lf 3539273) (lf 40133852209159) (lf 40133852209159)) (node (lf 16040419471) (lf 900803498022076440) (lf 16040419471) (lf 16040419471)) (node (lf 44535523156041) (lf 139651667968076) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127393965) (lf 114360618450986) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731948680) (lf 107212584542232) (lf 9731948680) (lf 9731948680)) (node (lf 34638710399019) (lf 819749700382408728) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728711) (lf 9298113881832055013440) (lf 1728711) (lf 1728711)) (node (lf 68727329300565) (lf 1153022670682914852) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3959644171) (lf 1135014319085289502) (lf 3959644171) (lf 3959644171)) (node (lf 35738222010417) (lf 138549069316126) (lf 35738222010417) (lf 35738222010417)) (node (lf 16980353237) (lf 950363986925699122) (lf 16980353237) (lf 16980353237)) (node (lf 68727732084797) (lf 8560226102284798001212) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1384489) (lf 878307492667850806) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 837769597792239670) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 11006148620) (lf 6912794663) (lf 6912794663)) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 1335429) (lf 1335429)) (node (lf 57728185999369) (lf 1144016568389754938) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772278987) (lf 1080977171810222158) (lf 15772278987) (lf 15772278987)) (node (lf 16175145189) (lf 140750105313292) (lf 16175145189) (lf 16175145189))) (node (node (lf 110512261177481) (lf 3440987) (lf 110512261177481) (lf 110512261177481)) (node (lf 837769598262853778) (lf 131952939237488) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912724066449) (lf 7527136373262611120182) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735759) (lf 107764756545596) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295441557) (lf 109962102702152) (lf 14295441557) (lf 14295441557)) (node (lf 12953559227) (lf 7527091320773662916632) (lf 12953559227) (lf 12953559227)) (node (lf 14564368537) (lf 9298167932724164952142) (lf 14564368537) (lf 14564368537)) (node (lf 2023655) (lf 1153051258119880742) (lf 2023655) (lf 2023655))) (node (node (lf 10551960965571011592206) (lf 112163273670732) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412161093) (lf 8855301933377975222302) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191888) (lf 17180983304) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 14093884496544902529118) (lf 8781695128555888640080) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1409392645) (lf 3227955) (lf 1409392645) (lf 1409392645)) (node (lf 1342104577679573002) (lf 1080973874818842696) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 130305886871749) (lf 109963645616186) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 17181032462) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 3178861) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 900822189719748666) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728707) (lf 8855301948771138011194) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 130855843250256) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282224791) (lf 878307490654584856) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956063) (lf 9298077831044803428376) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608356753915930) (lf 122608297689100) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17248887001) (lf 1071960072789655600) (lf 17248887001) (lf 17248887001))) (node (node (lf 1368227) (lf 12886237248) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 100066832859176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 1153012773199069192) (lf 1925315) (lf 1925315)) (lf 141304359002305))) (node (node (node (lf 4765048839) (lf 3440961) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884133) (lf 1080987068958376032) (lf 130304812884133) (lf 130304812884133)) (node (lf 100948774286038799349235726) (lf 112163608428616) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639757) (lf 107763145932836) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671497359) (lf 3375485) (lf 10671497359) (lf 10671497359)) (node (lf 106115288719513) (lf 1080987065535823968) (lf 106115288719513) (lf 106115288719513)) (node (lf 729111) (lf 7822320312737077985344) (lf 729111) (lf 729111)) (node (lf 1153054011731837160) (lf 1153012775078117412) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 119309428007061) (lf 13087522846) (lf 119309428007061) (lf 119309428007061)) (node (lf 140200551866551) (lf 927836091842150430) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810525) (lf 1004403882979688484) (lf 1810525) (lf 1810525)) (node (lf 8523833403) (lf 140753326932016) (lf 8523833403) (lf 8523833403))) (node (node (lf 10847144904496058220550) (lf 15033983072) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259970569) (lf 9372080988917983051816) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 1153025967338799112) (lf 15638241445) (lf 15638241445)) (lf 3260675))) (node (node (node (lf 9740205152083657170950) (lf 3359055) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16040583311) (lf 1143997877900525592) (lf 16040583311) (lf 16040583311)) (node (lf 62127843434569) (lf 138552290541646) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368015970476) (lf 12751192112) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 114358941237384) (lf 107214866432035) (lf 114358941237384) (lf 114358941237384)) (node (lf 94905178124558541550600218) (lf 927836091439497240) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023647) (lf 9298239982621621616704) (lf 2023647) (lf 2023647)) (node (lf 16980549875) (lf 8781532974780047196196) (lf 16980549875) (lf 16980549875))) (node (node (lf 1532059) (lf 878304193193394216) (lf 1532059) (lf 1532059)) (node (lf 1441187619047669808) (lf 7527091324072197799966) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2072797) (lf 950367286265937982) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675216444) (lf 1153049060572987452) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 57727112241189) (lf 954870335600754742) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668971721) (lf 1144014372453990454) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 15972810764) (lf 15638257831) (lf 15638257831)) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (node (lf 101716168335497) (lf 954870336271843392) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 1144046258291196016) (lf 1679437) (lf 1679437)) (node (lf 16175145129) (lf 140750239547404) (lf 16175145129) (lf 16175145129))) (node (node (lf 7379454313395251101828) (lf 3408225) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 34638441930791) (lf 13422952520) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353737) (lf 9371810780636921724982) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040943823) (lf 130854501072956) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237015) (lf 131954482741360) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 7379562404179991855128) (lf 16980091067) (lf 16980091067)) (node (lf 1777865) (lf 9372026969911710318676) (lf 1777865) (lf 1777865)) (node (lf 17114783975) (lf 8781505956480817807402) (lf 17114783975) (lf 17114783975))) (node (node (lf 86441664369572064459407374) (lf 138551552737404) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412128261) (lf 8855337962174994251806) (lf 46734412128261) (lf 46734412128261)) (node (lf 843877) (lf 6936714436824497684488) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 1153051260938453072) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 4630814725) (lf 4630814725)) (node (lf 12550774955) (lf 954875284275494988) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132676) (lf 123157785346106) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 6936723447322287325198) (lf 15772246187) (lf 15772246187))) (node (node (lf 147339658502154) (lf 3375473) (lf 147339658502154) (lf 147339658502154)) (node (lf 7010591510958326464662) (lf 1080966174814896186) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 8855337977568157040698) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 17181769832) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 31337759285257) (lf 954870333587488792) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216672799) (lf 9298113859841822457880) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056413) (lf 12617146428) (lf 2056413) (lf 2056413)) (node (lf 1153056760913527000) (lf 936856480001851440) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1315106069458231330) (lf 13423108168) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 6912860231) (lf 112161460944936) (lf 6912860231) (lf 6912860231)) (node (lf 1597603) (lf 882780298319101960) (lf 1597603) (lf 1597603)) (lf 17249050865))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (node (lf 129754989961386) (lf 1135039058432458864) (lf 129754989961386) (lf 129754989961386)) (node (lf 114912858267791) (lf 131954818023496) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823949) (lf 17181212708) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113810124955787) (lf 3506557) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416639129) (lf 774706007527112728) (lf 12416639129) (lf 12416639129)) (node (lf 778263) (lf 8265060184905422045248) (lf 778263) (lf 778263)) (node (lf 7852679219) (lf 936838887815643172) (lf 7852679219) (lf 7852679219))) (node (node (lf 7969822186296669536392) (lf 864780749256523806) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114325175) (lf 102265185058846) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 1004403883113906214) (lf 6241820749) (lf 6241820749)) (node (lf 16980598971) (lf 7674692312553558081592) (lf 16980598971) (lf 16980598971))) (node (node (lf 100616656707719) (lf 16107724912) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485877768) (lf 13423181896) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 1153049057083326472) (lf 16443547845) (lf 16443547845)) (lf 3514795))) (node (node (node (lf 110510650499207) (lf 3490127) (lf 110510650499207) (lf 110510650499207)) (node (lf 130854635782286) (lf 900806796556959774) (lf 130854635782286) (lf 130854635782286)) (node (lf 62128917192781) (lf 138552693194836) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574823) (lf 15838576688) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403094675) (lf 107213659177000) (lf 10403094675) (lf 10403094675)) (node (lf 138001528627387) (lf 1144008873553674264) (lf 138001528627387) (lf 138001528627387)) (node (lf 2023575) (lf 7822347338732888768584) (lf 2023575) (lf 2023575)) (node (lf 16980549845) (lf 855775192826642470) (lf 16980549845) (lf 16980549845))) (node (node (lf 12550627475) (lf 954870334661230632) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231151800) (lf 7379535385880762466334) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778271) (lf 140752455336016) (lf 778271) (lf 778271)) (node (lf 141304224768189) (lf 8707908142365311565886) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 31338833174537) (lf 878307492936286266) (lf 31338833174537) (lf 31338833174537)) (node (lf 7969930299079227113608) (lf 1144016571477246010) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 1044925280483049484) (lf 15503777959) (lf 15503777959)) (lf 3424537)))) (node (node (node (node (lf 1597579) (lf 3162411) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 1144019869408149568) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 112162400469046) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 140753326931980) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407757334) (lf 15033565280) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8855446076609906966728) (lf 9298077847537477845046) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9372026984762366017742) (lf 129755123646526) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3691241495) (lf 878294296514854936) (lf 3691241495) (lf 3691241495)) (node (lf 16980091053) (lf 8265006119719660945432) (lf 16980091053) (lf 16980091053)) (node (lf 1007709) (lf 950349690455752712) (lf 1007709) (lf 1007709)) (node (lf 16577896633) (lf 1153052357899960362) (lf 16577896633) (lf 16577896633))) (node (node (lf 999903581552459918) (lf 12215148598) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 112713432342661) (lf 9371864810638310735902) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 8781388844198808289288) (lf 1990885) (lf 1990885)) (node (lf 141304358887615) (lf 1153051262549065832) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 11074183301) (lf 11074183301)) (node (lf 129205167038635) (lf 1144026468625399884) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062970472097464516) (lf 109964048269376) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930637) (lf 17181081620) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43432789794823) (lf 3178869) (lf 43432789794823) (lf 43432789794823)) (node (lf 9076653869361651826838) (lf 918844284810657864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 9298086856935755857978) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 17181868148) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84628054252196339615170568) (lf 1135014318682636312) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953575607) (lf 92369580261406) (lf 12953575607) (lf 12953575607)) (node (lf 1826971) (lf 14966833214) (lf 1826971) (lf 1826971)) (node (lf 1153056760108089528) (lf 1044949469739221040) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 125905692598437) (lf 13691805772) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 131952670539816) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 140746615554056) (lf 7047258149) (lf 7047258149)) (lf 17248952545))) (node (node (node (lf 11208417415) (lf 3408201) (lf 11208417415) (lf 11208417415)) (node (lf 11476983951) (lf 1144052856904466556) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125297806) (lf 116561923440716) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057627309) (lf 17181229094) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13892706439) (lf 3441023) (lf 13892706439) (lf 13892706439)) (node (lf 12416524441) (lf 9297870665461944008728) (lf 12416524441) (lf 12416524441)) (node (lf 103367511432038938879508502) (lf 8265069192104676802624) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315699) (lf 7010591500505180471332) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080595987) (lf 954870333990141982) (lf 2080595987) (lf 2080595987)) (node (lf 1581121) (lf 113260301500446) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 116011227922480) (lf 15101305037) (lf 15101305037)) (node (lf 16846315707) (lf 8560145037491505184828) (lf 16846315707) (lf 16846315707))) (node (node (lf 15503646887) (lf 17046986878) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035271) (lf 15033794656) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 1153055654153191432) (lf 7449944167) (lf 7449944167)) (lf 3227913))) (node (node (node (lf 84122371432581) (lf 3473749) (lf 84122371432581) (lf 84122371432581)) (node (lf 1369155863667154984) (lf 918826692624613416) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 114912858316945) (lf 139653010145376) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826438291535) (lf 104465550524466) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1220629) (lf 1335440) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 109961363914776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973385289) (lf 9372026963314640552008) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 7010591501604692099110) (lf 2023543) (lf 2023543))) (node (node (lf 12617728148) (lf 1409091) (lf 12617728148) (lf 12617728148)) (node (lf 1597507) (lf 8855274911780210950174) (lf 1597507) (lf 1597507)) (node (lf 1826975) (lf 738665108095467528) (lf 1826975) (lf 1826975)) (node (lf 139104127525053) (lf 1153051259730493502) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 26940786647049) (lf 918841538850160698) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443753096) (lf 1080973873275338824) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129453998121) (lf 103358119936012) (lf 62129453998121) (lf 62129453998121)) (lf 3408159))))))
set_option maxRecDepth 524288 in
private def p30675 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43447d744c58ace131223dc0d308f51ff6425885111b6227c3fe889d213a0642836d06d023222840c8880790aa201a873c71106960aea872c55f09261642871c0e502b143862a58784a1bf0a7441cc8c91071437609e90db9132436646487f6a1af1c3c38585b8a1ab158c85f50d386d61d3c0b1884b2097236c82550d185fa3eda867c56f0eae0c5c3c2503ba0760642841d08306d5234646988d10ee14336425885111b6227c3fe889d032214842c45069865a41a483b5037a06e2362818c57f06a240c2865c11b0662431a864c57d06923ec2847d08f0ff9431e282857102c63ef40c850c58eb61d642dc50c389621d643704805900a420c1b650c1895a159426250bf895a131285ec56d030d42ee1ce84c0a17315b423f8409087142de2aa857110962254467836d0b161acc3b850b59d0a0d9c73750b3880210fa858c12f1f6142be07f813ca15b12b426050ab913e2272854c56f0f01429e2b590258c521afc81250a581f20a3a7decfbd0279428e08c905a813b15f41ad86910f4d026e04d8009013942863ae87510641427e2b08784a08b183c82248c18bd21724460509d899e162284dc6f10df2426634a86990b71425e34887a0a1271ec4386857d0dde1bd43a89092a12b1d24184876ea1271e8434186890b71424628d8154a11b15d4846508f91b62252825c57520950d062bf8341025e0672846c589112a236c825c7fd11b2412a845c07300fe3f32821c51b208541462ba90509fb704b47ed508982e6030c0cd50879f660dac842c89d2107227c42850818a2e185439f50598af2144c82c507f8e8a3ecc7db907d912a41ee46d88d8a0f315ac32d8786a0ef15d4383832d0f2141d644a8fb2a0e70de43948374a0e3043c0c14fb78aea1c1c19b8790869b0d340978fb6a0df1854369506d8a0a1622835c79120d3236446d884b06d5419e197857720a31554819905111a2133446988970b114196383832d20a1418e0868107004940f62bc903ca0c315e42b18592a0bf21dc3b7505d91a6234282dc577064e058c0c850598ac61f0c2c9505787b221ee43d905591a6217a43ec8c910f9414e25384fd097a3f247d950518aea1d148198791209f234446988dca09b21ec46987f4a097064426e8790a0930d4c3d1433d8eba1c342be87b5067a1e8a81ec5132079411e091815490ef21dc46850458e1a15f430285b90eb61a0c3d05043824e0552820c6ef0dea16e281fc89f100940f62b087b90b2540ee1b590398ffa40de46d884aa06b049c38c82baa0671d143b7503182463eda209c4130a9919c62bc8670a05f143439d41b9806e06e2816c50b0ad2130a815c565073a130a409c06d1026232c3ed45f58bee17d427c50298eba409e38c87a2916306bc2fb88b081fb16b42d880fd052540962e4866ca00b06cc802502380b213e2810c711203f145c30d873ca03b045480dc5690309216e449885aa033400c40441bb834a06ea80bc3bd07f94056616833516b1177e35185dea0270efc012439b870212dc1cd41b7834a06da808c327064a2d52807c0a10169403628584f89f9f172c30e48c587d21872460c6bf0c3922c603081e48fab01047e747418faa231239cc73909c61d020bbc17902ee00923f2c8cd0fc91f1e3e380068f931f24003482f8baa19aa411c8c1118e22c221ac435085e15323fdc1410fb31f643fd478b8a8e10f2322c82f118e208a2efc6210bbe19120e3c1ad038d19163228599115e232c45141c78b9e071a3c1c7830a6e1e2a805c5d5118706b40e343af870e0eba45ac06109f1216645a88c28fa321643e888c30dd540262ec81c3835a070a803c7e30169401607c8feaa007232c4094825835a010c2ed81c6902f22bc32347cd8f9a205a118c2310c462094454c5990faa22a2118c62304614006334862b0c5a15327ffc17d0a99078e2dc802503c616e4012871b1ffb04c415f4ffb814608ba7fcc8151043233441048318fa220c20e4c1ad039120b641688cb10793fde40f87e29feb0e1c02185db07553fce1c380430bb60eb20e6c1a70399207e465881e8883139415f443b888214d421d4ff19f9a061a3f4c8930fd13fbe2858fed8ad2131242bc7e7118e215a7f5c6db052507060d681c0901b231c4064fe98c6e02c412346718aba14242c8466f8cde16743384fe791b61ff27f2c1b302d605bc1494fe3809617840e74fe182da3f7e058854c90c722ec4314fdd8af2144424c85909fb703247e14fd98af212b428484f89b3b07d40f48d9c9faf15e428987bf0b253f0e0b4819a9a5f15ec7e143e987d20f6c27c4d2d9a5a34bc27c4fd58c621a7a7e9c3031fa31d843af85b887ff05cc01243f987fe13841fc4fcf870e12fc2eb83ae8c6706b42ed81c88c6318cc318854c9f9b05ac0b680249f9714640ac4fc9912e3f1e469887a90ef234c44b47d78fae21da26bc4dd09ae1e4223dc57b0776102423d845c9f8b1d5c11b831506013f0e1dd84609f83368c6d881f91b753efe2b7831f03113ef63fe88db0fe53eee16b851b02b119863c882fd900a227c471415b8c6e15320a8c15b09ca054217dc2fd0a960bea327c64f0cc216e27dcc6510cc616e27dbc17503393ed61958fae9f6715c427e85510b113ec60b4819c9f5f047c0c84fad8a0a16127d5c0f9052137d60d281b89b0337d4018802b1b0137d66fa80271b35) (ReplayFast.packedGroup 6 0x11328bac04107554596204845ca1eb074415b50eb8cf61132866c7cb0fcd42ce388873ca0a700a4080806d0f921f72822c3bb07e90b2616491749ff700e401e84c29fc704c46cec05709f1236e2ae858e91a704ac01248cd88d618fc212844d10de21a2465c76522c923262b990b2918f0b5c87a43d98a360f6245dc57322f9130625684c0846306a411848ad8ae243323fec5710ff9229e3d89044914b154482948a38af643aa0dcc5c70371227e0f98d9c912707ec7f1489183523fea0c9c577032516362b8858c850b06ac142428783560a1a0e7c1a7039d08ce0d48232845f06a41174235835208d21ccc3810731113e2b9844e897b129c25e44b9894e12e22c5c5710b151e462ba8790832f15dc0cb418f8aee063a0cac57703291e4e2ba87928f1f15d43c747978aea1e5a229c57308a511362b9844c88a315cc22841b5834a06d2445c89f11151f3e44f87ce90cb227c43247cb918e1f2a3efc8c70fbd2236466888c8f9323343e44847919a211a405c8cd101521b645d886c89bf232426f488791a6221a435c8d310d5222646d8888907f236c41f4849909222b23f0c8930fc1166646585988f8f232c3e347eb91961faa2ccc8a30b31223e4538598911b22942cc452f911e14ba445c8910a5d2226445852e910f223429744df910e137a3e7c88909bd001e3e780068f971f2c00351158e9e058c88a45858ae216128c7c11f032315dc0c8518d8a0a161e2b88586a177142c2b290baa2c305a4091819c8f2b15d43ca4fb58aee3ed2872c57921c9450628d9140a0870b5c82150a583664292816c4ad2059408616a90209fb715fc7ed4fc38afe3f0a7f5c1b31fd50e9e1c383a6875b0e1c1d646e189621b820e2c1ad038907960d781e48b2715e42c945918af216422c7c5790b1d131e25684c6898712b42614415871610521d4c38707510eae1c383aa88bb15ec22e45958af216521e3c389078d091e0d8824688bf15ec22f445b8af6116a230c57b08c1118e2bd84628f5315f43d447a18afa1e823d2c57d0f490a4e0d98292852306cc148428f83660a3a7d5c1b31f553eee0938fba834315fc0d0419b8afe066a0cec57f03391e8e2be87a28f4f15f43d351178a224582861c751222d1c4e38990c29fd306c47f4518b804a418c0908152a31300f421c51878a2e185439e41a38afe068a8c2c50d0dee1cea877c57f21dd3ec62bf8fb0a3070ef427c5181871e0f528bfc56d030145f60c7852b089d45ee2018424a2f300e404c9177802a04528bac11b1f5b14142b8814121b63eb28b9c50522e23eca88ed151223a0eaa8b8c7fb1141431e08c90c6a2df145c3db916d8c2a1cda8b5c0cf02ea0d440cfc57f033d42c62be8359216145a62b481130301459e2bd83bb09f145963c687450f8a1dbc30a86e30e790f660aa815109ee019439e85fb07b141262be870d209142262bf908887c70f8c27c5163825e0aea8b0c5790abe122c2c848819102235a248c5790921415682a886aa2bf173c30e515d8e1a1ec48adc57d20931d7482440c98186032401245898ae216228acc577023206428abc46d227d455681b836ea2a7212c1b651518eaa1d4c2dc514f8a72152c3c44861919221828a6d0db0271452e28381408fef1fdc464884f06d52a2e0358a8aa2931eb43a89096980f119c60351258ea20d6c89248d991b615d446c8790a12f15f484b51478f6e1d442be870d212d45163a7857506661c1c3c8508da11a450e26784cd0cc1450638882d70e7d42ce35b844d0c7242ca813c57f06b2409a25dc4a70975130626090bb074219b2886c577221944fe1d983d6a27b03fc262c50d0989429e8538782a2770b1413d836ea2731bdc5ee51378e1a1cea89ac38f07a540a62be87ab20511f4e00388930fa544b63ab912ca0db15dc83651338b9216e2898c119027944be24d80eea25b0d4c8924faf8aee0cdc7d748638afa40a23fcc8630ff1220644f8880a2570b2c572486f91b621ba0a1c5e90d3d04e60a184cf027144a638687ab2126449e39b90c3208944962be9124898b12b426250bb895a42ea815c4ad205544963d686910f4922e645d88b8a2471394890c4f70e75447e2b5911d8cb61e0288dc70f0c0a1cda88cc1ed1b61445e2be87ab0e1a1e8a77bcea306c63a62262c6f709893b566da8ef703da3b527e0c84b06dd083e77d820f1f8140ee2bb903aa0730c9c08c836b2072416a88ac3350cc315d4330506b8aea41aa889c3e109f143de2b885550e8a43da15cc67b1d2d0ade15b84f7057119863308190a223043c093850f02a90d362bf834ca21f0c241b55029869e40a2886c191221740e41b75109811a3f2a883cfcd0301441603f80730049440e3de837c9fdf12b47f7484191a62102880c4a7071e12e241bc8db106d41c62b49070a1ff1a5438b508ba1160542442c8db110a137a38bc7130e2e16e287ec6290ba219b27f6c4ad1fd9420e2968fb690ab15e424b85110b1d214e42a8852913b22741849082a1f7238443ac8bb10e943e62b6865b092a10f284ec577066e427287bc79120fa162287ac711024e3eec82184f907e6043402b8096a1e715e4877434182d20d022c2c50308f21612878c03900e63f340c250ef825e0d547d850ed81aa0092875c48908c143a6388873aa1a31d147db44918abe12442c746498c921d543c0509d8e8a)) (q (ReplayFast.packedGroup 6 0x3ec40b4819f022604b4876534b8a6e14e4180534983aa17e29a3c4a52056128a9a2c4f5025a11749a1c411004940ae285902a831315a40898188a68301d499fc0cb01cd4cf60b4818481934c6c064501b83a609c21ffcfcd20350326064931b0342067c09683fea6771c5c3d35339818a032c01253378ad24cd60b48180a66705b40b59331810201d4012417f82fe14e40c4532f8e921dba996c48f01e143fe86287a58f4643fc3d2532b8a0a1622994c0d101d94c9e23888d8a64b1d3c46c5291a522463a991c3c3019a117280cc5bf1bea40640e752ef811e4bba990c70721ed4c7e383829ca63b126c078531b82523ec298cc45909454c5e234931588061142989c23705f54c462a387a4a37f04b48df50eb88ea100c1d990eaa61f033c0cf530d86760de2985c345019e06820cec5390a6e0d240ce930986921e8a983c6910d9d4b1618692c4a60b18fc3a48770a60703840cf530180ca0fda97fc38f1d514bf60b584150a994bee1a387a6a5f305ac0c152f782de0c3c0c1488b9116235a7dec11f1f7a463a97ac24704ce4bce3ad87a8a5e320343f352ef8c32126c1fc52ed8cba096a970d2ed25c230aa976d2eb187a0cc45b452eb86660cdc5ab52e1a5c23062974c0f5026545de0049176a5cf00fc2ec81c8a5cb002c00d8114a5c70cd486352e1866a2d52129c65d04a54b7e07380bb032d4b7608c8fbd22b14b6e02083aea36b0ecc8da43ef8a3e16221efc3ef07be13e22f6c5ed0bd613e296cc55109794b5e23a9056a5ab099423152d390d610aa968d23f18cd4b3e38388d991b2161a966c11b02794b2e07c8114a593129c1d99268a58f0e3c25d4881910240ca36ec6dd1f554b1619d92c3846e0c02960c23704a14afe11b8302a57b08fc2dc52bb879e3aa286fc70721be237a410c82110514ae6195811f115a0daa93bc48f01d540b60b7927687470e8c089902ca56f207c11948d991b22252847d08f25294ad62b5865b086d2a2e5458baca567145c30a83f4a34302ec8d052b1a0ba1ffa957c00b012943a616890e890db13fc43652ad815a0092417c62f105d4aae7d992a9a1062252953cfab030d4a9601e83aea5470e2c2a652a18d221e9a94fd27d17cd4a761879296a5371f04840529981fe061a94bc33b06ed4a562a88586a5271a3c22d5291a11e3eca947c34721854a3629b854b030d4a2e2f490c4a51313dc0d1428983a23ff415b828900494a1e3d187a710b61cfc3ad87590bd2172c2dc52859f660cc4941c163112a3f9c8c75281867a2f9293fc83b107240fc46f8faea4fb058c19a874f211949ee0e882248f5f1ebc3a8856f063a1e1293cc6290b71216e3da91368733223c42d8398a4ef1d7417f5275848a0c02905c1632415304e19f837695e707fc7934af195e62bc42828c1295e7140427e8af2a4e718fc5ec52718c2e1ce2937c5d3075549b61e384f8a34f047c8d3526b8e922222934c11f21a2499e38384df11bd4996206843ea4c742ac2c452618cb619541d5525f8eba1ea292ec0ff02ad496e0938158a4b30eec22d464f8c9e45443c0525780f249560928152a4a7235c928d0ab0b15488e03c81252445493e0468150a49b100c444524b8e161b82924c65b092a1b52923c4f702a949162a4843ca4870ecc8be52418a36185c16f873ea47f154427e8473071e470291ec56d2172102491dc3ad0ba610f291cc0d501b6009240bc599102d48de34988a2a46b0b7c919c08b02a148c609190891fb6418a917c7ab0ea248b638687a0a34b15bc8d2522b81160562914c28b0dc1489e38391bca44b184c2dc52238a360b7c0ab52218bb60eba90fc4f702b1487643a889aa437048c0ac521988d245f290bc33102c6463a8c5c1252315485634c86952081484e314866ca42313cc231520f8a8e1e22906c87511c21e5282bc38f0aae415c25d520b866a4562904c57502361c1c3e788e30f1d481e349845aa40b113487d878e81bb03747e152038ac606120cec4f70339480624b85630a2216428ffc12f06aa0672826d04d097947f60978fc2a3f721841ea51f9885614a43b551f78a8e10fa1d0c50b0df20e8485651f58176068a8f9c61b0c260eaa8d3c163234d47c61ad875d0f4547be46f811b09bd47b625a838f23a63e228f5c7450f1d47a62fd83fa90bb41ec42e51e786aa46728f2c5290f1d478e2968790a3c3090c18050839fce41ec7d7d0831f5d236e28488da8d0b16e4207868508b5477e01c80948faf1f5c46b51d1866e47447db51dd877611728edd11b22a21e128ecc40d0871475e1d9844ea3ab180444688aaa3a700f41d445958a261efc2ca48d38262234a8e8c8e3207e06528e7c5130f7e163a8e6c5130f72163a8e5c0d308bd472606980eea38f3f9c44a8588a38b3f2425c51c38ef6153243fd07d0b1121b61c784bb084a21b443f51c189763f1c44b8586a0ab0f4c82a8424a20f158c88351bf825200928dec7450f2146ee06780e6a3730d6c86151b78a0a16328dac4df11be1e5a8d9c5fb0e7946c62eb83aaa35f102422d51ad81760ecc22951ab8a2646a62b18590a34f1d3c1988660a34b05bc18b8182a3471f4c447504da09a04ea8d0c673233f074413c519d83a20afa7fec1d71ff9466e31f86b6a33317ec8cbc1d10451465631a82468c67010c31951939fce22542c651918d1e1d443d0517d8806) (ReplayFast.packedGroup 6 0x14142808a4685b30b64890c31d0f760df216cc38726ce16cc2d485a10dfa146ca0f82d9249e48cc89081550c3a13dc39e54238f820df2a10c56d0309507e187941aa83b0c641be541b86760dd2a0cc995132d448628d87c122415056045861ca79b16bc2d0940b0cd624d61c3838b0ada125421c42d985b20c644c042d98b5e007c16c9415048e4f34a0c893505ba0dd249ac323067e0d141a3826301da039c0a5837d0d9624d2a0cc56f030a152c3dd878485b300442d081c911864f3416c808b06fa0dd40788323067e0d141a386cb0f7624d61c39367026a16bc2d08669091e4e1c49a895f12d2258c4b3896112a6256c3a287070ab24da2a0bc56f030950561288980a79b00442d0831904ae096c46182d901164f341ba54138a1a4d4a4cac98f0c7e2652a05c56d281550462019370a6cf15a49b3540f8a121574856540d87160e2424380d308b9264e4c9899b0cf62652890d12121214b2624793f4948b124c21c4a418ec6153242dc2dd0a36216a49ac3870b5e1684334856d071619ac21c8465063242e424789e3030a05bc822853f02ba05fc2578389148222547f3907b1f6e291437f84dd25920cd43c981970176039c49a851b028a13e249ac93b0cf624d2964c92d27d22792822c74f0e8a2832522c7911f6e0c8c19a837505a22792520c3870aee50349b393e9148a294c5208a29148e27c427f92c8948b41145228a31149615449ba50458aaa4d3c8228a26a81b24fc49c934f1261502e1c3838b087d3e3e2bd93fa9f1b3e3479f86a71f1d50262478438a7e3152c3c3489f9b464fc444f8ecb03fe36aaa03c387071214641fd5405895e0e24396871f09f1500e0b19401866a4ffe3c893fd89ba06429fdc56f071612bc9fcc16f0eae153295ac38726fa271a51ac46525664ad4512ca3508d211cc5124a35946a11b451152b5870e0e2c95a53678a1e4d9a9fbc7510afa0e2c257856f02d215329fac3870712023428c83f6a527122494953f3870e0e2c2b5865b087d4a4e1c5838925254fc66d18dbb1db207b477d52b3870e0e2495953ef8a1a4fb62b484c2a7d7143426153e98a3612bc1c48711024e13e2847d08f03214f9e50a838f142d4f9651f8a33071e29329f1c7b124594f869c086690c561e82822c4fd0b0d120e2419044a7bf157426153dd83a20d2c15f5225897e0eb23b9c60b24491db63b6851f0ee535862b18d60a7b741f48a253d98a3e14b4836468d900e23943c946878d1a1a1c2dc53d783a20af2556cabb06622ab29eac3ad08714f4e0d981b106050a8638382a09127069c44953d1915a0dba9e7c55324f94f3613180e6a79709a411153c984c60c0a9d9c03127654f1e0b19158a787185c3e253ad8b9e087c01d81c49ab708649e14d4f86522de2408c06d0fc220426a6c23b047207849d681e49a4f09c42f9869e9a4b100c3a293709a43349c6908d4d04063492690c20903fa3482693cd5b1a9e07fc69353c5806202849d9d3b1037507862d481e10049355e2be857f2766355c5ba93a1a7422e4a6abd3b30afa15fc5b68c971aab0cd46434d4b9a96356c6a681eb1aa9352e9e28d4b03fa355a9e2c1f103d2353a9e1c5ef278301540f253bf8c4608ca691cd231aaa34940f68d4c9a47348c0f481f31a41348e69181ff1a954ef601c8096a777012403651a78e0e469a9dcc6ab04fd4ede1e4849e999f140c66753b58aaa49f29d9c57f27662dae197832d06522daa9d9c57d0afe4ecc646832716e54ece2be857f064a0cac5c153b1a5e202d29d7c53f0a7a15f42bf92bf06b94eb600c85b8a7571d1484653a9847202ca9d3c55124f94e9619a8bcc96eb0cdc1998b74a747012c9cb53a1866232ca9cfc29703994e763128232a73711a446c4bc9865e2f229ccc04d039d1afe2f4857b0afa18a435f869ea72f17940e753958d424e029c9c6530b714a5602685e1039d212627e9294903b212440e482180a2038a052c0a5104209f26b4c03103690a6e14d8d691ab608046a74d618a2a164a150c11f066e49fc1504d538a361cfa14dc29b1ac208146a6429b83fa082c6a942998536137414c53918a2e146c04c538f828a4ba29c6c3e71fe94e2e3128281104320841195389868a4c3a9c3c51521c94e161d9846d089d4e0e18b934ca70318a4334537f80a60514527537d8a1a159c37b90aca6f71a2c1e0845aa6f30fb42e6803d07594dde2e485d10e6d4dd6281846d0b0d02ae07b80ab00494d3e281934ea6e7140c2c645df8b76177a9b8c4710cf64dbc3c784cd09b2161c90e844ca6df23844718875215611342658586a41b19ec875870724190446287807f0222054a9b6c10f26d715a40c053698a0611e446c46138c261cf275ac03d0b9a0fb41d54e799d7239e43588eb4a6cf043c26153659172226a9b1c5670ad60eba9b0c5d30bae1e0a6d1cda3040207d41068d909b474d8410381ef1b454d869b08d92949f00e404c4a2f949e4d8c517847714454d8e23c84731471293e5278a2908de2902847c4fd211d39a61758e68a6c307ec76041c38baa070a9afc51d0b0d4d762a98586a6b7154c23b8586a6b3097c1135357835e06b41135355807e010c26153538ad242b2954d2a90b114d462aa855318c949ce9398be2a5a74b4c44b534f8aaa161a9a6c16f03094cde0d0854909ea118a98dc8e110ea43aa876d31b266e))) (q (q (ReplayFast.packedGroup 6 0x459602490529a1b11fc8b24cf9866241b267bccf708f211b46864cf799f211c467b508b8ada45fc0a8908b0a9201fc2d193d4aa7f05bca9f508ba11645faaa0c08b01e154fe1879420a31315b42a491891f9954f62a48184aa774ce4073502380ba408a836c55520d951ee2aa947aaa731254078523ba47610e2a9bc4930ce154d62cc88beaa67134c4435531892a03b2a8cc75d2a3154be204847f0879171e2ad863f11a106ee2e381ba808b0e94022552d884a53ac3b540459ff64d540224805900a0642921c467248554ae84c94f0aa53074438c8357057d549e1ce9366a4ab4db4287810f26ce05b40b583a5004a441492a5525817a468aa91c39d0a16404c03b83f6aa4311f42c8551f82b2055415f81dd277954761108eaaa3f747ec44c551b8aaa1622a8cc69129e1545e34e94f0aa2b156c3b885290849544e73d8d8f03fe395aa88c34b1d45543e13d8370aa1b0c9c1958c18aa174d9ca2b810f007a05426aac3371aa954261848a92aa0f0d2c8cf55058626061aa81c719069e497aa7ec519021e0e8ca279367070e53f2a80c31302fd3c6e1dd84851e3553fe1a592c2a9fb3f349b654fb8ab642523e6c401110d18de3e687e6882b18dc20a510b823e02ec88554f9871a0f4aa7bc48124b147e62b19472a1ab142486a50138712404a7e2c86b20ba47e2122c75706023f14122866ca9eb1f943ee54f3909e0dbaa78c71906ae1ea2a77c71906ae4a82a76c8870ffd53ae1c686e3281d53a62438670a9cf1d143a48cb2a5e3047c81d4893880601ba409c8930096204a0dad2f1036923461b5903b109a14b446854e58fa6206a697c1d70c0e1c6c1e285f89113121469744d1880621bc44484d122f9538e2a08462a9c317cc11454df8bea0792a62c59b298929062d985af07162902a6ec38b0822418a7f1c16d0a8a049ca2d94651fc6418a8ced19d020e074415f82b70e2a0a4a8cec127248e467298ec08d2639536e83d8794a443010c91054d9875201040bf452f89be14ba178c03f11850a7693f8337053906a60d481ab05e1535e2ce859f0ec5535607c8292a9a71c6c38a8fb8a9a3469c61254cf8a1243548d891cca99b0f9c7fd83aa877f0efc806442d835a06c412844298852147421654cb89c6139415e54c982de1d7418054c78c5e19a2a62c5a50cd1530e01f8114a9831da47cf4aad955a0cd419b8aa6a97f4e0413954bd856e0afc0958292a977077415f54b98e321e9aa5bc1d104e152d62cf85ad0cd149ae2bb926aa967034c23054b188d24d727c0c3371f014c3618e87bd261952be06680eea95b05bca398537258952ae2ec88c2a9530cfc3de831d06f1529e05d80e6a94b15a4263cfef098d528e187930ca9430f0c231549f8ad21532a4ec23704ed472e24486932395526e2bd83bb2019526611b827281bf037c0125497863205faa4ac473152d524e18e91028c9b19342dc444189c61102a48c3472541523e37191c4a90f03fca43548d8e8a236296dc5d325b5522e02a8096a38b11cc1c791c50b0d4bce9c092f30cd152262a6863129113f7e2be875d1fbe0c02a44c69d0829131e7fa84c6a90f31d491f8c56a90b1b8ca25c50f2895520e19f837483c7091412181e28983142c2605481a7b21e42a3fc553265551f619a9324a8f744c4a3cd0db265551de27184e527b951d613d8a82a8e705bc1898184991b046488a4b7386560c9c6464b6b96d62dcc5c152bf861240e2885d10b03293ef644688b29f6f09ec5d64f95863e05bc3ab92be9f03046c09e8fbd0fe614b483d8fb69c873e5472184b71f0151c60858113004951be0b7834b1f8951b631f876ca8d706c4883546986a61d74961c16f06264b0aa33c16d030951961c484af09f1518e25692e4a5fb006c25992fca8af4d9c28791b12895462e272918a9ebb032c0ee94569eb73d6c7ae84231c0d491e2719246a8c314dc2a58180a39312248e4545f98ae19ec628545d82da1044059545b836606bc15e545989d212c414982bca8af0efc0314f55865e0ca45ab4b73864e2dca78dc3fd07ee17341d74acb9e363d541748f6a80e311dc2358aca80df129c2ab8886800301bc0008070a8ab19ec3ca90fb262949ae0b1926a82234d9ca2581112361514e093808b05a605624a9c3570e32049c169919c92a325444a98024a8a325944b38024a89f049403d8152a89b01fc0399106a897043c7f6544981a6477624291dca1c315bca16831f21c1511e28884810b215116243859109c2139422e854903354b1e2ab92c6a88716ac0d781b10b621a7c1394b73864a0ca45b953058ab64c1297ac0ad25e94b5e27f92d6a3a3047c8e8505789fe415a0f0c1af03c12dd61968b74a86715f4a1952258bae48929c7c74520ed4e0e029938ea3b315bc9c141b98ada47620d2c1a50371470627e855123814f7e2b18fdca39b14249ef45618ac24732a01c745065e42329a1c2ed1086210481f88dd28051186230845f07864d0aa20c169030550fe2c28479113622e435e500d895a4032a1ec46d28770ecc22654399fce15dc3a4905b02c61354444543780ae0f741e348cd8806156c466543588064e12a19c4af0712146c38684f8a8631d3c9b8542f86124c1285ad0b506c20d8c735542d8ade0c7c0c2530f82d24c3aa15c169271150a618c8256a56b12d495a542781da039c047849ea84b) (ReplayFast.packedGroup 6 0xa4aa2ac12f01c20682a22c487288919c6a2593670bae043c2b4850f02a2533433841118a1e53f492a8110853b1c1c14e4e8188d65152734cea31cd23a02b25c1ed03fe3bf2b24c40f08c53e9635586b11f49591e073810d020e4ce2b22c67b2c7152be2019430a5a71214a574ff98ab608be20184690c7e4b4c2c541cd845e3fe40e64f7da016095c0e04f359346267c91c4f0d9e6a3c340fa81f303d23df46e7962d1dd9470e1a2837a8eff1dfc8e14f45ac8a3d2c3548f44ac8b1ab43558f90ac87058c08f8331032d5906013806cab335664b1fc26304a1566601f900b04c6095a9cfc1f1273d35160a88159021a13ac27881252b31350e6a18d450a9958f62bf8169254558ee086817eab432254450883f10a60bb41b582832b414f7638882d527b958e6437907b23c958de19787450f260bf48ac5635859e4442b19c68f0ea24f8ab18c51b0e7558be9f586fcac5b00ec0e3402f805e02d2b15c05504260262771ced11dc607d4761562982d2067ab13c4b718bd58962fa926cac471c1c14f562182d250b2b0fc6870d9d587618a95c8ac374a343c348bd916e22f443790ab0b16163428e84cb089958662b985532499585e25684b10df958561878184ac271c643d451e588a6114426c91e4a88b0344a2285350a721174b08c4f50335583e3ae87a0ac1b05bc80e414f80b2017427c814f0a1a45dab05c2db06f9443e192910e8b2b12742ca45938a261ecc2c956098e1a1ec49205607865e064ab02c7510f561a749165603824e57fe38895feac0315b4333831f0f1157fe16b945aaa574314a955549a12655228a1c1630e9e450c2c64193a0f63f9c0c94cc199820cd41938ce2998332b41978cc0abfb32cc33d8caeabf7450439d85cb2be157e62aa858aa32701649744b73a3264f1a5b5cb7316d54b6627e92d8ab2313f4ac852298e2a48a2963c4ff258d513e28c944e918f146c4634d4d835e3532144c34b051147b61e491eca8071554a0143ff83120ffa9a2c129268949a62ba9268a09b1404826542f8ab650baa48c70d0f6a5242908d2110f4d57de3048736abeb1b4c21986cea6030e741d1902b0a1606e407f810b20264c0409d55f389b21e5a874c50d21d157c636d86fca1d31eec37b90e898270b44609540182c641ec7f3874f280157be197867b27f956de1a990c2a793047cadb42ffa7920bfaaf6c10f098957ae38695e0abd30c4c54255e78d3a5782ae8d0832ba157969bc803d075a175c39e504b865e412a0c9c193032a14b426b55e38e7a1b34363843a83bb0d2c9ee82bf03ba025a9afc89526be21bc45d50dda1ba1632af0c35324bd577e30b873ea7fb3f9c83d87930f2a14b49fe55dd8db6576e2ec86fcabb30cbc4258851115a41ec85595d787de135aaeac2d50e7956d616a95b4aba7095c8058250aba322542c555cf8046004408a54c381f2530aae6d0db0275572e2e886fcab9308dc12b55c78e8a1dc2ae2c617045540a66409029184d565634e95948bfb17f48d155c38f621c3489b87370c2e0b82ae0c69127c556fe855951aa32f185c8cb52b98a0a0b1c95c55bd848602caadcc7f321b23f9c44c95b8ab7742ac81f95b9a65614848ac559b8a0a046419b870725524f6429086609f9313f47d98fc92b3556de38386609197420428b88caab6b1c4430b94770e7956ce30a83f8a8f71414a3d55b1a67203aa928d25111c50b2603582c8ab5f01a4081813a911f1b94373888ea52f1f041689296ab5b04640ca55ab8a0a546aad4c71906ae5564a955079884641e2ad3c55118bd09160b78244ab4b02f433f91a2ab4749f464241e38696074499c8223056e08a4138828b0b9e078aad0c2c30575567e20680b2a54712bc951559d8aaa1dc2acdd1a5219e03fc37192d8a9b7536c44a55999f9a1532169c12705a64f5aacbc2d327b95656069847f241f102422f44bf887610f425f920eaa0b05bca8255938e921554a8d88770ee156462a884b8ab1f0c1c0c3448d891a1b42ac6d21715f1562e7b587691f2d037e06c80deab1315b42a4843e908f211c40a55878ed618fc54c55858ada199412d85db087d4d7e4018fe710ea22549af844eab070f044515581935e26cc7e651fb88da47ec9ba521f85fa065a8f0c10f02a1138e271921e82ef05dc8f08024a0f303fc25d48738ea21eb483c452588ea43ac33d8403076621cc902852509bd55e60e88222aae3174c1d753d382de4f4a92bd3df2af1397e72b81e91cbd0e96287925709860e940124e8baae23a2aabfc46501d955f60328228aaf74e9c63a5579892650842a4923aa44b0104912406383ae018aabbc85121564dcaabac7fd06d955ce23c858caae339ec1b38e98aadf48fc63c556da5ba44c42909478aad7049c1ae4bc9864e2f228d8c4c3236242faab4c3b326e622544379218a93b0d2ca4e5567a1f21524a105565a4c62142ab1c327065e30f2ab0c56b0cce54baaafc03f038148f623f923caabb02ec444555b823e0cac0ca5559836606bc160555781ce03c405d8465089d2dce1978b72a74707cc9d1555586c20d9473655539fce416a7f7d4711fdd554685a8e8c9ebb01dc0988f5caa9f00fca55554d873a42e2aa5c0bb296d55263d68751223d48de0699236aa8f14dc3d155458cbe096aaa1c3b308ce0f5202dc05b03c94f562e985d121591fe609f87f9227d)) (q (ReplayFast.packedGroup 6 0x15bc286937d0dee131488d87370b9a45bc089911c980f4df437b856726c2476a5fec34521d906860d0819f09ee152c98441c3838640243c14bf997f211b46034bf997fa11a45fc56c1a1b64b32b5fc5130b210e6e01a839a97932f2459f56bd896e3aa2300c5e10c015aee01e926ead7313cc39b56b781164f8aacbc1272b2d5ace27296aca7fb0cbc9fe4661a8ae0ea226ac4d509a619828eec8dd0ffe1d3c26b905a882310448ee4e599cb2392c0f68d889f830cbc9fe8fc0ad5713340a056a5a3be0602affd471098921e643c92c6a3fb033c8fe4fcfa37e13e239dc7110a3645047e7873aabb30cbca00830922a5555e0b183091009055e087850f02ad4f8e28d96b6a70b0ecc2019556a08f022c0734f3582463f0c3389047021a041c1a889cf139648e2228c70d089e11441d8867309f2150c9f14351acbe0d448238107021a048c7e189e313be48e23cdd5d910910d463cd938506a21194aff96a51e6a4fd448156a582463f0c06788fe9e6b5aac8234351a08e043c083810d02463f0cb599047020e04340918fc322c2212444a907b064643bc1a88f352d4a45144d556a58aa213f43c696a524721d3c4d3479ba08e041c086879b02465ae47e15385a08e041c086879b02463f0c9c296b99386270491c56b785be0562b5ac70726494e162369047021e041c08681231f864e1442496b3938e271491c5385a2c2048c7e19047021a041cb2f80bb112a21bc9c2851d0a5211b4281832321de5a9479a92cf13c5449e3869126ad4b43bc91c8f35259e277ab51c51b2d3b1c343d896670e6d57fe4dc89b708d2313cb4e8a96a73715442aa8c76a08f411c0918fc32cbe033c552504782461e6c7e180cf1536411cb5195ff26a2048c7e180cf22c20d44821832302d206042b48a9115262a7454c87070e9e13f49cd56a382d245faaffc1692aef15bc0c05047824619c48238fc2a623048cb565047819e2a7a740d57706dd19c674096610ce240f46424e818ce259742328d610ac6048c7e180bb22c20c8c3df903d13b2276c6408e8118b2411c637867b0766114c43a88e10f261e543a7870718760d3461450478ac6048c7e1816901ba035cb514e81a22e511c6328c6f080619ec74084510e0e21d461488e1069a1e4c3a78c3a8ce3158c7eb96611ac2062c82389df26222714a2587290ce1411e0918fc30a2a57fc8238107021a1d942b1966122c205a40c2923905ef05a42bf84af2c7a0bdc52055ff9ac21454091857f0e465194b525311acba14540918fc30176458419189d32bfe267c98880ff02a6039447f56b18e220af2988c4650e0e489c46e88e11f8e21d498889c11d0219ec4de8453222e0ecc4db531188fa12044de92c7136d1e6e09180e11f8519c608785630a2a19c40aa9047008a1e6a43cc87910de490a908d311242147c638687b323e15abe3398792a50f0d1c16e851b250d485690a922ead5b033c7e156ab82463f0c08681072471591e0459647246953ce86c94f2ad530c8c98756a7a8961ca433856a58ac605a40918fc301aa036cb51d06303015a860b1906caca315b4b28569fa3160562b4ec56d02d248c40c0569ba4aa53f4a2b4f218a2e0ff276fcedf1dfe07a479056998ada51cab4bc56d2a7a10fab0dc56f2c35551e9a5934c903b1c34aa385928c4b06cc0d782b68467179431282328c03073c40e8600ad2b37747d083cf1f1536060168d80ad271724334569186b603843d485470a96118c27a81a2a78740bc9e1873cabf71c4416b851b2bf5037609280dc87b30e3c27f85570b0e48fc44c80ff10c20f628a6d14d0b11128e25190bb09495a3e5b3830916ad5a360d981b106095a2e5ad838f16c15a262588292ad0f109435183d2aa3f049ca8f56858d4e1db23cdc94b129e1e6a4abc16912b2255c7e65489824a36722fac1e5029217d23cdc125220d17ae2be879b29110fa62f585ed07d2530628683ac9f4753047d1568380e602340a4926c905b0b344168284ad0321bc83d917d09b21e3ab3fc50521ed59f609382baaa43157ca90567b88ee162ab3cc59b0bde59de37e873caceb56fc46b5673868a0de2b38c34506e959be43b935ca6871d3c0b1833526854a1e3da9286acdb55941b65263899a498aa9ad5350dd554a616a9528ab4322547f38163064e416c08b95a0a2b71c343d9915aacd71efc83056698a264182b33c8a70eb24f8aa91c5550a0a5594a915665a42e1d241848fe7216d598e1ab90c2acc31ecc6b0565f86b64582b2ec51523515766b1c8894a3c7212caec87fd20f613348f1565b825e3ec2a2ac35528a959661a291609f97049403d8fcaa0d30b1c8345657a06e45128a1d14328022252944d2890f51195e32b85b8a3f7140c1d991faa3633fec8d855558aba3feca6755518b921ce285ac46926ba586444a439987020e62741d551216a5554741509180aa0fcc04d93bd2122049c6ad4e638e1a1e9a3e8c4b70fa20e6a69fc4e5055e017a175cd3f1a7a13e2172c2e91d1a0b941758e6285d30b941748e64acab17bc02f56538cbe10ea02fc8b103ca017c27c42858dae0a12119c1cf000a08caa91c2c7221d4b3616392cc810703c4076818502fe020c03b80aaa057123c1d1902b073a06e4085952328e1594618c933ca6070d14981564f866e483292bd53724ad5936167948282e305c40cd54cd8b4e) (ReplayFast.packedGroup 6 0x294c5258a3b1f6611a42018895259e236443789f309b20d54227c44f025e47d24b6ca4712da253a4f8c2d5232d25b61c3937d22c60ca44e1903d284a25b447288a1228a4d74840902713e228a428b9388a04f0e1c9be8fb3204e1632840c38726fa40f4a1289c3210211b42c65081a07a5ba24b6c7d9070e4df48b190812dd625b45138fb3112a41ec8a290ef13d525b64e190ef12d95b961d9846d2dd925b6194874f070e4df481e942508da163444a907b0f221c043c9867d0cfe135c9ae9145113221841d9837f2dca23b43db896d2ddb455c0a083d50b7a0b2c8ea496d870e01ac4b6861725774aec75b56eba2c642041c3937d138640f4a128573052628a425383b324ce5ba687789f0a4cf046c9339144a1031f641c3937d207a509428b9389139e0e1c9be83290e9e270c84096e511c642ac7d9858d2dcf11c452456e5a28a4d7461350818a2e0e1c1c487b7146a18542c683fb112a019483d879109ae1bfc0a082c32101458e523809d12d2458c52f56e385aa22d2a08c323261e246a8b1c09d2c42266a523c9c3013a0c9c8518fe7100e225447289c7148e458c9ae8a551f6629329aec74f0cf61e4a8b1d0a31fce22544e38a47284a273c7d9858d1496409e51a8a48948f270c04e89e32146201c47283270e9e1e4c33d903d0a2659ac52c49c7870e4df44ed49a3870e29349be8a5e85270e1c529937d148d0276149809d064e058c83691ad139d027604e894e886f04d40088023003e00640999411086e2544a918960886f0c241938163207241b416389f085270274386857d026a008c00c829302665b1ca08850d13460c9421b896714a6292c252c163252110de192857d071612bc3a8856f0a9a273c0ae894f2522271a149d66313b50276b71809d27ee42c44f9409dadc646b417189cf05260c244e190270ab21d247d9889720ba1dc431c88a110a65b8c8d6870d06d60c8c987809d120a4d7428b84a5086e245ca178912886f0e1c1c5856d086d0276386809c85270b0c386835b0b66008c149916313455b8e8d696e32dc902763d8809cadcb4fdc4ed51ad8a261ecc8305027adce59a4b7396e5204e4fdc5255027948e509438695232a3627bc44a812f26ba409c1ac886f0a2e152ca5c8a27034619cc23691acadcf5b9438687ab0f621ecc5258a49148e509418495232a3627bc450935d10a61ccc45a89772a1f0b2ca8756e5adce1ecc386850d26ba0e1c9be96e4adcf1c34286935d0a1a0e1c9be90612dcb276c4d196e3aa46273ab70c71128215b7e18494012bb2058c46796370d4e571ab16c16f06b951961969320a82315e42899464a7e3087cb1653898e224d762bf812f28c94d1616e82d88a87150c29e84f8a62314c429985eca2af140c8ab52b58a724fc28cac30f05f533261938cc88b1f157c2c750e386220c34337464d8cb21932466c3b3071e2332804c21b29553fbe383948c9d8b42acafc4c07a56a301a6cbd51b099a46f2603c50d180d3016282932095e313f4b5a49998a2a438cb2e45f39b2e07cc76245a5868a0a542bf80cf22d64e2498589990a8a05cc27284f700be16942f9824704ed2666067916b271209c413c8173232910460fe8efc81d32f94074942b17a903a6b5480e91fb645ac8049345262247f4067899917a61d3c5ec855308ee2f44b6d8be30e0e4b3c9b4850515e22bac49189210dee10447f7499993321d3c5ec8553180a50445774c0588ee1d3c2828c0526ba2fac44a940b8cf65a029a2d6db17bd4026b6d900917bd1dee2b7963d0ef6502a804c169284245fc07f8307268a4022aebc4710cf61e6a9a2d345058e5b7a9a2c50506d6212c427885120f6436485595d7027903a60748be117c605a48bf84950cb610ec02090f9081a24d4b56897d237d40261a88ae481d32f94b6f80e913325b6c5ef8c05268a40249888aeca68b4c4457750098aa6451447190ab08d2162a602d14511c642ac2828bdb29622f624ccd16b17a503a6b6f8be322d605a42b796d701a226646028989130e03a45fa4999adae03440b489991336305c074c489030203a401c9344980b5b6c5f18bdf2dae13dcb7085530aa230244c6898f180a1edc80456e1a28a238c85596d702464cac57256dfa3fa2f42b59d6b321c907362f081ccadbb1bdc3c254f3a9e60502b6dd03d17c5577e0f58f2482ef4f4c0bb52f58e220b54aef4e69a5ea39a2a47c35b261d0a2e38a828b05750f662a8850308e6523c1ec5075a7fa41d293fc11f24fe588aa77c7b129dd5b660679530adaf03447e155df8a261efcaef5153a802454ab6ac2d106f55b4e18796d185a2520ab67c50d1fd95b3682c8bd4ad9711ac31f87452b8e19ecb12d681119d222e4459304a54b048c7e1419b8246033c0cd51e79f6e02ec8234f238ac63f5a780cbd727be2a1245ac12f0e22479a42ac51310aa125c30a90810aba1ce427988b49dc306bc0d68224916b0fd479085d725491a16279870b0d090c1645a962482b7056c1824ed78e1e181439f4ec99d923c8c78081e91dc13b26b658ed703e23b22b65c1eb03fa3be26cacdb11b4a07a46ca56c981fe05fa731c5cb1cc55b1e00c802302665192b62c50d0e7d5b0e78182011de54a2e247843c9cc71c34731928b0f454c2638696671aa54a1e3869286a29701ac8a551db8a8a061288ec0390229446e04d889ea013)))) (q (q (q (ReplayFast.packedGroup 6 0x270c008801912ae1dec50a8553264e286c4158a2512711dee2bf84af0ada50843bd8a4089872254a5842b9916a027421b892f092e0ae450c443793860044011801f003210dc48a84c311ea24d4a15895105a2520c890837b063251443e093cd0aaa258ca57895c91eb24141a088f4926b0044011801f00320d1419f8950898710dc2618915126a23d41a2857f066612bc2d48fb109ee25843e091c305b634fc78688f692c310dc2618915126a23d41a2962901760ccc38385050e9e270c48b84710cf64c9c3cd8555138e2a7249ac3330e0e14143a789c3126a50ac4b193270aaa1544457493586661c1c3a789352856257423489398aa6236248ac437092e2454a1589608527156c2ab8292886f130c24b89cf05730cd40b1850520da45647f38807112a23944e1935d1f66163421b82b8898722d447988b5137e24ac261942b1239130e19988b5092e24e40b1811f213a0e1c49f84c326fa423c49b49bf916a0b44a418319124525b61a3837692bf1c343da92fa916b22d4481493b871612bc0bd8ffe923f4a4454e48e7a4a24512048c0910c36501a45ac09d268a26ca323c51b28a6191c61348af870e0044011801f0032257c9be94508c8f1f0416e851b248213dc9154497813a41644d944538cf623321c9c80711ca200c43a867b066a57cc229409d813a24a424b88af072615e49f4903d13e5125e4578393092e191c04e88b52cc240f48d38a5e916b0a5428985792d8e1c348d38940915f0e4c2898579092e191c0b1809d138622bc45a892b2d8e1c3484e8940916b144c45a893321ca23ca45ac3090eca16bc2d084170806156c45a893b0cd25b2ca17863f1282233c3d98d7b24d522d6479832702c65b8408b8309002200643df828125ea1274498891f0132119caab903b0412374a457c393138622bc184857927d20e1c6b093672cc21efc4f78c2713ea1564b658905270e27b2457c393092e191c4e188af12064e1c4df48af8e92058c2b98403115e01bc3ff8fb4915f0c241c38d610f661efc9b3855b149a5b2c52443938726273a24bc393013a0b8c24b89391153144c2bf84af0ac605a4830903d0f66290224bc393092e273a411c2c504f60da224bc49705c616bc2d9903d0ec6158cb1e464793860e4c4b0809d123a13544b18019003e0044011857927d22544192835f05c616bc2d4966112d21a7c1ae86438cf63a8226ac7bf1ac10e4e1c984d5129d188e194935c89ab270c1c986430c460e1c32389e30e1a50cc08b905b10063f9c43a88951f66208c26a858b26fa4524b734823870e14742a9936714962a7451b922f259219cca1e8a268c8f0c9c4e183930c86188c8a1927d08e210dc2a882b88c471d242aa8623129e0c9c0b1908d13c5188ea198117129e15541848749064e058c82d87ff1fce210482e8895216e0bb41778771212a3ecc2c586d70c46170423486eb1046191a321c393013a270c48e816311521d241848555280625043868643112a22bc7f38fb51255190e9ba86430b1522be1ab95a0915302741c9891d02c60c9c1c3893f09864df48a189371282423c861811f06ae24aa1c9c09d0726125c49446439262119423892b31275113e2349619112a57e21c9c09d05c6270c2d785b307261d943a485550ec60d444a0832902d258f42b4856d126e24cc27e8469080652c496788d9112a24ac26c835510de113a1c9c57f013a0b8c2d785b30726297c49f876327d227cc8a288e3215613542a7963c89ab270c9ba8a310b161194238843727ea2b421c9c09d13860e1c1bf937d06a2239c4a089370e9e0ca427e85510986212496788d9112a24ac382870120f64e249ae87930a2e24ec33e89310f6e0d547ba838f072624cc2cc865b115e190c7bf44c3938611c421b893a892f048ca194437938611b42328a35256628c215cc38714924df452c4281892e4aca04ec09d138625b414089e306520c243a49069086e0ae4261816320da273a261c4c305960b0c3a4830920d210dc194837f11d225844a185052a3643dc82888951132137438287010dc641ec43090d920421e4c9ae895b0cfa258cb7281d10c2e55f2261c32906121d2495f836b20d6258442884cd2b7d0ae6257896d0eca0b8c04e85791386158c520815d0a260a044f183090e9215cc15c84030ab65b2c261966b12c5130e19491dd09aa221a15cc4af12da1d94171809d0af2270c2b18a4102ba144c14089e306120e1c2d785a9115222d44ae895f0922130c34f896302f60ae245ad2bf2c6e0b2c33d89d725ea12444ba44378022008c00f8019086e254437f8c8c91531564454895d257e5b7c1658a3925ea25d2454c51321ca22a4248c5130f7e1242454c55911ea5b7c48b42818b66027417185af12da1d943b18309138658f42a785630ad215b41408a55149a28fca9189f52712145ca088a3327ca421c91f813723f50a064e1809d0b660b8c2d7896d0eca1d8cb1e856306121d2414090692dd120ae24d92b285030ca42d982e30b5e1d943b1963d0ad2158ca12854f06121d241bf951b2a4643dc8288895112e2284382870120f64174429879326ba1dc41b5836d0cfa170416588b511da22a44158280916b2284429836b05962284429836b05860d5445a930f11ed25b64e1809d05c616bc2d98a4722c61d3c194896d12ce1d8c0b4963d0a9e158c2b4856d284a) (ReplayFast.packedGroup 6 0x27433d8a112c3a264a099c5af0b521a7c00f809d032628440998245048d0a6eb0e8a5e848b0cec2d785a121c609143344247813a284418795c9132504ce2d785a90d3e064c2d081330cd2297c31f8eb88327270c2348553013a25dc33d81330b162254b1c9083017627cc506949d132d04ce3dd8ebc803f02744e185af0b5225744aa8963003e0cf434f896912ee19ec4b387bb0325007e01180110032007c0998951013a25544ae89c3048e0a6caf589688537258c23489771269091e09985af0b52258c4e1895d013a2554339869f0afa1c34adb8a2908d20e1c1c49569117a256c35b85170bf65b1c0e2c08d07f504ce2d785a912c6270c4ae84690aa602744aa813312b2091c0e286730d3e1e7c2be95b727d228a448e918d117a225435c886f128e09ec98a82372a96250a0e2c4692a0625a44bb867b115e1e6c05d81c4848f16bc2d48963013a25544e188630d3e25a44bb867b12ce064e6be93fa8267258c4e1809d12aa0b4419c833d12d225dc4b383110f760dda003c903127202744e180110046007c00c882b144a04cc48a800712ba25544ad84030766140ca588895112e2264437907b10d62184a1a80bb032625440e2d49d128d064e51a89691056256c281855311d20dfc0c9895920ee4e3c3a581c5115d064e19d89be8323217caa14069942a4d1449940079386027449c89031056289409989150ae6091c4d58a350326001c5098a151442279c1d98503023e0cdc38394b1112a3f9c4428527231d001e49c89031056289404e89c30ae60dfc0348a3f11e228cc4fa85530766140c08f832b0b0e225444c8fe7106e21bc86c88bb231e02fc05e852702be2214381819112820b2416392cd028200a43e48007102a20c49cb8287053106465198503147e154c2c3889510de0e1c9b393e5270a01948fd40699272240c4158a250d42270c0348191144627ac2a995d083230cbc4e1882b144a0e1c1bf83b30a064dcc44a8897113241ecb03908310d6218422489ed125623b42a9819109ba135c8de874b13e64df44f781c5871e10942ef83d28323146c9b9889510de3f9c28189c3076615cc1c384af0b5206442939367110a27bc37f838f07b23504b41938480d30cbc33e867f06fe141408c959b27b256ecadc858d13da23b44f588e3112a225c44c84030aa60ecca409607209621ac4308701017e057cb72806b00d1064e51a882b0d42064c2828119038a0a6c225858d112a0bacb034069944e01a41e983912b49112e51f8a3329620ecc44a8fe710de22ec175c0bb2a0d0a6e08c829b147e28cc4bc855300d60b2c7d6429b823214141bf867f0cfa0cbc9ec858d2b7656e444a88971132238cb03904b10d62184a4080bb017e02f422584490a42057c380829b12ea25cc4758a272dca01a48d1839107a50a6e165814100d652744c541c58232141409a80110b4200645098a150766154ca58889511323f9c4378861117602eca83949d12e202640e2806b227e3eb410582051b25064e41580110b42064c5098a15125e140c9f4812705ae52c49ee889912e221844618d21053601942fd913e832728d441582eb126225049b9832f112a064c05d949d12450bae51a89e3065e049c28d871107120d2c1754247a9221f044158247294627e2123c7c10ae60ecc281893f13fe2844a5888951fce21bca1a80bb268a24b408c824706460cfc8ac89e50a4e1c1c44242478b5e007c13b824706f124564158a45146a292c4dc87c114920ecc2819569067624544998a312a364c3451d4a3182320cec44a8fe710de28c445d4a498f8220ac511855306762454498918d112a21bc98a8a31817626fa4dcca31144628cc50985531372162a518d5691462292450a4a4b9056292a099c82b144a02744e18673148a04cc525c95d2ad2256a099c82b0266288c3398a25013a28c4524893f142929269b989b9a7fa2252099c82b144a270c099893f8f82528a099c673105604cc1c3937d26ce154c49f889510de490c4dc493fa31a57e449f41338ce620ac3508a47149221bc44a94b11092140c0994a498ce620ac350924302661a4483a8a32948f284c50b9243243a2122522c9ff13f2130e281924310de130a51ac70d0f62583a518c9ff22ba28fa3c7c55308064dbcb40878f112a13342c34a2f846e16a400c949d04ea084c0f24a2992ba18fc4b34a27a3aa16f42dd8424938f145c1fd49bf84f21f042d48019061e4a7494b82db03c925de2a98d24927324e448149618f8259ca4afc1752c29255e339867b12be284249cc939013a26aa49cd69923b24f3249ac70712b2258c457832d0cf6536c424491585ba0dea486d07b271d091e18c8246920b142c9a948f5864a129245ac47110922264430889710d6154428183b308060e3cb43956891171d242b9840311151dee2b18387071616bc2d08a450cd1127e24a9652892f4734973940e85d313f48e242b99d1a0ba473f4133949220ac513409d9206027415c89e3116a125c3bd870d0f6a15f41c38011004616a42d08019251e52441a3942b27c20de41bd831905a20b6ca0c81c902665b1c0f29391280a143428b8735022a28bc24f889f1c8625da3bdc7b5251e0d1c9e6831906f1027604e89b2886f0e1c1c5856d28110ae645a8497013a0b8c3a78437143224bc48685050572256487789e70e0e0ccc4ac8a190f1a)) (q (ReplayFast.packedGroup 6 0x40dc3c9481598ee0e3c62c47f981fe48fa3f5c32f23c51fa627b8d3e8fa30c9c8a147ad8f6e301a3cfc7bf10a906861a481a08f371424aaa4799a7e655223c7c07725a51dee3e0960a8cf310dc81546758abe495a174c55305d10dfe259837e8c07092c41742938aa60a4a2efc0651b0116f63d9881c873717141cd45a9807658aa2c6c7ad23211596a068006882b00ec80440b181621052292d293000d136e33e95a489a34a6c46543a58aca0e92265c5750a4912fe28387f8895714fc7f144a98ace12fa227c41723d9112e28095ae87eb1414ab6429d823e0a721ecc4af14810e460bc8fde86ff13aca2c43398aae21b218ac5032ae50c46282913085d70cbc6aa42c98e1e17bc6a9429bad8a1bf2140c1630aaa0c24aba424783be0afa122c55b082e1654641863f2cba4f7c232848718b631c420183b32d4e08be63c84ff071e21b482a80ff0bfe48d45e1420f8ebe48a2102c56d0ad20eba0fcce59040a07e4724420583e607c46ca40458aca01120fcc1fd1cb507162e287d08327064c0e2820f041608246d541c583263694779820d1e05064e0c981c503e607d46e041c5832636c40fd8f24832707c40fc81f71b7506360c9818d1dc607c40fc8ed88327064cb6181fd040a3bea0c9cec31d82082c765418d83d207bcaef417588d22b32099cead08463a9204ece79013a1a9c3558eb2813b39dc3518e7481231fac3f1406986b61a7407092112d221e64944401f9f523e2c25b8e46800f001c00f894e800f01a44d99059000d01a6003809d00d202448d68a10812301a40c689e280d3001c2bc809d00d202444d58f2327f62962048c069000e04cc2bc93e9013a270c0088019012224b4505849105024bd44ff89f912de0264233806b121612746c54091800e04cc048832f0696144c0ba87650a261dec87291f9132a3a7a048c069000e04cc197857927d2004400c891711e61efc14092f5012a244447b806b0696373a034c9030b5e1e342d486a10d3e270c33d80070a26027481e877b21ca024450691f900d1024600389c3013a04cc2bc93e90cf61e340489637125a47e44914091800e40f42b18579095e05740488a408267001c04e813313ca47e44c2418da2b6001a0bac49d235104ce1af8007003e0274195813302ea0d740c68a0d0ac2064c24e890a8327027450889c30b5e16a4505869f0c850636508832b0af212bc3b2938f11c640fc2b18a4102ba463a0bac5130af21c343d98d612d8d04ce003915b000e04cc81e89da8267240c048c765000e144c2d785a90b4247e48d490e5093a19aca0c869f13263ae2003c007139d007e00389cf003e40f404e89c3121624640ba91f112360244791891681230244489969911f502462ad96cb060e480a034d4191d71007e00f916b1151007e04e800722d62822003c903000e007c8b5809d291e284200fc9c31272240c003801f0aa602741c38091026601a433d8a0b105627e49ba889520f647f44f2832d244e28349be87b725fe281a034c4690aa6100c9b780690f2a0cb44f293890a2e55a44fc413393860274234855308060e1c4fb813326de1e3c0348795208a0c8c9be8a070f3602ecb1441338afe12bc2d486730cf6282c1a287c1019e4c2c8e1827909ee0b6c69f4091920645ac003406988d2154c26684d90b0e48748be401f813a45ac4ff4007920624e404e89c3000e007c0488a3913fe11c40998a3f031a2854034889521065b4c4f640698b1a1414034418d8cf611c41c395ef20ea225451b95f926fa28ea099c09d13fe51a44c740919272240c003801f013a270c09989d7032611a42a9858b1142214c386857d031a2834947922f218627dc339832306ae29144f2851722765b1c048896e831b16bc2d087650cd218fc47784690aa6100c1c3837f0b1608bc44a889710d641742128033031a27dc0e286730cea19e4122852d02c21dac05a86e30fd2504c4478a06848b11a420185530b16225c435842520ba22547f388ef0afa0dfc7da89e527d253c449687430232113c3b5818f095212ac2e280bf2a490636437870d0ae60d1c3da89570f463dfc98a8743031a13420c9c9391206001c4eb81330e1a270c234801f070e0e2419e95b72bc219cc0c9863f048a146cab488bd038a284c35b808d23d1091631f84690aa60e1c1c4858b2ad222f444a88990d721adc43790d90bf6486426d84cb038a24bc509851707f601940478141041625c20e2c63f08d222f435b84030aa6162c44b886b084a16f41178033112a21bc90c83b7262a02f435c956904f6180c45587e50169064ea348be28267275c2d785a90d3e270c00f809d0266064c0e284690aa6162c44a82452bde28444cd8eb90c7e0a6a122c4690aa6162c44a886f262a02ec4fb8a212106279ca4e8bd4838b16842d784690aa6100c1c383890c7219a4336876526fa09149b88247117a146c35b85fb0b162254af781c5148d091e12389f7142e24bc3cd959b017652744f34247865e41d49ec8936848b11a41c383891442268c45a88bd14661ae428b824504f60fec0478978832716842d785a90d3e270c2348553080602741c383890cf62844510858b112e226c43588b9032618e4334866d084a4df418a823727ca094428b824507ea0fec0728a2e848b17ec30d86bd04f625e20c9c9c30cf616040c98a5f0f8a18fc75d41939386) (ReplayFast.packedGroup 6 0x2b3654891a714e12a06092807302b129feb458b5c85430b1c15046278152189c95b4a5f8e22565a23ec47d235d1af68d986bc9047595c411485d8c46217489f4a59a7b63eca52ac1af035a088a440cba7173a2d145268b98897b220425e4a5383b20892526c5ff25ad292e332939294933bdc73d4a4788f23a02453c2d7000e146c3d8870d0afa185439588a7224e12c41478015024249b2522cb0315fe130c5804a41a0be546a51fc69d000e426251dd0c5245928e61628bbc946f0b145df4a35899e554a519c32b023e2012518c57d2282580c9f483571cc62842068c0d11a191ae623b86b88fef0b1c3fb92cc90cf1b8ca3647fb8ff6219a28cc519011a3c6a517c12502b128a63588eaa92db1ed44b6445d82c61d3c19a845c944f1aa4796434386860dea512c329061227d2511c163066a41b2508c2d70e2258c232bc08d28290cfe3dd82d1067e0c741bb4209841206320bcc40d02f20314ade464b8c96195a457c5cf115d196e24a865a941b127c41295449417118c0034a099d8a235a503c4712c711b56329823b04ad196e32d87b721f21b5488f840b130927fe38687a885430cb4282836b20d2147cab241cba3a20a8405d81cb04e127e679e83cf1b7d27d63a285550a0a4144a8d90f7112a225c380870520f641743c995c70b821884a9a49f3a0ee0b1c8aa49ef84b609449ea94c6856b0acc15a8304855f0abc1824523a40a148c90449ed8cf61d142ad863f08065a0443488cf2a59215619a935c898f4d5442a94ab098d27ae28a812302a5279e0d8825112f92796345958293c714148a649a38d260344244845f11461524b0847bd800e15ec95146878a720c0a287c50f029646c20e1c1c3063a0b7488141c39346070a32ac6550cb64df486b804122de49ba0e1c31d02fe070c3de8687249252a42b79493282e4cf42a2853f0a9605ac3c287d526fa0b6c3969177022a2eb44ebd2e90072537c44f41c383860b6ca4949c38a6a14e405941c38f7a070a4dcc3cf1025265e10a89c28d0f26e434393ad01e11a1ea5487bd0d0e265c5d649c38bde016a343d4931372088407844118d0e09ca104c2091386356c2088f2703d23c1a208c1eb082108267738edd041207c46d08d5b1d9d273e4e18ee71dba08246d049c3938637140fe8dbe9387080c5794997932e356ca89445b87120e2c22d800693731b243de89b8937f0e241c580070912481a4dcd2b5282d26ce27096b89057155c41549a386361ef432e92b528591bce2b387530de61e124cccbf9181a300c2398bfa8d0f1a4c0038686912715cc449428d851a0b024cbce5f1cf5265619f96d492df049c8ce41c18382557c4b7499388ea0e3c21449858c0a41024bcc403067108ae16d822a860305bc1804975aa9e4fc439c49738b4616d437e491d950211dc53f42e5807e53542cf88c285730ae4172891d05ce39823d1c70d0f4525c623b8fee92df01fc0a848178b82205a4b4c555285e11dc929479786664c8222ec45b08ba19cc05d921f0f2d259e0b4916892c711dc8cd495da12624fa4adc7510f561e1a4abc32d259d25461b6884b10a2250e83d90ab1b2d25060b183270ffa0daa49fc5170e1a1ec48b6463189d218c486b4939a81e45d486a493788b2128249ac5bf040e37d2409c1fb102524ce37786e0926315ac21e4813804e204a497c50d09f10aae15584f8826704cc6f6492d800e43fc34f492b8eb21d6c84c933a923b0b9473e491b835e06c41394919ab1a2b6248bc4772cde4c12463d54f118d245631f8cea9227143447d86f90e6d0b3e1a182ce922301ac8b9490b82c633e243bc8770ed523ee2e685cb21590b3e167837a91f34044a868b5691ef16e40ef94bc91e7426c39494b8918f20942ec962e8d7709445f144e385ae40d20d1c12f019e068a26ac4b32d1109167c780068393598435d824503922a142ca8f01270e5b6cb2e8d6108ca121c392872917a2138c91a92e709a9091654296db270e302c1228d608d772a1478083c92db61d941af88f320851356045822a83bb158c0c041c9950a5974232944b09aa59840e48bad1e025b6c9c3848703ba302c60b8c11182a18fc2ad85ff0766100c27f838f20a90776b2e848709aa4e1c23281dd03923c04b6d84e3865a489c47088b9175a138c7db8be089c72f842ff86bb0d7a19ec31f8c0283bb0724b6d87650af2146c1af84e32cba043478083c917a2049c38882d71f761cf447981dd118e42441bf48f38e220b5c28d8fbb0956049cb7096032cba041c2b18579133243c424391050642090c059834b0a820c1415f44e3a1aa5b6cb3084d52cba410c7808bef184e2fb45439387090e2fa42298bea8393072416f9233244623e447d8151010a441a0e4ca8505be146c2b2808b09c6184c0458159024204340e48223035e54ea478c74f06520dac835926310a123be1f391d291d706c425884af11d523b6476820103fe34aa476cd1f041a3542475c62f226523a60fa92948c6f07d431b9294919713a4275826104ca0afa105c20b277122f62118c5e917708740e348af8bb21cf2455c03d2ae122a62e486c90c3921b62f4886c911f052c88e486d896212bc2e4927890bf15b421e48559fea553c856482f895a527a415c4ff2201107e2b6923a8837106c70c8f83083e3e2220dc41b1f2e107470f441b8836108c70d481d86de))) (q (q (ReplayFast.packedGroup 6 0x2a5c5488a9d0766129c27f9268a08b17eca7c843e9cfb0ab40cd85130ac60c1cb5f8465194643942438cbb1cfa409a81dcb0313ce2c02813cb5f13ce2d7273ecd5520ba4c140738c5d160202ec1c990a2997730cc4f38c309947328ca908a9314e232e66aa905d260a2a62651ca931536188c471903f14c6482c5384c0d8e8a41a453142ad8f7e0ab47dd8c271e6a290a52bd44b021e1ca40a84a4396ca469c61c42ad83361efc28982ad2352439424391bb13d71d142ba8b0916ca30e46318c6d0232058c2ad8403222a54cc6aa42f7a0762c22156c7bf1541066e3dc82ad0ac659843df8c0d13d64584952810d020e0bdc0cd8a5d2471066eb30856322c20bdc4f58107021a048c9f192a50a2a486c0b4965d08ca295c0cd80bb06460b0c183947506d2212cb22923901c2290a52bc9eb020e04349528a572471303615687bf2cc2320464290371f762d9c6068e6315553036b2e938727be121c6068c6f18ca593c62c4c0d9916328c64f8e7d19351fde1b5884b2802420c64542ad8f7240dc60682ad208a1ecc2b18169060e409c9ef94452d665aa465c8d010a0e060407f87f720bd32e618390551972212ca87836b058e2f04b718c28997321bc83d8623197243ac65d5027860e409a82fd0f3194d415665f874f20d243cc651502795aa2ae655c874f20d2409a822cc0d055a1efc1838cc70f6634743a7903ba0d243cc6134c0d8f66303481bc3132db530366428513055a40dc2b196bf15464f7c8728487174330ec194903b17322e746068ba0a077428c40388e50c4631ba81bc7bf19010ab63dc8b0a85570ab4155503582321922817c0bb2b5940ae2ba870723de4e3a3ebc7d708cd409e8798aaa9f63156c83249338ab6317a25ec559097920462b18fb109ca1642015c02b040e0f444088932959f028c773417582ea2b3a2fac0550a3617d27b8c69d000e06c47b840fb81f60a3a804c03b118505c609481709fff05a4b164ff780264aba7f7c0391df64dfc8bb801500ae24bc29f901c9fc715bc9fc4fdfa92e508401c829a9fab145c8894f038ba2554277ac169282d36ce01c8f028be736cc2f98ef49f9f02646cec0531b393b4e01d94aa9b6717cc6d98ed29f5b012cb20478b8a6e1e2a7d4c53723ed3e5e29c92449f1f00fc0bf4f7f8ada54ba505c5b3071628fc5054f7581ea051c08a492f895a24ba7b8c2650ca93d9616e837c9b6707b46d94f278de240ba792c57f1f9d3c6e8df8fc2817316ccb1740b791a60af2001c0b7000602e2786c71105c13c1e8bb93909e0745dc0494da78f06553cb0d429b82d60452071c739245a1c343ac829a812f025c04d851b2911016602c80e28467207c11945f38be607fc0f48da694170e2450543ab87920eaa767c0511d9d1b0e1f986c29df7052c5274ef783e6073a2cbc597039d3b9e01593b112653b2e47a8c268d871b0c7654ac9a6ca4d6a0bac17515913b8e0138ed9a01e53d49dd4ecf81ca025a765c5e9043e457a762c14b02fd224644887e29d872c1c1638c249123207c4484ec1a32a05bc962875f26964a9a72fc74f1cbd37067b28dc11c1d01a60b480688c93058c3244ebd885a28fa759d1a7184d03f607e854c9a9f058c4454cf1a85e4ac48514cc98ab6571a657cb870c7e2e425cfcd4f173d2dfe5bf8caf199233c25d4ceb319b60c9c65e4b7f971e2ea41948b7e995f0cbc19a8cae9d730cd41978cb09d670cbc19a8caa9d43058ca7649159fee4e72300c91519ad16ee35885bb0c013a7e3a7889311ba2152740c1f31d9d1cee16e941a85930b2439d42478e36091a73fc337279132a6a008ca89cfb43ac87d88549cf332ec65c964f197d398e8d38c3a927318fc62048fb8aba144c49c88fb0e793986afe8cac9cbf11bc291c5070e0e148a4f6c46b13d9148e33d83b30a45396e1a2930301c24cda72ccc1b066630b2723c63f1631390e0698b7a891b197c2464e1ba4de096a6e7c3ad087d36960058da4940f19ec5034dc188463dc26d8c1d5082136ae2ea93809b4b103491d4d9588de0ecc8eb91a10899364e284855d215a24e47fa85cd044d0a06193828093cf156cb6544ab866e49fa0e2c035038911860a584aa88b7116c2304935835a279a3f4c53323b513ae27587e8926700ac49a479f8e1624ca0d1c35503451a26248879e8d0748bc34186892c66001c82044db817e136a228c57d08a1362e2d3967887d3166c1f443938e9e0e4a342c70f0d0936063d893089af71ec489344ab829a12aa6aac33523b935462bc91172a420c126a0d01307f918ce1ab90f4892f18cc24b42fd85fa2152495cec510a1119e20184668f4b43143d4478187120e2c505465592561e92324c3271009159e37b84c50ace1edc32487570caa1e0269fd4eb28d934ae09881d70579056e7e8815b0b71349620693a89a3f40141694d0da34e30da67cc5030b11119e23391d699d74414a9d4c1785964afa608c7b1146127ce19689f28e271c4c51f4bfb88d22fec98b45f18c623f542f884f8981b4c6c9ae4c078e22143416a93c2980712b49ea900097f748742c54bf988e2317235cc63f0d712fb61638c2a90f319ec43c4beb800e4ce22b9c57324992fa616b812721cd0be6197915285eb11cc89a42bb85ea0be415d4b458cbe572251cca3918492bce16b87110a36578c5084ad18e2259f2327c56b0c9d) (ReplayFast.packedGroup 6 0xe96274870f0e16153452594d71b9d064e0a2814b0072001c388960303260e943298d250049194e02a837f29110e9601c88211d9e09a405793d706fe09de2a686df29a9025e88b80070a2a158c3e1805b0af2410c0c0835d0a8a05b40b58821288609dca258ffb074a1c7404b42778ac606042a49117000e016ca218277087e00f41d691070b36167402a869f04f109de12686531a4e09da4b7c01712730c4c0e449379e6a005e55187bf0a26005caf4830719462a8217bc0a92715005e49b805b0ac6005c9009447222e0c1c17b8c0d21de308217bc74505ed24deaf4830715722c2a46ac69b269121f602980571fb100660c081292239005e0b4801700325a9200bc1692d4a3fdc004801700a23c6a43cc7bf16412046355913e8faf4ce4076419bac520394408419392de547a0a8c1631d3d016e0c987b920b2066c62589371d724f7c0cd90590f661efc2b196bf08ca121c02d82c302a20c1c0ac859910f218fc2ad8bd50626539c3b888cf10062af42ad863f29ce1dc44678fe70fae27b45ba8b890232058c96f4879926e066c82c8c408b33312c62082b3189a30fc6218d3f11990ace67487450b3105461598cc102a119de2ad92c7067221f429488d50ee105665928b2316322c6c4f6867682a3158cb5f848708ca159428993df060e3eec8f0815102b20ab407f817b021a21e4a73859912722e1c5c48b85195e25e249cd4e70b321564253811712721dc44678fe7107e41ec401816324d6065c1778c87080202ec1168a1f0166462a49bceb911db158c24996be90f333cc6738cd119c221e466c4803996632ac7309681195916666748c5f0b32337233bcb2516462c6458b8b1d08a62c6a2ccc67b2c4a41521c9c57524cd0ace28a921a855f19dc2cc405b8f66016a154c9370139016e02d819383361efc82c8c4880b72db43dc90590326016c16a82d71b120c4c2b196bf08ca1cc43918513033615e454a93df0aca121c07380bb07260acc127889f189a0aa4157901511da357a159c46505ae0b5424380e701760e4c28990e527be1cc42b185791cb2313480a8a57195e0acc08c8acf030205740cb88030d4e1a8c33d8ccd1b752b3e0d6803f05e24ce42ce94d725f9200e40388e5100621d43c991e50e8a1d3c65f4a5788ca121c05d839327be3a141378e7714ae1aac33d8e471ba9295e6ec820d1f390e4e5a18bc5179a325c5718bcb02320e4a02dcd8906261efc82c85632d7e064c398851303362a5424390e514ae5314126824f01ce2b3c5d9805b113d2b3e156835d044e31341368d3f1b9a38547bc8eeb159e3c5a52bd0590f7e144c0cd8d8906262a5487285632d7e121c2b293df06ba064c39887290e46364c1708a5717660ab41ae80e7017639640d680c50196418c0c0815302ba045c7428caf032e201c4728c8719e618fc66d4c87990e45148688e78990f32446478c871d3e324a742cdcb1eee08347994e5984aa097c44f4d938a2643942b293df0ac615e416f935701ce39641248211037a06fc6c98e850302441c2a290229d0b05ec8c98115096617c62f882729cb34d6412a4e47963633360358ccc9b13066cb664d3f8cf6310a66acd891cea081c7254c9796864e945e2419383262db682c819b157b46ec54a42b39c8e2c8a0c9d0591a7e1ee482c819b189a41645b6835d0ac65afc0c9857907b241643df819b06421c4428985630af20acc1278cd5180652d4a628a952b964f7c073873d279622a2159c563030241643df819b06421c447dd85130af2335454a80e70196098c13480c504aa413c0d6803f259602da0c9d0590ac65afc2328b6d06ba3eec191819b032632c45c88b2302322af424380e719c202ec1c94193a0b21efc0cd8b6d06ba158cb5f83210e22325c1278cd5296a53140c98fe5057a09a40738a948327119419181170566088c54a93df090e039c45480bb03262f145a18393179533562498a94992f41640cd816b0a8a1c442898579192e13e454a93df090e039c18280cb057a53341e34c9788ca0c8c08b8a95090e124c07380bb1d1218fc6578cd5072632aa5b6d059033633045b6905903363134b2d8e591d090ab615693a1192d0bae1758cf29d7341640cd8a9496db2db482c8d3f833633061898bd48faf4f7ca9b94e919a6336c0738ce3260a02ec3eb439382c60e4c0cb4b7596ea2e1c5d4c9ed17112dd65d489ed19812db682c819b16d90bae75c8b90855b0bac1564b6d96b230b462683351d090bf617e920a855b2dd45b6422f8c7e417469f8e7c8337417c9ef82ad0ac6066c3df87b30a26159464189df2d7e316c8728465090e319c638855b0c7e100c1d9822f161a42045b481691fb6060407f833918f251c406180e6845f295c11750819906319c6789061987a0c4c5f2505f855a1ecc5524e7d90d64174a8a42ad83361efc1838513055a0c4c73e91a921ca121c5f08bdb13ce2f6282ac63f199139f6af482ad855a3cd48dd8e7ca09f300ca3881ad03620952291c745197630849c788dd20ba4c145808c4f0a46317273ec19b055a0c1c60690f315210ab6156819b060e39f4b2e8fbb209e4e1c2438cbb204e30849c788e3207e529cb214c21983e279c610504f9cfa066c7dd851314ae0ab418390552a4232e45ab8b55209e2d7265cccb91525413e9c7904f285d41565388a9b13ce415488b8a98a0ab)) (q (ReplayFast.packedGroup 6 0x121c232819127be005c18387650b3231220c8c8ed0253005c3e18a94810f1564499401d8f721f0c62580178ac6016c18380170f7e021c9ef801d0f661ee428985652d7e439423284870252064403f945703b208bc07f8c670c7e316c33b8c78845f277ca2641d9a7be01fca2b856500ca33fc52d8d171a12344ca268559071e13fc07f84bb10f6550a0c8c017003a1ecc586415b9022358a094c56527be01940c88d0114ba2cf4685944d011603fc0878bcf1a3217fc82b401982d200647e1401d810e4f7c3df80170ac61f0c02d80650af20c1c00e876503b204a43d985132d7e4394232824d236203fc0bd8c0302b60c4c633863f045e39dc3ff87f502720d945b493c71879056e043851321ca00743b2805b0f86158c00b93df03b204a43d996bf08ca121c12691b10aca04d4183832116a6056c08c8bef18160b1c19585c6849b2da4126831318ce33c461e424d8eca0c1c190816f030203fc6058c15180218fc33b4249a2fe09342a48009083d04a6043948f00b6021c0cd832302d2076400e8135002e158c18396bf2d6611940728c6703023f0c01c812f02520454117884d17da0daa0ecc7bf002e1ecc641401d802e1ecc00e41918f661ee468e40878f66021a057ca35119d021e00b8aa4803b1ee464240178f72005c00e805b00fe01cc04587bf0aca021c3e1830703b20c840c880af27be4e1c03f94572cba121c232808b00ca32ec12789e70c7e31444e08c69049219da127cc5f176e313c62e85ff09fe2172057d3df270e515cb2e85150aca02bc388960320860b5c83182690472095445788c283234f7c9c3807f28ae5974243856500ca06441278c3b18ee31940a88c6e849f4f7c9c3807f28ae022c0328ba312ca2204124c0ff289906466638ba71a0e344467e8d150e9e058c27f838f112606420ecc939003b1ee413882770f7e021c00b93df0ac60c1cb5f8465090e0ac400e852313d500761588745060e1f0c04387bf04e209dc00b85632d7e121c127805b01ca119428983210aca4f7c2bc8711056a0aa47fd879b10fa02640bd904f05aa300c47d87250de21be44f5837f003a08941248275016619cc200879311ba23841178875165650ec593401d803a16a40ec8255048216e21bfc37f02c632ea154c2b50f7e0ac4183808704e209dc00b85632d7e121c02d85130aca4f7c2bc82a9030205744f5903b06ff58dc33d8c5d19e230ca15ac7bf05620c1c0438277002e158cb5f8487204e2d92158c0170f7e158cb5f848704e209dc04393df16162e84640427184ee005c3df856527be158c183816f06265afc2438181206e056c138874520d230845f0415b80b600e4289831302de158c2bc8711055212b424b887d01320b5447d87250de21be47708225056a076418282b102b50aa6388803922ee4b2c97281150132008425980f505aa0c1405b427791da005a138caed15de279c57a424f8f1a0cbc1948b7f173e2dec4f38b80849b45fc2a49189001e107a05cc7930f2a1d143a787071915021e02d8017012e1ee42b185952d7e03947e1812902d2060401c8087022a4f7cb5985790a26300c09783131fb65114003904f047209547fa940f0dc61194183824d0a4602e47d88c26849b021c189801700b6025c3dc85630b2a5afc0728fc3025e51149ef8c8118762c2c6148c591cbe31ba05cc52318c5021e3dc8086812f597407292a4810f005c3e1916b0641005e3dc8016810b1d3c1774017802e016c05c8079126e1efc4b785790f86158c3c68515010e511c04b8085015e05ec1ec95210642597412681ad0492093c9f8906305525172126c0170f1a25bc49b857900b61f0c2b185150f7e021ca23809706ba02140a580b900f205ec1ec9521064209c403c810f0296093412a81b10472418a138c7211dc2418c06c81938472517205cc017126e1efc043896f00b60c1c2bc85630a2a511c04b9521015e09dc3c68b6b16ce1fdc55582c5178102161838017126e1efc4b7857900b61f0c2b1878d0a2a021ca2380972a421e6c057819302aa014c923835d064259744778271010a02e4126837e8173158c0d693f1037e441c05c873c86ff0dfc12a946b1972253a126d4b5049a572c39e86131ab652fa1bfc9d913b6441a138c27104ef1e345b58cb916ae2d544118b3e84e31e345b594751cdd09a6a5a94c52b9622a439e419380b615e42b180170a2a24dc3e1878d010e511c4b7809706ba06042a2872305be59740a484f908aa115c2fa8278812f1c44093960320860b5c32994dd02f64ef49eb84d504ed021e3e187bf126e005cb2e851500b615e41838007012e128403d83f307c2064c043814b028a05ec1908269154602bc65c902684d31c44b01873d09f2418c802854106fe2b4413493a8810f064c00b965d00b61efc04b84a107ce4d9c1f083f300f6021c1e480070f861e3449b85150af2410c5b5835d04e2491c39e8973220d09c60a487230e5213e46ba84d51a6235bc6b386d70389064e00b965d0f7e025c25083c906263c0204bc78d0f7e24dc00b896f012d02be5218c26812f445c3e1965d0a2a158c02d85790642025c01c814b028a05ec087810703262dac1ae80af1a4a043c0a580072886418c02a827104f208ec34f859b0b4e1c3c2f49676815f445c00385791042007411c80af074a579421f86651a7a001c2bc8d510be1) (q (ReplayFast.packedGroup 6 0xb44548813f2ca20c6411780e10a0a0dcc0ce879715a50dce2828555033a2a9454c870706661eca070c2dd0632067458483452ca258a40708a6e845f2224549419d82d21ed40ce818483c329d4acd8aba827f416416e82d111120b0c0f0949701fe08bc09f8b0b06e632946458ca725c62dc21b9c37316ce432c63e437397023314acd8cca827f525c07f905905ba0b0c09f88ef161108bea4b82dd06321fa416d82d10afa1c343da83790ec256649c18fef1faa03b209fd49701fe416416882c306e623cc0f082db292e0c6444483bf2b3203b42328761007201941b980ff20b20b0c08d822f068e30dc63f914511be436409f85010a0e31cc4648c54845f1554282822e877f0dcc0f0949701fe0b7418c905905b60b4444482c306f21ed4391873311e603fc161811b077e30dc63f8b63228a237c47190d9207e590c05d80e700ca00e47f7813f1192140463943bf81fe10b416185550a0a51ec1df874916d21c1c97587eb11b2034cabf43bf858603fca3d811b0fd225545c183bf01062de44bb8b7b0f1e4ba48b343bf81fe0b0c7f78b7701ce01ac2ff8479097e390a1b9c2dd05a22be40f082db292e0c64444842d06e6566407684650ec200e4191905905ba0d1c583855515f61d245868ad90e0e4da4a3e8aff09fa2324582437385a20b7482c83790f6a2be45838afb15b21d242aa811f0662058c4948b0d0e0e45149b488e315fe40fc0418197160202ec4bb80ed090a2c0a0f0c2dd0632416416d82d111121b840f08373068e29b448294210daa05fc216853f0a925664ac282f10d76099412e878103d2435c04d8db3270600e41df41e1a0b20b74168888911f629b40f08905920a327c6528c8b194e4f3c5b84905920a2e9466291a71a35241656a959b14f523ee18c87b506f11b8616e90590632298c161817f01fe1b8454f43bf877e024a479cc2528f62d52370d47b14e1078618c942102d6152c2a4853f02fe2224168856d051e519c16e87e905b641cc1bc842d2b0a1c8c399873105e21b84b63825b1496078400489d683c304540f090bb223523be5b2947b18f523262b4842d0cf2142c4f7882529562412041c56d091e020a453d44f1f990a3e85292f9051d07fe66a81ff1b0e08347294893808219da0f4c1e91126592c74041e9912636840f48dae912736fcb258edc911710cc12d488985a20c32440d5052ba600fc128430d86760c3411b8ec090ff387c3b48e2290f703fca3d4879a8f20c42432c11f066e437c86841ff99aa08040ff8d8c90bb141408c9171265520b628281192b9a4caa3fbc00701a61fda411c47712c64d94afc46758cea4152410c2472a552046a0090831831200e5ab8b55074a2da23fdcc832106309a344c33b0d111fde2d08a0a8fd72d545af92eb08e24c923dfc39709751ece23b93248123024406047a588e64d3a341c51b0d061c34b1991370b321cda3cfc731113d0f8e39083e28f371a8c7a14761ab32039a349c70f23051a26186837681c329a4070897714d513261c688c883b30764264891687b31a2423b83d88d132cb42388b2a8cef3fd470d467588ee2822332c7510f5648bc3c290a70e7107560ea82610f49194e235940a8c63009c80740638262018a309c2d715a117d63858f2689d713c427545f1802e19d22e3c7530f3d166630288a689a31a24268457386ae23ca2a6d24f211514be194882289df13bc31845238e1e362a24bc55317f511563b9873c889303840039238883f1d8493a43d988d22cca159c32f05650e9643f914486ff47248e5923701a61a4c0458fe9116209d215ac4ff066a1d142ac811f0e0e129c2ba82b52369082610493c1139d0d96467894311ad0b263e08994856b047c253816309fe0ecc26f852f10021124b2142b390961fac7f3907b0a42147c9ff42b1ab7621441b642ad8dc6448a154c0d3111102be3719095015e093213bc2ed099e0474416824c84e313f466742699dfe3b1c1018da8849f1554520424d8aaa0932068d6d709ea0342126d675265d08be09f90db0b0d07662ad888a8173381405c8f4e8337119482b41918a0e1fecaa1415b99e22a4a0acc32f14e104a66e88d830846376a05cc4231e79025e71f96bd1d7d016e388812705ae297c1a582c9057d005e00b9668803b2dac1564017860e016c3e18017003a064409493df02b25984b2e807f012e119424e848728ae1ee46608c490336056c04382b3094e02e466d8ce31a9e32ca05cc15b0566066c05c904301fe310431f90550cee32a4467415b99e6056c66c419b970e2e4c5c28b891716114c5c84159a7be158c3d987b910f25afc2438158817331046258b5918924154467907b0171056e6588cef19ce33840a88b908173434460d401d8f6604a49ef801d0eca04d400b85630f86016c0328579060e06443df96bf0a26119424381d90f3605ec601822f0642539c05c8c410ab6312431f8771119e235c437880310ca058c0cd8cd319c6141c2b9815b2485066e0b1855b29ce18fc3b888cf20f620fc0c580e5090e2dd43c980850ce608b413a85a904a902e62b196bf090e04d4620855b01722e3c5d48b928173539c2bc87650ac6300c9ef879b2d7e03942b2819b1fb63f0c191904f025e08e412a8ff50b52503c13a86e30ce61dbc467907b01723132117c0170f8633020ecc1290f8600742b187bf2d7e) (ReplayFast.packedGroup 6 0x58c0cb84450f9d0b6e08f81630f9a117216cca5903910b261648a8705920b64a158b4885b307242a882d88593072416482db17c62a24a15907f16950b6e16481c90ade0c74955933d16950b2638381c1039213f42a88333264a11dc2388a8517b22f6c23d8bd683832a140e4855103820b245f182db05a2507c1a087450b0a225c82e889520f6520c18387710c722f4c5a3927310aa3dfc5ed42db85922f8c0e485510382161444a907b28562f448688b46859307242a881c10b0a1e343b280e9063a22543dd91d906fa0b444088b4683830f245f081c105921f040e485510c8e1dec16d9271060e0c741bd86e317c60c8c1b290328c8f026c5308a8b1b1d0b26164837fa8562d1a164cbe103862f8c0e485510f820b24a51907f05b34a7c0e441c185ba2f8454281c317c61d1434d83c9039213f42a884b5094e160416c941f03820a5419b870724d20dfc46c83b313221e7c4cc41c18f82146c32382c91dae07041048bac8f3f15b424a8249aa723694039906304911a6eb2c8b4683932f7cb66879f11f60cbc5ef96db0e8a005c2898f23150a23b48d48f0108ca121c0e4869b11e63024607855b080624145fa891d861234dc35d49058ac6005c9a648f39e025b6c5ed844d865e1d14226469b95ea2bbc4798aec88fb1a6c23e444d8cf60ecc3c9963711c214ac43a844c91f72d1c5ef88f7802e158c99e479f97ca46b45ef45e78f3e07a22acc56f12bd013e3a28501094e0b1c255902b1f0242748e8804f0bce0404081816129ca4e6217bc745065e156425381631aaa576418486bb2c6e210417b808486e311c4495837091e75b6c4f6867b119a2f72477c2c71f0123260f0927c918f22b489d48b78aaa0c244a046bd8dc61da435e48478a0a4c8408d82c70542588c8a2836f02820c2c42393a2914f1554a4648899fb60ffa2a6c47f247a42e4020854c8fd70ecc236850302324d7c9b9431986320dda3f4c10f28811e6e0d892bc8e371c6c2d382bf057a0bcca6a47819e8a3d447d086b51f3110b62168f3f1e8e1a947a4442d885a1abc3548f4c885b1e6c7a043779f1a1ab43598f9c86331aac35a8f92827f019441640f78aaa1d141b2876a81c303dc07087c1283903de07b80e10f76507207bc31901c259c409f80e106fa4164a4b87b5085a03fc1bb94ad01ee520c3f58c7d0fd215a40c4850d021606144f7843701da039c3c0938d266652aca0948778a6a54f23f5c0f701c20dd413294291b5609423f4cc7f18f631cc61b8c6116c630940a890d118d623740698fc701da4b1c2428c5486ef04fc21680e106fa525c1bb80f70fd215a40c4850d021606144f7853f290610dc3f547e981ee52b41bb87e9027e03841ba8323292e03fc1be87b503c2520c43b85050f662eac5ce8b81174e2dc423b96b490ef07845978b15167a2cec5888b3708ee2bc207bc37701ed1fa61bb813f01c20dd4191949701fe10b41be87b501ee520c3f48569031214340858185086e27bc29f87eb81da039c9c694130e3a1bc446396c726651fa62aa87e90f662da45ae8b650e8a14142aa847711b21c1c5aa47e9961a2c045848477160a1d142aa84fd11b21c1c57c40f7827e10b4a4b808328420d1429f854901ee561436a90d70fd206241ff84372682039c9bf8057125d1fa609f9497284203dc07083751fbe0454073803f2c7d0dde09f842d292e58ec083843706ed1ece28295b92656046409d889500ca3f9c81780e68f2f11ac329867b116e1ada344c6f1041d0036006802301f202da1bbc13f01c20dd4823837701cd10de0698bea86ef10b4ae9823904c609943c09104810710dc0414345870e42e4003433f8c1608a218dd4132b9d04fe09f87bb063603841bb83450d120cfc94783a387462a4a28fc51f1cfd04fe070813f0632520a312c62511ed178e38285e323d50ceeb6492c6827f416409f8a90861b040c08087ca839711dc424413f861a31f43cb830d027e2d8c3a283191a1a0cec11b93130506072a09fc30d027e31fa186c797061a29c2117c22f20e10c3618687b3027e566c642430d8f6604fc186959b121630f23d9c7b3295a04fc3f447b386320384a1194ad027e0c640708a63155a1fac3d984fd153a4d9c838950b070e23fc11747eb863250840bf815d021e247a3f4ce6319091ece5508555154a25c454c413f863204fa3cbc31901c259c23c7cc851852566c5b346e18c7e21dc9ad46bb8aee3a849e340ab8aba005c2bc80ab1806095a03cc079145d178e2f184de8d13038434446938a2e1a4a09fc96d01c30c64070813f292e50b40b582dd05b61eec87083790dee44743b04677843612fe073953b01a6001a09fc0e106323bd409f41e18aa6569a09fd05905a204fc16e888903c10efe3288fb921ae57da0f0ca9f03c20e8e5668aa483c329940f08aa686e711dc54c413fa51e038618c80e112c204fc07081e706e6525c18c82dd0f8228341bc95990ec203b401c849b1fde19dc77d871f282645da1b9caa314e2416416e82d101c22224a488a63155a2a7cb508a6515763014553422f821e0e8c45340e18632222416882dd05b60384117965128562f045d88ae1175e41645de85550a0a24742c3819d112a41ec8a28bc2845f038409fc88905b62f0416d9059177a0b4416e82db15c22ec45d7890b167d038609f942b1546038482c8a9e81c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ecc1544299913a546a0c1c183064e2f4a0c1c32301de596c5a34105ad823eca077ca8517a203bc5ea81c90a0a15c408d82c7020a3ecc8b98895113222847f3883721b2214c96681832a460c2c1958fb52ab60dbc0b081a712fe0a7a0d3c1a703560a6214fc049020200a4253811b061a1f4c3f780c19036012441b80c10682221414f83b71ded0d06419881b0e061c241438ef705310c460d981b1130e1d74181430b833e0abea478b46830707240778bd5020a14147d9889921b24b3407f8be30ade51045a381c90a0a2f547d9889921b24b3408082c7023645cc01488951fce4ae447a8fb52ab60c2c0b0804906822112082c0ef17aa0b1c08d819f039214145ee8569055e04140b4818301fe04f486c88992a3616245f1855327ee26344444105968e2f740778bd5058e046c0e48505065656e41fa814100520c445f1951b20da22540b0815f1fce0414aad87f100920d064bd897f0f8d0c460e480ef17aa0b1c19582d9a27a0fd2157c569033e03bc5ea81c90a0a0abc96680ff030e05740b7816906220cac83682d8862303bc5ea81c91696548c16cc4c517c50abe0e487f321b23f9c44c951b0b122f8c29088731f6a3bd40e4894516a219e418a8b4c833b126cad940ef833e03bc0ce8b4681df00d45f280ef17a20b645ee80ef03920abc5e942d983923ecc44a8fe7242e00d45fb87b5068e0de2157c90b17c61bdc3d7419f806a2f92077c035250103a6159832f06d500d654280e9168e072401a8be30aaa49f40cf8bd2806b03bc01a82a9898a2f720cfc0ef006a2f742b481c902de4bdc5ea832f098a2f8c28690bf0dc6563c828413f8eae1bdc9be8789204249ba077c0e9168e00d45ee810f01de04fc0cf81c92b360aa44be82af07fe04c45e842af83920d144c493cf131d0aa609f803517ba15a49a6419f89ea03a401a8bdd03922b5c491892107fe04c40298ae7234e2ba40b7942115da154c95495d10a06119423b8aeb15ea1854790413f806a2f740878ae501d22d1c09f832f066a2f541878bd2827f072428280ef022e03fcadc813b00ca25f40cf80e681df03fc0e480ef027e0aa41578505023256e409d82bb80ca039a157c03517ba043c57242a981d22d1a09fc0e9168e03bc01a8bdd021e03fc0e4832f066a0cdc5ea82a915d22f9cb68831d17c6039c2aa813e855300d45ee856902de5852077c0e901de0c8c0cf81b303622514197833517aa46544c340ef806a2f74085811301de10da0cfc03517ba044c085843681df00d45ee810f01fe03a40e48921128a566cadc831113060b0c388945a81d32a14b56803517ba0724542878d01d20aa42828169025e03bc0cf832326422f42077c18b033203ba154c169006a2f749b68ae4846305a4981800717f903be5a3898112fa03264b380c8806b08c401a834d055203bc5ea81c909fa15442c4889520f60abc573938f05b10abe1188035069a0d02154cf35006b00d45a34231846200d45a381c909fa15442c4889520f645140b491ff17a108c60e4803501de2f545a5816904622ba419991ff17cd08c601a8f35169504de09b83d4806b07242a8927d17a6072427e855101de2f542c488971f8e41d401a87450e9a1d2c5f191a501fe229425d86e30702171486787b712f61ba45f082af117d00d60e484fd0aa24aa45e8803501de2f5419781c909fa15442c4889520f61e4438087050dfe135cb0380bb112e417483a867324fa25fc154837b060e0c5c8438be30dce1dc4118834b2a0e39945d682bb024e44aa1bdc1c909fa15440778bd50b12225483d832f09ae0aa41bd437f841e51dc22a437b97aa0d2c74142a981de2f540e484fd0aa2162444a960701760acc19782c305ae0b541b78ae5175a3edc42e82a9150a2f84032912f17ad00d60778bd5065e072427e85510b12225483d87910e021c1426c904b02be058444c8861112e41747e3960720ea4b6425c80ff006a46945f1876b12f618842e1838109fa468c26d888d009222cc34086a50d4607041eb8398868307240778bd517a20cce27e85510b122284429889921b2225483d8837065a1c1c423879485b713f42a885891132436444b886b06222174081804920a61f2c239838f0fce02d421342c9a0ea581c339955c85530b2c48841c189fa154437040ef81de0b440e48551038249f40778bd3061e520a115d6c9105907060778341168d03be077830f17a21c1c115889520f6070416482db21a2489c8f583230ce60aa4199867b06f61f041bc437ba8562d42199d42b169d0b6e07782d9a3b22f8a164cbd1039213f42a892a9168e03bc164855917c50b265e887070456225483d91eb01de0c3c3398e5b151a258433d8a8e838307045eb422b9f660722077c2d905922f440778be10e0e07040e484fd0aa212d4253857117a6451419988e3264a065c5a385a504562f5a077c1c1039213f42a880ef0b0e225483d914517ea2fc424d837a81df07040e48551094e15c423280ef17fe2fd46079145077623740e1932916a1070e3a7870705b503be23281c103862f8c1bd80ef06fd08ae9778619011e08ac996922081df4514471903f11ba1d142328707039213f42a884a70b0215c408f959b02c649a4b218887076202ec200953101de11744cc808d15dd0dee0e48bf117e64ca45a5959b263a2ba216cca8905b22f420cbd03f023e) (ReplayFast.packedGroup 6 0x31dc632881508e6423c752816329b20a2e61d8245862600d210cd39b18ee119424d84950912212462c8c6518de22541c791fb10de01949c241c3aa0200d2099c2dd000e04ccb268c2913b20c2c79a8b6706ea0df4a0f8323068e30ec64281c30f8631f20e1d14511c6237c46e87070e9e047c63b84a70aee4e6c27e88d909be11940cb83b1038631ba099c007063a04ccb1a8c291e6a2d9c1878c3b13b24a1c8d38c848267001c79a831d16ce005c63e830f187627649cd92872b45025e282811906560b1cadc814080232b2435c40078b6e240c3fb801101c20d14157828b000e15ec1c385af0b6616840998035063e19a43e2876312764fbc37e8ebb1be23aa404b88bc826716dc48187f7002203841a282af0516001c2bd838b0b5e12bc2d08fe3062619a4a0c87c51d75008ea828034802316dc0088903004610dc0998293070e16841a2828b0b5e19a49be817f01ce08641688e830296573a10cc903051604cc2db817f0fee001c14983450b5e168433686692c4209141c3937d01c215ec12882191d060d749f495ce8527240c14583450b5e168433686692c4209141c3937d01c20abc50d8a19142a25644fb8a1708ee212444a907b0b6e0384481800700220e2c01183890fee10dc5108463066a1d3cb574257ab9200d2099c903006a095c0bf80ff052604cc1678e8305a3001c008838b004616dc1c4843725a90b3e0708903068a0abc1458007070e0e2c50d8a19142a18fc50e937d142e48fca248a128527240c01a817f04b6004401185b70b4219dc17842198b420bc416f95ce826700d40bf825b070e168473b8e9502660d9c75d8e890e520bc416f831a82670e1c75380e112060d14157828b000e286c50c8a1508ee0a4c099858b090a225c509905d27ce4df410c8a1c855f1594481428b937e240a12cc7450d190866003857b070e0e2ca0986e30ed61d0c3a4882f02de26aa070c0e10069072600b9202834351a401a419f863e00d20cac257006905ee2a48539091610e2077c259006b00d40e480ef02f62f944be89811e6a2d1c0cf8bd1250e2f540ca83172bda2f4c47a8bdc832b03bc0bd8f35168e067c5e8803517ca25f44c0928717aa0cac386811f060e07245f1832122ba579c5f08bdb08e22a14afc889511423f9c429819523ce0db20cfc19f17c600d4b318be4833f03bc01a8be50eca05ec0cf832105ae049c38c834f057e0a2ca8c8be121422f5428d81c90afa26048218fbb222203fc5ee88a50dc61cf410c95a92bce3edc3088d330609067e3da82ce82f7067c077803517ca2b940d0835f0642430c0bd82c706ae2f420d0cae5006a2f94386819f17aa1ed40d082d106850686077831d17c62f4c01a8be503922f444858b4721920d240d080fb1cd105ee3d5856f01de0c1c0e4857d0ea21c34861922f0646421c5ee84ad0dee13149be850d122642a4089817b0e6e1dfc21792130c2a49820cfca85006a067c1578be4833f067c2b4856d17ba2b940e48fb3112e4174077831717c60c3c5ea8307006a4ae45f2898117a22f64a8c886317c2219c1bc419f833e0c444318ae501de0c3c5ea830703924ae45e84311862205bc3ae87bd15ca0de60e480ef062e2f8c2aa932b1142214c183830f17aa4ae438687b112fa2f44a818be12a1e2eb434a834d85aa0dfa188c6e3069a0c440cf8ae502de1ef437180ef03920c5c5f183070a0a093c9ec83232d1a1b8c0778307062e2f8c0e485552656225c82e876d0a0a093c9ec832302de1c343d8925f21362f7445280ff17c245fc939434d81de0c5c5f1830f060e00d40e487432142093c2828af6862300d48248be485530b54abc40ef806a03bc1888be30ade0aa41bc8af7225a0d041a64379806a2f941888be3055215bc3ab91a502de41c45ee81c901fe229437187ab0f090d363d5922f12b643f486742a9950a00d45f281c905520c445f1837917ba3ecc44a8fe7069a2f4c90b966317a10d36077803506f60d3457b437b86222f8c1c8837b1e6a25121c8c03513364fdc4a3437b86222f8c2b78b47246251021bcd367070e0de2188c31117ba0aa49b38387150a0de64be830a862303bc1888ae4869b523c56b4311950a067c3b2834d12fa0c421a6c4b50b4216bc0088387000e0d1429294190cd614644c78ea7071e262a188c31103925b24452431183923ecc44d88b91142214c0cf87650dc605fc918810d168e1c3442d851b17aa0c44b188a810f623f345f0942124e62f643378e9508ee3a241b386bc8623072416182d705be22dc5e88bad06562f4c89d915d17c10c2e0c4969a855303bc57241838ad20aa2077c03517ca03bc0c1816f05c60724282834f2a060c4481694c90c6a0c2c1a0834d0a9e15a42b78589113622e41bc833d17a90de65f195030ce61c640e4898117b254645f086b912c63edc2fd82d524f657741bf434d830605bc17183110eba03bc1a781350f7a0d34009800b0722518c7f8434d830605bc0e4834101de540c1a794c910c614142f584ad11962f741618fb31132436494c9130868305bca10418381de060c5ea819f0f6a304a154c7510f565b720c1cbd3030603bc0e482a917c65a84185819e85532f4c01a82a917ca0b0c07781c90616046482d8fe7112a3ecc89c866485532f4c0c180ef033e0aa4185d0b1168d0aa60e48119218e416c07f8fe7112a)) (q (ReplayFast.packedGroup 6 0x269c10489df0652003c79a89270a0a0cf414c89d9001e141418789a70412277c194874f027e094c425884f10a241ec86c90ab09ae04f47d980ff098a2712129c1b1035a0dac18382530069082618789a7027e003c10483131295082618789a7027e003c0d685ab063a276418f88b7124e0b0c3d896092c0608244b5431da28e04fa189c3131e6a267c4939523224a2762187c245126909260d881ad01dd04fe09f89a7061e0c1c01a831d0b6206c40d685a32d320922187c179027e269c1a3800f061e277c33a89bd06935a6401a430f848a0c3a09fc31d027e27621a1c12f2dad04fe09f800f1e6a249ca918342827f0c74007894b063e0d1c14088b7058604fc493827b11fe25ac0458a54868f0c744ec431f864e003cb5089d8863b0c7c190831d001e277c0bc894b0fa249f423b847108f2154447f89bd138226dcaa689c48687267c097871106aa556219ecf35124e06bc0d982c3058e267c09796b08643588401a431f83fa269a18ed22f0b6a168c01a831f1d7907f618b81fc86271c640d781b306b204bc160430f8eba4f4a007c9cb061e005c2d881b1035a003c2d188ff0be240f4124430f8ac6473c24e88fe849319a407741fd8eae4f4a0bcc1fd02f22d920fec313190209246248aa1063a2c2409f8c7b0ac6164c64187450a2616441878323002e23b42438c6318da156c20181fd123a30e218ec007027e31ec2b185930a260c3c1af818b002e15e44e9946703fa30e41ae830920861c447dd8d392912418a189c13f207a31ea187c13f18f60c3c81e8c80861f0c3c197813f18f6005c746856306124d3461c430f827e31ec2de8c82853b0b1c14e42d9a58600d2124c13f20b231ea0fec13f120a31ea0bcc13f11ee31ea09fc0e1189207f45848505027e320c0bc8b6502d22a840d1930f184e0c8c1509321060e3bd4640413f827e2d94a478aa0827f038462481fd1612274c09f81191872416c1938fe72d4222546408fb3218631d41ab84c50a1a09220fec0e11892274c79a8b65027e30e40bc8c8305b2320414088b703fa309c51b831b154107f679a8b6518720c9c4a98357177e184c0fe904305ca393216cc0e118923cd45b28179190604fc61c95ed218631d41ab8eca82f304fc61c8179000e04fc61c874f066a058c4e982d91892412c93e87d10fe6154c2a8858308ca318c63a830f16120464add930111c6315c9be84c50f2611b4020810b0ce62a84a598c6c861f001c4e9925515410b6609f8c391d660b6409f8c3921d255ea16cc13f187205e69da8c80827f04fc624817916120c3ca9f8c630aa64cac44a833d2da21fea0bcc13f18920c3c39d413f827e05e4584413f827e31d416c831300690b6609f8c7513a227541718347184e2a846409029062e320c1a0832f18c60b64371831d07ea48fc165834318ad0c7607f91a485b33ecc44a8fe7065e45640af907b29021c04b039075112e3f1c4ea89d1114a0ba4ac8810318ae0e5416484db18d904fe09f832b06420b1c16c8c80827f0d7c09f8765063a00d209fcc270ad23204814831726fa13146418341008203fc197813f07ea0b2c5df4347858e0cac28281190ae23ecc04b88ad06de0fd4948889502c23f9c1a2c29f2ab505e6003816f1542274c9b68c7509fa15440bc8c8104320c5c2b791a5190643c49548fbb184d05e600389d302de2a849b68c750642309c09382d720863eec88480ff020e441462b8179247e318a18ecc4919020c84613834516120b5c18e4345800e2a846248c810642309c2aa89d3062631d42b4950501fe044c085947b105a0b0c165806503c62efa189d69918c60c846138313247e51ec4528c5705961b8c1a1d021177d0c4e1898321184e03fc94694fe86431554171857113aa274408f832b006a0c845848505265641b41638097115a22540b0947b06de3f9c07f955b2a0a0a7c2b48c7486432a840b780352d32318c9b6950118ea03fc7d9923f112a315c7f3808d294e556a18ecb09024e2a84b4c8c6302de4db4a809109290d0c6e00396468623001c0d892ac85bb4014a6a86df0f110b460b69416840736b478282031d990a4e14982cf9f7e00d2157d2d724ca3182149c007207a043408389cb0ade00d418f946719d5086628d966304324764124c007245e1c343d58751214a48542e390a926ee28fa10cc007245e430c38687ab0ea2146c8d292351f7e1a0c90a826f0d3242a439b93770cae230493b902483bb001c00b81c902fe04347e641b9823e0cac27e88c68267001c4ec813324aa512c9b38569021e53f4a85872b1fea143c91a81ff178104ce10c81dd0266312c79a8b670372320416b8c2906560b7c5e0827b0586442c07341dd800e04cc6258f3516ce06e464082d718520cac16f8bc104f60b0c4ec808d00e601fc0a58c591f9a07745238c7c8433001c0998c4b0372320428d8a8104322f0413d8e6b1a6a34cc1628c29024e3eec38891092bca13e462c8e710bfe205473a8c650bda15341e34219800e2764b2341b98b2a31f40dc8bc1246a043c10c95408373001c4ec81e703724954a2593670ad253f4a8588250e56143c0ff41b9800e165463e851b13b231dc1248c29024e0b5c7dd90430e222a0488480ff2bca08648318c59247e06e46324249a63a001c0998c4b0b2a31f479a8b6704322764149856d04910a4e62c811f0656) (ReplayFast.packedGroup 6 0x2bec2a88f35074a523c58645d785965b8c53e459989fa141458244df860e2c2c1508c2888bb2f041658b0a839729c426f81cb05ae146c388845d16d2049c070819f16ce005c5b1800f060e04448848fbb20862d845ad95e501fe13f425e923f0dc62d745088af30f8911760cf8b67048a2d5c3a481cb09be049c00b8b630aaa003c1838a7102222d8427e859902f2245c5ae845d112e226482e8861265e1dc437186390a360b5c7dd8f7f216644240328b5f0bf6455c5ad4599a9de072a26fca71002e2d8c0cf80e103962b645ac8b672b562284429830709be05e4a878b3f05aa2264430889520f621bc3888505048a2d5cac9824d12d218e43718b5d203e15b47bf81d116b62d7c23c862307662da41ab84411b2a42cc200904489bf072c26f94ef16d1137e00b8b6315b214140cf8b6701c22d64183824516ae0934ac985c10e921a84ad5889910c2225c82e889520f6072c3888555129a25247aa8a2511e259fc3c986e505860b2c26c87050c4213448ea881705ea2d6a0e5cb55002e2d8c0708b59033e09145b38b572a462b640e58b5d08ba2284429801716c6548c56c800f221e0b1459f831b14e1117600784df16c2117453844df802e3ecc5b141cb81c22d640cf8b67002e2d8c5aa824516ae548c56c84170396137c44a890d16d1137e00b8b6316ba154c5aa800f060e03845ac819f048a2d9c5ab952315b2072c44b905d265e4c1437181790e1a1ec428d873709be58c434785988397005c5b1819f16ce003c3d28b5b14e253f498e8b61039605e22d4cc4b16b22bf45118c2c862f2a940ac8a9482e71d5c18b83008187030c0b9442da9ea3eb21bbc1ad0b263b4a18cc42d06321ac41bb42558b6624ba0b9c1732b3d085e06780ec8333185c36840b38bf20cea058c60729c1001e00780070ad205a40c0820903323f6c21c89a32db24db427284f7025e1c5c0588239016502c624d80b101c2039c52782170bae095410f85a90e7e1b1413a42178d821b2c3648275042e1cfa38bc00f000e15a40b4818104120664076470f802e3b0c623470b8f1e2c2a384c45d0ada049c7dd82d7208644240398da5070d19b646f88390cd90ede385870f07220cf43c442538f72094a01ac3b70069175e2eb80348327064c01a46478c8e00d2381c89300691bee9898034815702ac01a46f3910200d2374c88b00691b863b08034891b123401a45bd8b7a00d236acb4500691af636a80348d77283401a46b9aac200d22d0c5a10069127e24f803484ab095401a46a5a93200d234dd59900691a66aa280348d1b580401a4685a58200d2341d49d006919deac28034888b111401a46759f2a00d2333d4730069198e9d780348cbf353401a4659a5da00d219ec33d006919463288034837b06f401a424b849600d211dc23b006908fe11f8034847308e401a4241848200d2260c65f0069096e12d80348957198c01a41bf837e00d21dfc659006909461288034847b08f401a43b98cce00d21dbc7530ef219d2129c8db0aba142400b84c50dee4df437983b704a61e0c0208755086649bc1df84c0876f005c9b086fb281d059e4f7803482cb1d3c35d406f88061404253855b06121d142ba938f20ca40ac46e86e70dca0edc1dc8fc720ba01bc664816502ce18f48d181030f7d07cea378034809f04643a28501058e420c25589f3009e1fcc0f942f7861240e416582f68c3310e47f645d785c2039c10d82548ae715a41ab850d27d63fb42eb85730de218620f9c1f3028119d633183be8cdf53fc01a466d865a4c7a335c34b2975199608681070891197600b865b821e05fa32bc5b30e7919562b787888467400c119464f8dee3192326c60f0675032631a833a800f001c064430b800e0c2a1a6c0070699192e0038888845f001c1174647800e1e6a312c0070c490efe00383be81bf001c06f40ab800e02aa30cc0071041075600381d48c23001c3eb40b7800e02da2f8c0071e4917ae0038a3a8acf001c2b345c3800e33aa2dec007149516e600389848b6f001c32545b5800e196a2d9c00721ad16be003895c89df001c27745a5800e19522b9c0070ae51686003864c8b27001c9984565800e1a122acc0071b011536003969e8a73001c84d4525800e5a6a28cc0072bfd143e00396a289bf001cb4e44d7800e35ea25cc0072ccd05de0038176895f001cb0f448b800e3512088c007022111ee00395b083c7001c0f1445d800e495222ac0072665111600394d28873001ca38442f800e234a213c0070ee50ffe00383fe87af001c8764289800e0a221ccc00724610e5600392148723001c8a8438b800e44a21c4c00722090e1e003906286ff001c820437d800e1c5a1bdc00721890de60038ff086eb001c7e64359800e3f421a3c0071fa50cf60038fb88677001c2dc4025800e009218fcfc7067508de11b8034863b0f2430e43138a361cf207ec4d501f90c3e2d693ef0df905d612f80e680e305d4038830f08e22b1a187c0711589094e00b909e8413001c7ed908928e104fe003937d0dee143400784f7025e448c07d89130e6e0b842e3860b0c9e47ca09ec65d0069003e07089af001e0c3c4d3820913be04f44a5816324fa500c2a889d9138a04fcaf68926827f04fc18789a70412277c194800f027a252c15981632806276412982c324fa15444e28c8d0dfe1edc8c2413d861e))) (q (q (ReplayFast.packedGroup 6 0x30fa022c045039602a400380d08153006407081cb1e6a2bf4282819f189601147ed8169013e003c1838179122e0344620936b087208e406140458032011454a409f80321a3a022c00f039608c40684019833e0114104809f048a30ec2aa813f0032072c0078307015205e413d8bb115260c6c57d85052b5656ec95c906d27b2093c44a88d7183214ac371886f0ee20d5c81086390c7e30bc6188d950ada54bc61940a99876003c18394ef0d221ec460c84b90d9e047c31c83bf01c6234204fc045033e0a2c022801903960c1c04f88952b563ecc1228afb187a30d4a429066813f027c296801903960c1c0548505049e155409f95bb11ae1dc42e08119115a0dac16595ab1132218437192b90a4e41ec02282090ae209144d289a9187a30645d889f527fa46f42f190210dca188435384d9185e205c8ea82f48153027c296907b0aaa067c0228209027e00640e5835f002e0c1c12289a513522bec61e851b01d2419c1b293fd1022365c8de82c30dc61dc43108a112166226426684d90e0a1c04a2586a70f8a17ec30a8861102e30d417a8c2e813f1554022813f0032072c9d59060808b04fc00c81cb060e058c02285552d424eac054809f161a31e4057944a813f00640e58045027e5a843a488b70aaa058c1048307013e0a54a77817904f642dc166883f287220f431382ee813f0c1c00c81cb008a02a409f96a10e9215540b1800f013e2c1448c850d0509027e0228019039622dc1618749041204fc0078307013e05e413d90b71fce416c90b8117175e5adc548409f8d221562022c19f0032072c0b18209027e003c183811d190a03a493e874f1aaa469c3e8940126860b0c9cd93510b06210461484650fe62254141850d008a021438881571616117408c95bb05964c040e888e318b202dc3c98315013e4e2a0abc133024e549c169815729160af208ec0190396067c18382a118524ae408e42a18032072c0b18209027e067c183835729de05e413d8bc103a2254c16a82b716160a0cadd93d910860bb2104c13f033e00640e5800f060e08240b18281206a19241b682f914662c2c08b87fd190a30a49cd810f0ae5038e16180e28413067c104813f0032072c18382b1023b04745854209827e00640e583070aaa2544158836d2cda213442887fd0a064174855852d0ede57e410486e315f62c342cc8aff127e42ec38695e707b10a163ff8fe71082417485b82ed265e05e414186e309ad082600c81cb2a36133c7d98555027e0c1c140836d100a2134296905d0ede1b8ca258245186904fe00c81cb064e067c183824511f2558c61d94ef02f204fc16b82d515f60a145d8413f8032072c122956311f20c8c09f869d2c261d64a778179033e0c9c61d8711060e52f40e88bb104122bec142d5ab210a543a104c75909c65354821413f8032091447c81cb2ac653bc0bc819f064e30ec2aa871106460c1c61984712bf2225c450905d10a6082409f96130a6e1d0c2a387590eb61dbc3b894bd0c4a1b8c31c863f03a230c45d8843f2a1e17341898afa8413067c61d830705860b541b8827b176104fe0cf82450032072c1938c3b186619cc54995630d2a23e4a77817908e257e444d88b91142214c44c8861112a21bc3888323001e0c1c09f8afb0a0a543c5d881d121ea1104a5e859f0db6195c81085fb185e258c1d98c3107a615b4264413f8afa1c4428d84e3024e135415f9109060904760998aa281531d240b183270aaa13f47d988f52b26093444a8fe7107e50e482d82ed05de02a408e82850c8a4efa096d0f90a8e16d200cc18b01a20064007835b07ad00660c580d11e6a04b4586824515f60ca42b480190aaa05a4007830711e22544828836505861b8cae3863921de2be499088e7058a140c23286b315c22bfc0bc83a1203e186c27786d0825b006409684b5048a0c1c15090ef134226745128c18825b00641228169187a548c8ff8c2a803300640cf8c8480333cd400c819f161500660c580d1048a0c1c00c8553025a3cd409f8c3b09be23c4b71845c827f003c262810b02260e2a096cf35025e067c26f4019860e0a841228f3502d215fc1af800f003215a410484e5025e04b426f8c1f0a320114206813f0eee20ba104c50d0ad205a40078343041245fc32790be86870c1c150816906860e4e8ff8c1e86870114007834302160e2e2248fc28687131455140fb9e6a298a022c113008903460e58019848a3cd400c80d115fa50ac53140d18d8a50ac36280191e6a16646228c2d0aa20344b6c89a31882310ca5884690806225444b886f20ba0d0c62690b101f63f0c05d846708a2145c61f40fb985a003c18384e501f6570c1c586e3265e312a1a1d07b228a1b22068c551094e30b40bc948f189a0d0c62080d11886575ca18844707261b268778c1a86871d3c9ad889520f6194c8a28c430686306a362c0190d83038454a468f81c230b2303c0e11835006618390ef0c0e006434782a115211a3e00c860721de1a3c5488307058e421c1928a928d1f181c8778c23186a31e4a9191b918ed006630390ef00321a3ca478c788d1f0c1c34782c72d52421a347d48f1855006679a8599060e0a8460c8c230e9e0ca47d99087112a2264165907b10c22ebc3c884d9019e308c79a80ed01ce11940328019011e15b460e9181183d181e8778f350b322c145318f3515f2) (ReplayFast.packedGroup 6 0x3cd42cc81691dea30ec1d291ff18510ac679a8007001e192c2cc82ad02d230f46388c7918ce52c444b8fc720ba0ac4a0b8c848563001c007864b055a078479a859906121d24ace817f20f237aa037c28d00de3c8c63f406fa2d6001c79a89a3055a003c32581691e4630dc4e489cd160e31cc6308c6b064231f403791ff184904be028812e818304647f385050ae20b1c96680970656556c7da836f009200a4293815f02c21f4c3e487ed01810abe09e86170f6e1b3a156c16928410a9e31f86210c823ef434042a18ade1d443d583950f090a363d8870d212e0a2e00385370a960612142c49b20dd09ae1a594b684d3154cb3d424f9e4605e2122c119065e0dbc886884b109e14b483d90d92d561e420fac1f50b7508c628182f48433003c32b42098b3a0c3a006c01b001907c67be82508207182c0814131826219aa0ddc0cb2035064e0708662806f00dc0dd40c98362032206cc0d9032507662b487e883970a9c36e41b380fe01cc0d5c3750309067e0d986db0675052e0a58fee830314040c082c710ca0e0c0d5804e83034274293902a81df1d7c0e88181082216840df80ee83370d64209833a832314dc343418f83de36a20c0c5a70b3636c20bec49f1fe61a620b8cdc71bbe1da46ed41578aba473a09fc1bd04b504be8ef8186825b3b5413481f11dbd04ae05681b1062210bc146411d877210ea064c5e9019104466b88d7309f1040e16a8a5281330f2404c41019dde0f3c6cf40e986f61ea206dc51b0229035629884f881874ec46fa40af821a0e1ca44854c814f35f43558d78813f05a495280db01aa02ba04ac08f05c100ee16b851b0e2222bc9f888c31a3e42ca00cc00f0431001e00b8019153e001c1618019002e00ec583851b01c2311c0078a81012a28e4093871124b64444821910900ca31cc07f817d070e3154af2809f014e17ec30785c9055e05e2053c019002e00ec5838007058602540708c471472444463981272212315427f829318fa410c07f8711060e0c4c37184bd18fe0d5c30982452009027e00c801700762c1c00382c3012a029c0708c471472444463981272212315427f904301fe1c441498c7d060e027c18986e30dfa57c425e86d90c2631fc13594f0813f006400b803b160e146c00382c301c2311c04a8a3924b601fc8218107001e027c21b81272212315407f911118e601942fd861d2a6203b40cd8c60814f027c00b801901c2311c01d8b07000e025451c9043020e146c161925b00fe049c88491110e220a4c00782bd057e57ec179900529aa42cc2cf861d0d9a184204fc019002e00ec583800701c2311c04a8a3920860b0c88881270526146c291871a812b005c00c803b160e0116007831a800f006400b800716c603846238307048a30dc1938163008a4bc461240458032005c54f804502f2006400b803b160e0b5c3888127000e2d8c0708c47048a30dc193851b001e0c1ca29811122123eec8218bbd18e6315403295e501fe09ec27f85ff25ae0da4630884f0e1242e44308465227e31aa022c019002e091461b803b160e001c5b180e1188e0c1c6088c7f064e434a01dc0170032038409a803b0e1e311c0038b63060e0914022403b8e2204d400c8017000e2d8c0708c47060e027c1228c37214640e419381630ffe201c16182cb108241744728bbd033e31f43a482ef05da08b41418d2b03a243d415e94cb06ae04ac63f87930ce609d401d81790f8a0ab4b42403b83a2005c00c80e1188e067c63e8711001e185c93d82290e7a00ec3718437012a53ec2468c60813f006400b800716c603846238307206a091461b4045a07230da003c019002e2a7c02280e1002e006479a80cf1f8604bc3878117160e5b6400389a318c231cc63580ed093631541c782bb0321011600b801901c2311c0cf8c7d048a30dc0bc800f060e033ca47930f21de46ec0b88c7f06463094913852f11ba2ef482e8593285e08e40618c608033091404f804501c2029c00c8c4d033e4ed462540e38912034c07640b7801e04b2057c3870301029e0708045013e0064183870d015e1ec43d58179189602dc62284fd122e31042b680a715fa146c00c8c4509fa129c2aa83072a360934ac988950dc618e47f3926b242e100460d843d087e0b5c0938465071a1cf48e0937924b9029e00c830709fa245c62084a70aaa058c08c932b049a564c44a88990b821b9431c863b1fce49ac430818f0802029c21e843f08ca0e348e0810302022a5421f838d087a11944d689b12b2a4a2c6218c3f076602fc2fe83d2816f15540b18019060e143405b8afd0a0a0464995824d112a1b8c7f38fed031e03fc05d882d05762a5205bc5550032003c183944b0dc64cbc46b90ab0b0a53f461f40af81c2027c0228019001e02bc0bc80b7218658141918c4308e22a54068821915f903462828b72816f02bc0bc870d01c2011404f8019001e0c1c6258555016e2bf428296a12656245cac98323112e310431c87a30b4a3f1c2b68fa928c2244c1c680ff0976311205bc0191462306c05b94610f461c340b18019060e51843d0826f0d3a310c0ec8a951882039c8bf807f00e6560205bc3310032043c2528c44815f1c340708045013e0064007914925421a44ae08c4b064612e43ac96a115fa1b3c28795cb021e5182054c70d001e48bc2c687990b5e19cc6218c410986)) (q (ReplayFast.packedGroup 6 0xd040cc932b112a4ff4339832f11324364060802d0faa03fc4168065033a003c2b386f90de2068c05ec6e301ee18e40ca825b047a191caa78d2f0871025601686e3018203fc022803b00de0a34003800f16d22b64282822d114a225c5b0905d0ace2d9c2aa87450ed618e412b402d8b02011401d806f051a0d7c003800f026e00b42b39413012a2b645b395ab112a41ec9c78b55180e20943424095805a504c007803b0ace1604146835f012a301c41280070d0a00ea04ac03b000e0d040cc802d2826003c2b38569026e0304022806f051a0d7c3858745017a2c0457c95d123a21c0c2328469017602541d08565160502f609b832f00de0114007803b005a159c146870b000e0d04a0980c101fe0fd4b3f82c30dfe461c381402d826e030407f8045007601bc0038599005a02f41a0832f03321624954889515f2307c611907b07ea48fca4082c3183a1bfc8c340bd8b322b645aa810516c100b60228599018203fc03780070e2200b456c8b610aa23ecc44b8fc709760e3405e817d14fd02f68c3819d058601944f1402d8076083c38880450b3204dc06080ff000e0d0419781990b12225444b8fe720f64ff4b038fc7029e229425d8381071a17140168925160248fc1cb8aff059245bc8c3819d16062c2c44780bf0cfe19f405e86e501e6468a016c381017619cc388800f07ea20b48ac9481058600b40af8701230e066c24489e51146117c270840f0c9a42ca0cdc19b247e26d426d8c50833726ec26d8c5c829f04dc022803b065e030407f8b0507ea0b2cada8bba826f030407f8045007601bc146800716d22c341a0819918ce21e416182c7059630ac5e18617204242cc62d850d2add03062b8804500760b8c1468007033609341a0819901825b3c2cc81370b1227744f08b0d185631e444a88a1058e0cac04b9291029e214c1fa836f02c20a7a09bc24d00de01140cd828d000e00ec8d2870b280605840af852b065e03041a0819906be16642c492a921ee225444c8af9183e26744d08c230dfe137426c960721b202ec04a8c1d053204da04ac49b230e025407540c180de01140cd828d000e00ec8d2870b049a0d040cc82e30dc6008c2b485990b12225444c88a121b2214c060832f25524ff414280f7183e308c33987250c720ba4368849b183903060608b0c850b093401d800706820664022819b004615a42cc8589112a4aa49fe8c1f184619cc1748285183903064ee89e1018230aa126c19b008a00ec037828d16d22b645aa8505065a4c848d28b66845b003c7d9951b16c2159c5b341cb912a4ff4b03867301761a0a0e1c6830075068e01d8045051a32145858c5927fa581c08c8299069619cc05d919f1781066e003803b06964a3416c4199801e07842b39350829f3f9cb0395ad161902de03782b6810b350427683bd0335011602280070076146c0b7800f0386199c08681070a6214cc29b81f1047a0e242a6838701ce053c0e582fe8077003c01d831b051a021405b81338b2a31fa05bc1a3010a0a34586806f16d2428c7f38895064e001c00796a1265632143d680b6810b01bc7aa8f230076068c146835f000e003c0998b0716c6058c6aa91a71082417461281990f5a31f460383090dc602143b6822d0c7206520ccc1a30e9e01bc7aa8f2316c6428c40388e50f2619cc01d86a118e60bdc1578c7c8267068c3a7806f1eaa00ec0f3828d0d4204cc4a6894915b214141498b610aa23ecc4018895112e226483d905d10c21c4416a87930f2219cc26c87010e0a0ac4b478b67049a564c26886e70c7218845ad819923aa12541188b5c85630abc01d429380de25244a68007001e12d451287ad16cd04ce0d1874f00de3d5401d816324fa1f44a0191a7016e1194791828d06be001c00787ad0c2e2c2c9a88c292b7619e460388e318b21bc43c9846d0ce631bc368840926f616da05bc1e1016e4e6a01dc1a300de0a34003800f056200ec0998ad9161a058c193874f2806423458585510f5a2c12099c03b03460a34003800f06160aec0998c7911ea30ac09382d71f76410c88481b301fe316c2b692d082670c9c0b1800f000e0c2c3a79403211a04ccab381e08077068c158859500de0a340038b0716c631fc1498163064e35548d38c7d1082309418480851f76410c11680390076094215dc2b100de001c0078ad91e460c2c5b18b610d764c740bf8b5d0ff22d6a15bcf2316c50ac60d1806f056e0ac42ca8bbd16c6305c63e42b1800e0ac215bc0070d76068c037828d056214149a88589112a3f9c8518b69167e5a3c16588f0856304f432c87b71b4d04de239947f1132218444b8fc70a0a0b6c963838f026d0a66165914a83470a3461e8f23186e01bc5ab8007034630c4a10956702ba500c61d41a38346038c61941a3851a30f47918c370aa601bc5ab9563000e003c234858b112a581c05d817f01da039c0d180ff093600e457d8c2f0a4a48fc61a41a382fe03fc3d9406f851a001c0078f3502d2192c15689a322d601bc2cc81e105620adc3a281a3186230cc234895723fe30620d1c28d134645ac03782b1056e1d14003800f0c960ab40f08f350b3205a415d8299160611a44ab81a315f10a66184832903c259fc14c83652b2637ac37f82c308461344a6c8e8e857705a479a8b012a460e4a15bc06f051a268c8b582b1000e003c32582ad03c2) (q (ReplayFast.packedGroup 6 0x68c5b48b3f16ae2d54b47852e8347068c0bb85ff1dd23d7c7bd900b0ed23dda0d1cbc3175e2eec5d882b5177101e6b3085631fae40f400781791ac2145400b8579269a061447b817f03ba15140b680791f962a0405787110e423ffc00e81a303963a742ff8a7c839730fc0e1cbb5185e316c60e83090a5d068e62c801d1d3a17fc5e0419d802e3b120cdc0150786404c250419984264f020b9c34b02e6090c38882d702620e1c8d24197a19a403a0c7c0df29420092016d63b00590626007801904a6001c00783ff002a54dc2ae8fdd0312533c32e8509003240740b384c708aa12fa0bec0df08b505de0bb8f0b03da37220bbc207031d05667748ec703f636620a7c14d1b3904e639b8f0d0e7104de17190a482673b4488c8ef2820b0c2461740f794c6046408d8a7281e7001c74c40e3800e0a82037c0e314c603cc2aa878d00de0e8c5488a7102f20d241b995d081e715543a2876506be16043c6815906ca1c4416b8a71003205e493e87c5152658c41a486e32b0d03be2a28d9d06e9038e1a88a6281830ee449840bf800e061a05ec5450a6602a600381848127001c128407f870e146c03c40719b3a024a022c17f284200e41ba403b80e2350a016c56d0355006601680e11e46311c01d8007001e01fc60d801902de45ac8ae942116b23134620959b066e1c1c57e830b263a311461f827108e648fc45380ff234a312a00cc02d01c201fc60d8f23188e00ec003800f185a006457e8505008a2d6432582ad042e523c98781e108ca313419196b4808b00b4070801915fa30b403f8c1b1e46311c48580451895006601680e1185a01fc60d8f23188e00ec003800f1e6a0c2c0718b59188a310c25384fd0aa202a462680190d22143c3d895c109721b64ae5930681530cc42b88707228a51f40cb88e280ff00b40708f23188e00ec003800f29de47f46268b5900fe30b43a7816301520c2c0718fbb188a310c0d984a709fa15b485a8c40815301fc01680e1007647f45ac94ef189a3c8c62380450b5101fe01680e1007647f45ac8f23188e001c0078341033201fc57e822b00ca27c45d9806b187e3d7430a819d07fe48840ff407f86963eec82181b300fe01cc083853702ed013e234917a808b03840168007001e02a43d687b7189a31142a8927d1f9230b201dc03b14e200b454a800712c100ee0168a950f8200b454a9059153e001c609949115222a94acd8f6514c500b6146802d009e01bc5528045154600ec1a48555152649f41848a7111e23cd42eb8a628077013c0168045154615541468aa511fa240403786a1153200ec549832924fa0c241b28a71199223c479a86410c7a0b0c3888a6309a256acb3f82cb144a2a5c44c84d90e021c148ea8861046100ee0168a99008a2a8c027806f0e2200ec7d9947f2bf22a74531949508d2049ca4d8a9a807700b41468aa5007629c40e5806e807701bc003803a816f31bc1848c3280770d54007866f046e03bc01d4085865a0dbc425885120f642ac1f7907680df00b4027828d008a01bc04240b18a0a5b04ad5406f809e0a34022802d000e003c03785030a0a2a5c1178a62812b001c12d4085953a13f4037caa5152251945514045801e001c022404f805a3c8c54f40458ade1edc09e87830f0e1bd437787550b7212ba01dc355046e4d2c379402d851a00b4099803b000e1b5401680b7008a3c8c5838119065e00ec007804f01fe01bc639856718fa0214032809511de04ec61280b10fe5025603284cd0a0e46f462a88df011e43645de82cb027102160168f23001e01bc639804f0226042c0228b07010a141c62a849b08f502160168f23009e01bc6398113021614342b484ad01fe02dc0228b07007605bc00788ef184a1a2404a849b0c2a0e840428f20812b3c8c0168c551e4600b40378c73009e03fc0228b07016e23bc61280bd0fe6025205ecf23005a013c07f8045160e02dc4778c25065e02c67f393fd2b5a19cc05d81c2812b00ec089810b01fe00b405b8045160e0464007913105320b0c0f18bbc80df00b47918c61009e03fc05b8045160e00ec25a850125ca23bc612809500de220c3ec913105860b2c5de95c50e22003c01f828880df155c25d92c7071a01ba04ac557005a01147918b070a0212d402780ff016e04644e689c9065e019401c813b209a04543f987f501e63f9c83d93fd1f8e56b48ac84bb258e14b41c685c5072e31543c885170c2a120c38084db18d5013e0168f23000e00ec8d28c7d016e011458389cd1392008c946856918e6013c3378c2480df067462a402d808a00ec1468007018203fc04a8341033202c40168b0d18560b1c43c402d816200ec00380950682066406080ff005a1b8c452804500de16649548c2280df025419780b1018200b4003803b06821f5437180ff008a01bc146800f0ace042c37c86f10e1603dc31c825b032a553c11f823d0c8e185c97785b30872164c1e281db067e17e416186730d160fd452240b18076001c04a80c101fe00b437188a5008a0a3400780bf161a2c14197856702161be43788b0b01ee18e405e819504b608f4323954f06ee0b5405840bf8076001c04a83410332030407f828d10f220b41658065017e27c45e140bf8076001c04a834103324cac44a80c101fe21e4165802d0dc622949fe96070ce602ec05f9507177502fe01d8007012a) (ReplayFast.packedGroup 6 0x1c1438082a719910dbe2898259003a05cc53b80d7155e33c455f417381ae05cc0bc8c5116b619ecb1b824f82ba072200ec0e1003a035c1278b13164e0c244f38c51090e299a12cc0e10a260074476952114c6035c5ad8c5107120574b1b867b1581055647b810598b2035c08280e100321e343e280f2824703841b4812306ba05543328fc283fb4e9c61741d999f61ae40f04173890e46a206ed20b066a096206bc0e1187d016e62a80d702e63ecc44a8fe720f640c406e8c1d01c2035c3c680190f8a016a0b9c16f26da314a06bc1fd02e6035c20881d906de2a72208c01901ae05e462a95ed172a32641a4819d08ee317a06bcc550ade07f400c81791f66225420992a501ae1042209c41303fa05ca209cc1d1f6622548418b5a882302ec5038c5081bb4e3c7d78b9881af4a9406e933501ae0e1a207d38f058e046c3364085858e02121c5c00f0715047e08f8505058e4f42206c239012504e60708138881305bc1a3440181c2311a1ccc8a901d90dbe2b79335001e0e62159c32f05660dba1e0c3c108f90b8607082e087ff003c009800b25ca0d520adc0f502b502ae07f817e800f001c05543ef800e3702044c0070111083e003820e87bf001c7454035800e00d21ecc0070cb506ae00381aa808b001c022413f800e04fa1ebc0071d8905c6003817087a7001c7c741b3800e06ca0c8c00703210ede00383b6878f001ca3342dd800e0b72168c00705a10c7e003831e8307001c0c1430b800e0c2a1e2c00710ed076600381d8877f001ca644083800e020a1d9c0070dd10e9600386e08743001c20f414b800e052a1cbc007229d0e5600386bc82cf001c0b34393800e505a0f8c00703e10e2e00387ac8573001c15c4389800e50821c1c0072a8d0dee003969686f3001cb064377800e4f4a1b9c0070d350dc600384a886db001cac5436b800e19da1b4c0071d050d960038aca8327001c0c9435f800e0ffa1acc00720390d560038378868f001c1a34351800e37ea1a6c0071c110d0e0038f288683001c7b0433f800e1e2219bc0070f0d0c660038f628627001c6b6430f800e3da2183c0071e5d0c160038f6c8607001c7064301800e3dca17fc0071d2d0bee0038d5c85f3001c6b542f7800e3a3217ac0071a7505fe003817e85e7001c7b342ef800e3cb2176c0071e550ba60038f0885b7001c70542d9800e38da169c0071cd90b360038f568593001c6ff42c5800e379215fc00706050aee00382fa856f001c78a42b5800e3daa158c0071edd0abe0038f30855b001c18042a18a2e182480b429b9792325a090c12100490a660038e9085270f0446a428f800e003c150428d82da567a016c00700590a26003958921790a160038a4883f7376c7cf81fb1e1d09c600385f2836b00c40da8002832b001c0ca426b8d5a054a12dc6a902a5095e1e49224833f172c0cf4251800e3a52126c007055909263ee87e500050916007833a816713a40594243800e3a4a120c6b102a508fe357815284631ad40a9422f800e1952103c039040d08b629f8d9c83132454013c0a3004d061e10d9008830b0284061413182623e847cf86a71e95030e01880c282b704544478041138d04c67d28f4f0d461ac47a8412f807e22ea055cf2b144e3cba044c5a30b6219a41244017811208b40558189002d02ae1af801d14c6022604491ad207a32140a990f316d233c44828c3c811308bc28990f302a608c404493df235206242328487002e2cfc5da844d1771005e2b1800f002e0b540c2821708aa55e2044d0f314e20d7c00e903d0032105c0ad8a7d002e0d2c37d866f0dbe08dc0b7841f0e22144c2b1800f03a20b541a68427026209ac114927b030e04bc04480ab2bb5056e0a9815b046340f42898bc105aa2a8c8798b6702a6005c8d484871d0631bc1a582fd187508be81e90f302a609ec165822f16ce2a8c12293df00d63162117c2cb02a609ec8d6851321e60d7c3a2822f062e29c4aec881d048a2a4c339867b00d619bc54d8a970a8e53da117c2cb02a609ec00c93df2352121c1178b5b28be3f02117c2cb02a609ec2ff806b024a09145af422da07a46b4289835f003a054c5708b0d1616298c9ef91a915fe121c2ff8125160508ae82c801c842f416400b801d0ac63e3c107c17f05360612103c50d1e0d07fe7c486b11f0d017602e84f883db2c8c5c88c9519da566c67941e38a1a57520eec2390871076e37886f90872090419d41cb8a0a43720e1c10b2d9d02ce27384b10165068e388937d0a1a5754412419daba2148428f419b83da370a0bbc5cd1189017602e83df08ae0f1a0acc1591049048e091956a82b3186c7f94027804e02d20a9c01902f1051e0038e0e824b1d1431f879680f31b4418c817880c310bc16040358f0600d43c2401d9ac2597428a96610ac6005c2bc903d1fae003c03c82df05ae1cc43918729033a19c40308905051e00741ae818502fe21dc0ee85450a9605b40b5810d028e492c2e184f911620f140cd85bd087e2094541817702b10186030816d039101860078061024a0772030c0790ce20184007819d0a2a054c08681070b862a52030c07905ae59840308fff039101860e48079001e3584391819d0e521cc416b82df2cc2158c7eb903d02f205bc00e81dd02d605b40b78545001e197428a9661002e15e4004812509f20f0c03090130386))))) (q (q (q (ReplayFast.packedGroup 6 0x54c5dc86431785053e1b481f908b5039e073801080af025425580930c5e003c1c9817f00720dd402b80530a7e15142b782550b66053c107409b830202540ec809b09560a1a04dc1c9030202540ec85630456003c0bf803906ea0144153809b056605cc267409b845610cc0bd88ed01350ace1159201093a026a153c0ed0b22144404d42878392003c0bf803906ea015c0298093012a18bc11585630af2095410741d9830205fc0f781d9002203c4476849d207a133a0f7c3a5002107660c080950b92024c0ba889f078a0dac115845b06d20b8400b8bb682eb05d400841738ba2174c0b9418182fe0f4caa788c307a608ac2b185db02e7503c10740fb8bc207bc80c40f789ca10bcb2a409f88ae18fc22a40858d4e1a8c177404d863210741814011809a4764008404d809a0a3c008404d95262a9402686c100221d3c042809f14c62a7c548850520ee0ccc08d82c711be2a7486c90af0989027e042800f154a0134008856f2bda027c54e817301f502160a98aa50d820ca4042801101ee060400e90210dee2a747d993a7112a41ec9ae8a9b28aa29c20c0caa50d8203dc23c87d1010a5b8c53840f7809a2a7a042c0f7010a0e8a0b9d1a714b229e207dcaa5009a29cc55393a71551021607b8aa5009a1b04008856f001e027c5318a91153e054c53e850504f6021207bcaa5009a1b0454f8153152629f413d80f714e23cd4531817328aa2a6a07bc01105664e9c1658a9d2bda298a037c3b90129013681e801181f62a4402682cd002201bc36082c7154646b495f8ab5054e4ae2026c6c1002201bc551816f235a013454e8569017e03fc0588a9e809b2a8c03780110d820b348d682e31202069c54f4011802229c403786c1058e004407d813501ee2a941968aa3271e237c41c962311ba41743a289f30e0e41ac184840f0302474484e804d0a42057c1d18153046e09ec0ec876b0c7206520ecc6d7050e20d441887411032165c375406f8d822a8c53181d900de0c5c53141d9802229c40d083170d822a8c0a981d91525133e04a94c701250d1603e801c834f0b1c19585010aee4a447d9811f2b7602c404b8161112a20ec7f381a7068913360ae80ff017d1326a94843e869307640a940fb8992298c07d86c1002229c454f91ad0a262a941a4801715310d260a983492a422a4c17e8a9a899303ec18bc22b153d03ee360858101f60c5c153849781e60d6e00c843e80df01bc552431781f616040088019062e10fca8842cd802229c207dc6c1154600440a980fb03b229c207dc1a1152501a63a386e50381004636080fb235a2a7c07d81a1099a298c26482c70236141455195ab113243640a080b101fe548c2c080fb02d22404484890700322adc034835b156611c41668a9d28c227fc339917f15623fe445a8011092e028413d9164859b1c34b6793470a720a9c16687290f4d1336b2f80fb81f62a9455184c9065a1c1cb3f88f7153d13268778a9087770eec00e44c78a220072140c46508ea07f20ecc28103b1130e1338092897b14ac28e91c71f6907b6448802681c303840f6431781c20c5a175c0e105d50a6e070829a8977038465744b981c21802257c0e1180d12a60708d56894b038464a44a181c2310224fc0e1170d126e0708cd6891b0384621448981c22c6a241c0e1195911f60708b8888f70384648447381c2337a236c0e1163911a60708ce488cf0384670445f81c233b222ec0e119cd116e0708bb288af038458c445581c22c8a228c0e1163d11360708caa88930384625444781c23112220c0e115f910fe07087c4887b03845c6443b81c22e2a213c0e11721107e0708b588827038456d435d81c20d72208c0e118990dbe0708cb286db0db47cd431b8a2e5302153d50915450a76046801c850b14c4054428387f2007213bc5350a8e0cda12cceb71d620f2c75441fda4b200720f0c55f2d7d0416141829c81af0654049805b8baa19a200ec153003a0684617801d03fa016c00e91b918b2035c02d810503c20074a91965f14cd016e02d8b5a820b016c5ad948f0039016e00e81fd00b6096400e80d7020a326c0ec81a11911096600e81a104b2035c14282a704ee003c185831b06de23d41408cfa86df096406b8bc7037232d213bc27704b2035c594828116250a9e147801c850b0074487828501c62b0a142c0d704b2007414081a1155d0a06195966484ef096400e828f0342035c62c9523185d096600e81fda35a31520f0c05b1839041602d89e901c6007202dc05b003b007462d405b80b646b4082829501ae31540ec81a1185d0766140832702c60c243a488b704f65a8485b8fe7107e09dc82d4155864e0342082d66318b1016e8588b5a803b007402d903d18a9016e54b815302aa016c8db847118a2119428285891f66003c0ec81e1020a09345ca41d986be0f14991405b80b630bc44a801d28020c845ad417388e2188c83e91b682ab054c0aa8aff1e6a2d6a0aacaff00b605540fe810581ae1a8402d801d0eca32d493e87d1020a33da0aad5ed003904160ec8a9c80b7476400ec05b120a007202dc0e118b231542aa80190f1a1f143a2801d01ae016c0a98aff06921414627847712ae30741a5828480b7007402d80d6803b006408285632d7e035c2898c5902aa096400e81730942110c1b78a2b145a32dc5cb8cf528020c2406e8c8d119e) (ReplayFast.packedGroup 6 0x14141928179058e046c060809729e6050413d90d9113246dc18a80cf065a023c59f432d819e0cf2060c065065a05e406080cf06660cf6232847101d6034c5af4333a36e225483d9145051e2da2060c325058e431c90b815501fe3f9c232889501d64cac069854f017e15240608286865b548c0bc832d012e0554032846508e203ac0698c6e865b548c0678b668653033c5c040f1895a053a00ec1dd07760072008c0f100210afe15f8010856b0ad4008408f811e004203bc07700210a7614e801086331254008431789260042189c47f00210c46243801081cb039400840818102004203ac0750021032e0658010819b0334008407380e60042063c0c7002103160628010819f033c00841e38ab63f1203fc2df00fd03be29f80ee823f0cac08f40b7816e12320a3c87f028d03561dc80d481070ee4041404f8e22078a010c553009d0036010800c86170f241d3430787920eb217dc3c9075100761fe801c85f30fdc00e42e587ca0072166c3e700390b2e1ce801c85830e7c00e42bf891e007215ac48500390ace1ee801c85430f6c00e42938c2a0072047c08f00390956306801c84a7182400e421987da0072101c3f3003907de1f8801c83eb0fac00e407780ee00720f6c50b003907ae1de801c83bb145c00e41cf801e122a095c7150255059619a8164836706bc0d941bb865602c4266906c834756ac282811b058e45c20cdc30b0021008e163832b07ea03fc0114193877e09741a78faa827b0acc6e9411186ce381c6e281ed1e25043e27394e28117186c00e407b840601ec6cf81f71dc901ee0f5819a808f022c008403b806a06b402185db017a48847fa93630a1600ec03d88251176079c108838b0dee060c2628253076e068c8ec90a50b8e043c2ee82a1077a17e4088826704960cfc2a1813d0a160f2406782b506ba4b8402381931b92372c6d481f51b69064e0c98e391dc637f20c9c1cf10361f847d68e131c2207d47004111842222ec1de85f905421bdc0d184c5214a0e2c0d682530306142c08886930326033c15a835d0375064e98c80e6827b0a4c251410f8722043a088c3c909e213b425481931ab234a408888131a59043e19e833e80f701ec02191f3104901ee0d685db2442010c9b18ff50a1601ea075c0eb002101ee37b83b70e7900ee91084c5021e488201ac035007a15bc330807b0076041c00783c7004900ee01a856f007a198403d800f06a900d601a81dd012900d6b5d83dd07ce00f425593631156077475a86f7043200d403b800f081a146201ac00f006a111409e803b201a01f6206842e806b142c85f800f095a04f4255865105c200d4047807d0eea00ec12a80f5004a3f8404942b5a17e033c97442198956142c328821883bb3ad42ed92211fea142c0ee8651030e086637b8218807715e429d853d0a7e15ec01d41dd832a3fd4910803d0bb64d8c0d6882500fa07741aa415b87f2007415a82bf02b636e215fc3cb07a236da15ac3f9003a3cfc6dd83cd1e710ace7c883cf1f050a9e6ed83cf1f110a96240801c847708ec049429b9bee378c4748df2850f054c23b8bf8849b16642c340cf878a0934067930f2d5a13d400c828708c60c84132869701ad0a1e067816903920934a13805681b7143406d4285a576363a12ec16f057d08b66ea83cd1f09081e4e3801c83f30c245e041d58d1e071e200844101a2107a0d9c25d03a906ae2be853d087e1bdc34641318262054a0c0c1ad0ada0f4c0d5415b9e6e0f3c79f414f8a1a408c21c414d8f0205e20a5c42d0005051617194d481db007424c801081ab15a47cb8371017d026e1fd801c810b0bec17c886d0d5a0c4a041c3910ad60cfa030c2b50d5a0c0202cc085060e1ac4182405780c205fc02c803900ae026c007808301da02f41038019087e15f43868d9d01de3f3c022835901aa03d41f1873c81db00440c0817f00b200e40078073020e08e401240d5aa9e02b604a85d1099d0236386835a81070044030805902fe25d404a8f03001e060431785b30072020c04680730366041c0a2814d1aa60c4498883988107018402c817f12ea0254781800f030218bc2d980bd040e020c2b4835f045a02a2041c06100b205fc4ba80951e0606043178057001e00648bc80830cd101c6076801080c301641eb817f0072003c0c082e1017a1c44103814b00e201dc06a8311015a03e412f826300c101c6038853f050903561eb80bd02fe00e400780ed00ee0f841f9835f02b603541074059801e05fc0738059029e071c33282e0838f060402c80e704c6596a02cc05901ce034e069801080b301640e3823707050166073817f06e60a6c0fc814f01ce0a2c02b809b001e060417080ad04be099c38889ff0582018402c83d301e202540f882868537053c073828b00ae026c0bf90a505ca0604152826713fe006421f82878bce0a6c75141f981ce003c0bf8107021a10dc00841f18d9610fa0c8c1910ccd07be1318092829f053c0e3c0e704c606020a7c0e700ae026c007817f00320604056814f012a0f4caa781c702f610e41c3820f0a6e1ce413381d8829f060400c80570c0605d40a741d993fe10fa0c0c1f107a6024a0bdd33f0021015e0bf805707a60e4c2a5954f201608ba0b9c00f097e004202bc05701ce4764008817f001e034c04980e303de05d4190814f0126039c13385e70536)) (q (ReplayFast.packedGroup 6 0x1ab46be4043837606b402185db040a48841d58825002a05cc1a2835e802b0054085835483770604412807502f506e603a80108367094c19d41a78e7a0a8427c403b81aa00ea0d0c4090019064600382f30d560c3a09dd4c30125017639787210bda017208ec0f101d5045613380ea81ab06441dc800f10be04747cb878b01aa150429d840b04ee04ec8bf837f0e4e1c74020825703d6045427c4191857e01bc0d080430322176412b84c5060d06861dc837a83230ee41cb8388831f07ac12a809a822b15ac0078f7501ea045405483c501de073a0c5c3530019057e0d0800c82b308dc006413b8a6a151c19f411b857e004208bc4110cf61232038c0571a9202c46f8817f05160f14007801100e200e4028808f008a0dd441781a71d52096420e822107be1282081c5e906390336047801081630334058809281bf064400640cd80ae004c0588e67053203346f680710022028c137826d043e086c74d8e5d1d563a1c1738297039903367578e7300ae02c473382991bda0044051821f04364e747558e87103e0d9c413820a8163031c0588152818f39446f68299002639cc038801103de015c261825f1d3635a47578e5d06c6202440585e5200620a49cf827f1d0e1aaca8e40b1849639cc0088ead00ae087c3598a28813b1acc0a9406b8ac6131c2c840639b3a0262027c09d02a500b615c82bb0019006e1dd82b505f10036006801383ce015a006c0cf005a2ec40358507023630dc00780b10e220b540068065010201d400d856900260d54378900501fe013c10994bd057a0c8c08b813b2b722d5a027c0930206076a00dc17f17620034040800f01620b54388802d026a4b9408a842f01f24f5a009cbb1001a01d4058800f0ad2143485f804f0872087c206400d805a04d4006806307fe2ec40c581bf037a01ac00d83ab00264df461d401b9762046c0358c37005a033c5ab800d0036062c0de800f01be30cc3f580bb04720a32009cbb1023630dc2aa806b02a60c5444b905d08f2062c0de800d0026003c031835501fe00b40678b570232072c347813507fe14340df83ab186242b431f86e328da1dac1b093d880c700345d8818b037e06f408d8c3700d615b42b4856f040a054c61d8c31186a056445a824b1866031c4e1400d9762062c0df81bd0162003c2178063019a00342b68569040a30ec0accbb10d1e00640bc80b105aa01ac6188c350c7e0e3c1288f5906ce3cea006cbb1031606f400780b1085e018c06682d50e2205640af81d10019057e00780b1085e2ec416a8711023600b409a8025022a34ac8029529095d05665d88063032a062c0de80b105aa1c44007811b00d602fc1aa854902d6075c7fe8d2b1fd608a413296cf0c2e05640c780cb05124edc07540cd976202c416a87110ade4f5c16e957702d63fac1cb40639762062c0de800f0162046c61b806b02be15bc00c83b9007605e49be8c31186a22d491f8c3301fe0d54066806282bf1a3c0c58639176206f400780b1085e0b5408d8c3700d630ec2aa801902f2057c8cc943e82bf00b45d8806b0a0e046c61b8c3b2a36225c82e80190aaa062c125863901620b54067815f16ae4f643b884c90221062e5d882a90161046e08d91ab062e40f47918179024646b461a8c31186630ec4f68c3c823701ac8d58317207a3c8c0bc8123235a30c46198c3b08a630f204bc563012d01ae03581b3183102c660c806b803202c4035811b0d1d01ae0c58179052a00b42b191ad25c2048c04b91ab062e01ac1b78483241a11320d9c08b05aa07440478228834f00f417d4097898e025a0d1c37d0365065e2d3818380320c72016c02d15f5057e06788f902be0b545d8816184f6054a0afc32306d1057623c81528283097c07541238ac6144c188859081bf0c4c06f80ea805b003c0cd817f01fe048c032804700e60a745d8802d02a630d45268c308247048c34740638786018a091c22b02363eec60c411b819e30dc0078b570032054c0148afb033605fc61a81b91762011c08d411f8c7e054a08dc0e7018a01fa071c51b05be048a06cc2d50a36011c92d40c1807201d4012406b858e02c4195806b0156158c060824f25b9030627d8507012f03b42c8406b986e00a604b80cf00d61d94014856d03762d5a035c097058e01ac058959b06560fd407f800f187615bc05f815d2522038c66140b1819e2d5a035c179019e025c163811b00d60ca40608b7901aa119405840c1823611dc058d13d039501ae2b48179012e1414163959b06560fd407f80bf02ba3ed47f3889526b60c540f693ed059600a40c18cbc8053025c61d80cf012e14142b882c72b5602c40d188951fce01ac01489fd13f62de4195811f20da06ecad681610ad20a7c62f406bab56225483d938f019e2e0c50781bb034e15a4661402982f2003c31f84770346019405880ff019e025c060814101a6036434e80eb056a01ac0148569037602fc5a0854902d65b3c0c781bd015900a6ad5889710d615542828029071e39f421284bd2d1d00a6ad5889710d615542828a0516fa00a425e842a828356ac44b886b0aaa033c2828b7b140212f40dd81a7085615a401440c182f218fc05880ff2b56225c82e886b019e025c7fc802107020e349f78029096e069cb47946c805356ac44a8fe7034602c40148a0316fa0cac83695ad02be05840248196812f) (ReplayFast.packedGroup 6 0x307a0eac0191939074e00c849a83a311ac0a941bd88ea054a0dcc47702a501ee03d815283671adc0a941b18032342a0d7c01908ad06b600c8b308357006459741a780322b720d1c01918c1065e00c8a3c832700645ce4191803231920c6c01916b9060600c8099173905e634e95170a8e07f20abc01918b903e60378ea281d70a2c0bf815701f203aa062c17f02f603141c340cd819a015a06cc0d900ad05de2b78391066d05be7a982af0ed23d3a020c2e30081040e3508102817f1a8405f40e385c6038a011c6a1276d0036011800c80530b8c350802882cf064c006415784ba0032056c6a10159053e35084ce81af1a8406b405b8d42016a0a6cbe900190226350808881fb0b8c07e40b785c602da0a4c2ad0019050e337800c8283191c006413387420032096c2e305d504ae35084b882431a840b3411d8cce003208dc6a11259042e3509000821340c400640f78d425a4a075c379001903a61bb800c81ab1a84a6240d1a34a0032065c6a125e502ce33a800c813307cc0064083a3b2003203ec347001901ee350869e80f305bc006406f86960032022cfa30561006602b800f008a015c00c817b03020744113406384860b4c35582fe80ab181c2008411033a107a020c00d00820752029cf3d1b7e0f3c7a540198032015c10f817b0301010618480411616034463e401980ae01540f38019012608dc04a80cf01aa0c5c20b805303e20aa4970835d1c2e06d47764055801e011603a804480a70254049860b11d60e542e4800f0b6601542be85eb0346014a02ac0950b9200640498395001e0c4c18c82bf028621b435f8f7104c2040c1be80538e621cbc1118d9d00890106171968f083d00f611e800c8033003c02b80110372011200ac0090086005400c8041007a07b444f40418012006403c808300c601042bc857d06b60142020c0090032076c021823b00aa010400780b280830024021823b0106014c0ed831b1b3a0102029c1db001e16ca020c053002a002404181db0636079c02084f90b5607ac183819b0131014e0218019002a01540c680830012076c18d81e7047613d427b80530bf201bc12282ab012604ac13c406f82920b8202ac0090106076c00a804300fa169c0ef809303ce0c6c037805529be06bc03d407d8012076c00a81e70636020c021823b035e16cc065805506760794258807d09f1032e27a84e70bee0102041c009003200540218141113d01ee32f80f5035501be02184b30cbe024a031c3b90069010627c82b3286e0eac069920e8033010400481db008608ec0078019095a12c418381b28033010c00a800903b6010403d80cb00c607a43928d230476003c2d980930472006418396cf029e03aa00cc00903b6010403d800f008608ec03180150032032c0f4872504a60a4c1658083087e01bc07440638012076c00a804100f6032c021823b001e16cc04982390636079c10c9379095a065c19d860501ee018c6ce812107d103de0bc8d4b0e62042a065c0430476003c04982390636079c00485ef04be0cec075805504324de4012809902121bc4860407b808200240ed831b002a079c021823b1d6a0ebc1d584ad04a60a4c03d81af0b660cec37880cb02f21cc4275810b02ed032e0d781e7008634840d3840d01ed01ee020800903b60ebc75a80150086348c0f487210e4a003cb67840d0239010600c80150012010c01e804103da0254105827103d21b1c0bc85e71d9201ec09686ad28c204cc0ec83610772100423b84a08033005400481db008608ec2b08019007a01040f68095012609c411b80cb058207e2065c0cb037a055c18540cb8a2615840f384910b1e05e418e873107823b2423780b6803300240ed801903c20eaa00cc0090ac2010c0ed8019099e0a842898043047600240ed801503ce003c2d9857904a60cec25884f9003205e410c91ad0126163c11c82370e6217c407b842f00f63b241ae92e10d5a3b5200ac00902360054028c6d302990056021800903a60054139823902361a9400c81790322003413c891b03b6014402b8227007a0c1c04740518a1a032c11282270e52014430c40cb839e032c28c411b83a6005413c82730472246c0218095019605fc00481db008210e496d9379060e046a0d5c20506a901de00c94b4802b074c00a806f808608ec1058043012606c400481db007a4de418383af00f202cc0fa806f098201ac03c803d03b606b42d9843f01de15f43ce8434802b082c01e85690086103400481db0476003c0498015046e009400681ab075601da0d5c00f0012076c0d585b310f906ae0218095098205e40378053007a002403a81ab039e06420d5c179059612b400481db063a0fa40d5810a84170024021809304c603aa0fcc0190cd1074e021800903a607b601e81418282024a0e9c1af0012076c02182050126097c0e9835500aa03aa0e9c0430126097c00481db081a06bc02b81d308720c1c04780ea81d30df407441db8ba6173403c417582ea072a0ebc6292c91073600c81d8834706c40d140bfa8c202fc2b781d8801300241668043039a07460ba8092839f07e422d41cd8086002416682e50397089c02b41bd812a174c26784c50615002e218856905f5002602183b3012a003c2e983ab0616002400580190a32133a0ddc043012906460c880070d6a1ab418241adabea0532085cd771aca))) (q (q (ReplayFast.packedGroup 6 0x439980310ad24d4c0218120803b05d4049401b8002007c01882c3019e100420f801b088e512cb67887b0881006e0f584010372212444b831f03d610040dc8849112e21ac2ad811f019e107c3998731058600bc220947b10ba019400d8021091a0ad400e401b83d610040dc80691092225c01a80ff112a21bc253855b019e107c1c684b70832006c10381c124d612341d893d900f248641918673004500d6435811f03c60714214402f85be015a013c25d08d9007e00f88f7083d007e1158441235a10440a98123022e0372000c001012a007c0008093000a3ada000c01f0062000402285d50496089c0c38e1d1e3a3e846eb80a303110006018801f008e010c01a85d50496016c11381870c3e014402580011ea636fc702802f10260bc41088efc800311941108e2106023c7c6ee80a3004e08343f387e3019e03b43ef881f000208d409a82e70081012e4fc82212d2900d6021816f04620db401a82a70436015a01ac14700863e24019804b03ce086c10881711e1e00d40a5404b828e0654098826100f607ec7878171009601b401a824880f70f5c0fb8138808f007c0188639008a09040b7401f806201ec31c811f02de0274102836d012a002400785cf043a04bc9f88239032a1cd40f4801f008e02fc00d407b806201ec7d38095043a04bc41282391c8a3e2401a824480f703cc07b862d0c5218bc2e480d50bf6003c0488767013e0c240f580a1080209cc049821d030617ac03d8116814307ac04f80f70c5a18ac314862f0bf615e42b180fd014202dc13b91ad082102860f5827f06220d9204fc0d5001e172407b862f034201dc315814905463eac0bf409180623afa03dc2b503f900be7028f111c823cf4051839b10ae00ba018c72d0e3e00c4394872b0ba2089c028800900f602062e881f900ee572cb0b800f041215a4089810b02da03bc07880e680f7029c6b2403180620252024cebb1cf6090475b403182fe10542ec87290e561cb4111954f0092056c0188283046202741164049acd20654098804908b2039a024c6350032063c7b8807a806b003c0ca8095008602e420d803503fe38647c485cf040a3e2c13386c3008e38f40948443014201243184035812a010c1f7841b0172065400780351c3e0904102811f1c3a38842e785e9019205dc02382b5071e02fc10e8f5b0bea0d9c22e40478bd218d4132811a806b108c75d4031827a0a0a005c0b100ca033c072800f00ae05fc0f3808f008e020403a80ff06ea07241c980a90a9e002c2b48031006a3aa4048838f03ca20b40d7409188da20b421d403580ca11a40e99057071e0ce422780051e7a38f420280a51e3100c604f8263105a04ac22f4005806a16fc0dd8201000a0614110802b00620c0c16d8009069a0694404900311d209841a84031800a06ec01a82010b7e4f140db88091016400c41488e90062024413282611bf902461b1827c806316fc9e282211bdd00160dd82210122031c0728e2b02b2031c04881bb006a080407285bf000a02b471740058122031c07281bb006a08042df82c50062030c002826101f60b62056c057011e039412580ad1c5a00247148de1036e202c414880f10b206d41c786ed061209f2063c24b0bf605d2048c24b0056031a01ac02b0496031c0dd822104963954048862f006a092c72782610376092c0808e49050e379a080c24b0122039471240918376088412585fb047e045400481010396039a024c0490121072e13681ca822b06ec110824b0056045211fc1bb0442092c015823f022b0454778423f8376092c2fd8009047e096c1308da3050236146cd8d7f1b220a1e0198637201d0a062fd85df0502378c71889b91c650a069dd87db0fba400c3f2900f0535096e1108eef1b3e38d46fc8033041a3b6211fc24b04be072a0ddc1bb0496392a0ddcde90bf606ec1258174837700c401581bb000a028407d823f01ca389a11fce3b04be3be20ddc5bf276502b63be80ac805708c414081bb0c5e00ac01a8e70805706ec125823104b6119408a8e031db636f47738005005506ee1188281047e06ec79d428188ca0f2c0664035806a174c0fc41538ac60472081c22b0345018e0318152817f040c0a94023817e054a00cc1530032008a014c02902a5045e08b8152806b006401a405980b2054a042c08502a502b60a98019015901a6034815284ff0a040a9406180c2054a13dc019050d053e0a98019029d027e00c809f02a5035e00c80d702a509e600c88c880b7054c00c805a83ff07fc0a94007800e054a044c15300320222092c12502a509a61348152814f029c0a941c18382054a13bc79702a509ce411815284e30bf40a9426f8ca6054a043c019010d098e00c84bb02a504ae00c812b02a505460a8815284bb27b40a942599326054a090c1530032048212bc85502a5046e08d815284ab25dc0a9410b82a600640854253919a054a07bc01901ee054a122c0192c4d08f6265815281ab054c00c80d48197054c00c80ca80ef006403b42398032529211bd43102a5089e0a98019272908968758152844700643ea42218d56054a10cc67b02a5084e00c8c9e8417006465042058d4e054a0fcc01903f107d600c8c6683e7006468141f1803234120f6c01916dd07ae00c84a083d3006462f41e58032127a0f0c0191735077e00c8b0083b7006458741d98032) (ReplayFast.packedGroup 6 0x1f44002405ba58e000a02cd23f000501561c7800280a3101c001404d8aae000a025c55300050006000893c809300045284047864e0012022c4250005010e0e88002807306f400140378372000a019c0011a1d00c60008b3c8057000459b402780022cd2012c00115bd008e0008b10802b000459c4011800231da006c00118f9002e0008b66800f000c01280cc8003001400387650112006c005817b01ce00041ba836907a607ba005c1c9000f0014001800d0eca047c005825101aa001c0b080890022172407b8085044e18ac317823b002a01840e6835b0e421cbc1ab8023132e009c135804c804f0c3c15b834105b60ba405180330466401a003c003004e003408f800b04a21d94176800705de18a401580d6804f000c3b2811f001609442e48227002a00341768343083a0b22006c0030022047c00582510eca00340fc862f01aa009c07380d30032022c02b40278406024c10f8182804715f4a788275042a017a008c0030eca047c0058251001a089c031400d8006047c00582510eca17242ce802301ad002e002876500020c241ef836903160d6a002c005001646b40548569001a10040188446801b015c005828f008a000438691ad0afa0774066808b011e002400880e70452020412f8194800b000c005828f0e1a46b401b854b02d2010c013845f084e003413484a5113653c41ab9517117219cc01c800508cd009e005828f008601dc7f2816902da46b401b800100ae009c31986070802107c48584408087010c04a404580160a3c224404382d6002c14780890e1a05fc1e980db01de05ca01ec269000500e62ea80ca806f057c0054031800602ac91f402782fe003c03f40058006074404a80930c7200140d9400b80161042012c1bd016100360018331250609a2005c00b05a20e4c0bf816b007a0434007800d0049004e0018553080608da005c003019e00dc00980390016104c01881230912054401340318006002c0678013082600dc01c855b24fa1142005c003045600c43c6822b06b6033c0058fbb00a900e600180cf0f1a00dc3a7801308aa04b411583d906b6117c22e8553037213f446c800b0e0e3eec2524037807a04240218083084e00f411580790f1a020c1ad80370006010c01e822b0106117c0dc80388087000c08f8765007a1e3403c822b001e0d6c00080371d7605640bf80d500ee3c0c0838291034100f60098440807306742524037824e01bc16b814d142245040998247033d00c60dc8400805f03440ac813b0165004e0678031012e00c40178013026a1e3401b842708ce03841388079003d00de001803708fa095421e40378006156c009878d06b600dc232803d001600e201ec01308e649f4acd8079003e11ea01cc0030e8a156c08f81dd0806049413785fb10d2233c212876b071a1b8c4d9809a806f1e341ad80708063000c01781bd006200d600c80b08063000c01780130ac600c42138467044a21d44708257023900c600185070ab61d140188119091a000c2ba8403044a08f443884d3049e221a018c00308fa095410c843d04a6097421d402f883e004c3c68031005e0d6c15a8070806315ec0918003037a004c3c6835b001604d40588d4705160f140bf8df100123aa414284230842106475d816501aa01dc2e4807901d2050403e882f2986053a017c2a500d5004e190808300260cd420f4013a07a10040018135207a0c8404181b9038d0036039817a800707ac0678003001a004c0c9903d03c1004e00680130346000c115903d0355004e0068013034640f400191ad0361004e001800d002609c40d1903d024607ca009c00d0006054c0f88099016604140ea400d801a000c0c8400d831a004c017803102be00c42b7800d0132082a018c155005211940ae827b03ea05e40ec402f8026063419793d92b76238c3c982190ce6003c017815504f2055c23286f7098a070c089817c805f566c04c81d8804303fc0684013802607a41ec81de802712d40098021031a09e40fa402180260084001802f030207b2017c083000616040d8835b04260cbc07c40138006063400980830321004e01081d9064e004c0ef8719001e0b441c982cf08c205ec1c34013800606ac1ab895305ee004c0e74021805e0084001818d11ea07a41ec828f035500be010818d234e23d40d68197033607a2010c15f00f20e4c2c08003032606c41ad819d08ca01c200fc15900de04cc06b4003819e06340f5801f00060d2408e401f8042068a001c02103461d94010800306b6033c017815e8007007c09a81eb00e2002475480f3061215a40bf8df100061f9c40680371cae530c06f824b009204bc1ef4021a35646b400f815303ea23dc0c682710622055a00fc1df020616040f58765019e007c000802f00420d6c1ef402f83d60d240c640218e1a15f40bf851b001e0a2c08e8533015e00f40b385ad01ad007e0f5828b019e069c1a4811d0ad207a47d9889520f6007c0f5938f0286076a00fc15f0359006e0e4817f00ae05b40b580c080231cf4046873880030004010873106b6007c00d803102be0c24067817f00ae0b7c16a81372022004410d80950126008e00282428023015c0af83090e92033c043800f002200740738465037e02ec38980590ee2233c46b8fe72156093458395ad16c5008600f80010456158c398817f042e083c01c801c803f)) (q (ReplayFast.packedGroup 4 0x4c5af4003800a0004001800d82b200bc049803b26f9000e000828f000600dc0308b0c8007000c0028b0680170a3c000400580020a3c000800f0106015c06c8070800746b40a9800304562be48d38b0c800300042b180a90036022402b817b06ea0f4c09f823b01ee0072000c00100f2001c004802d003215ec069801f02be05641ad81950126035c06a869703ae043c13a84e109e6066402f8215092e08440028052800300b40678039001a000400b800a8003000400a8049033600ca000c02d00720004221803480030044013802d000200ac02c80ff019e0094a30803f005a00e40af814300620674011403f809600b467c889528024a1401895170045000606980010ad20f1c0bf843900ae01d4073401187b2012c0168cf9112e01bc0084033805a05fc008800d01fe016200dc00f003500b604b80730066013c02180cf019a06540bf809301ae039403b803f0c5201ec05e80eb028a00b41918173008203d407982f500ba018a03dc04f019a039404480c4809f015c04780e68087010c12580570116099c0274043812a18bc07b8057011e0072019c037008600ca039c2b5000d0016088800480e3038c00240298052001200bc1550009000e0028017000501be18f800280db0964001406b9056000a034d0a300090196966800480c3) (q (ReplayFast.packedGroup 3 0x5342004c003001631fa001c003000200f4282889921b20024014802100c900260028003007a22547f380cf000e01a45aa4005800a00340004007819e0044009800f000e000c0058c6b04e231fa003c0010006004400980691002436443087ff1f8e21ac4208163008e0464003807308ca00242838015002e013402a805b00d6112c07f86e328c208bc31c806d008a14a41c28051035202d43f3830d00ce0ed41ea4017801e31ca00ad37d0001004e5b1800f8006004c01b8011002e002c0bf80ff00b201cc0074013802600049be8009000d004e00180370022005c5b040038006033c0028ad880230264000400f96d2) (ReplayFast.packedGroup 0 0x3207a0002001c0cf000600140048b63000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30675 : (runProg 6 (evenMask 217) (s30675,get4 s30675 0) p30675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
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
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h64 h70 h78 h80 h87 h88 h90 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30675 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1002,Z4527,Z1002,Z1002⟩,⟨Z1890,(R Z5480 u22 22),Z1890,Z1890⟩,⟨(R Z2650 u60 60),(R (R Z6974 u70 70) u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z179,Z3713,Z179,Z179⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R Z4795 u8 8),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z2080,(R (R Z5648 u26 26) u90 90),Z2080,Z2080⟩,⟨(R Z2810 u23 23),(R (R (R Z7352 u16 16) u64 64) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z463,(R (R (R Z3999 u8 8) u26 26) u90 90),Z463,Z463⟩,⟨Z1516,(R (R Z4983 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u43 Z2246 43),Z5816,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3011 43),Z7525,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R (R Z4320 u22 22) u26 26) u90 90),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5266,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,(R Z6724 u70 70),Z2435,Z2435⟩,⟨Z3205,Z7819,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,Z4588,Z1035,Z1035⟩,⟨Z1961,(R (R Z5591 u26 26) u90 90),Z1961,Z1961⟩,⟨(R u49 Z2682 49),(R (R Z7035 u64 64) u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1386,(R (R (R Z4834 u8 8) u26 26) u90 90),Z1386,Z1386⟩,⟨Z2098,Z5686,Z2098,Z2098⟩,⟨Z2840,(R (R Z7374 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z542 107),(R Z4062 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1567 u90 90),Z5017,(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R u45 Z2301 45),Z5972,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3083 124),(R Z7644 u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4423 u26 26) u90 90),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1771,Z5296,Z1771,Z1771⟩,⟨(R u113 Z2509 113),(R Z6792 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3258,(R Z7847 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1078,Z4656,Z1078,Z1078⟩,⟨(R Z1995 u70 70),(R (R Z5609 u26 26) u90 90),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2751,(R (R Z7237 u64 64) u88 88),Z2751,Z2751⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3845,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1412,(R Z4872 u8 8),Z1412,Z1412⟩,⟨Z2202,Z5737,Z2202,Z2202⟩,⟨Z2869,(R Z7399 u88 88),Z2869,Z2869⟩⟩,⟨⟨(R Z590 u16 16),Z4120,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1604,Z5197,Z1604,Z1604⟩,⟨(R u109 Z2322 109),(R (R Z6268 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3104 124),(R Z7674 u88 88),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4442 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1827 107),(R (R Z5350 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),Z6843,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1187 87),(R (R Z4736 u8 8) u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2047,(R (R Z5627 u26 26) u90 90),Z2047,Z2047⟩,⟨Z2777,(R (R Z7321 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨(R u87 Z346 87),Z3884,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1460 u90 90),(R (R Z4939 u26 26) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2228 107),Z5772,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2942,Z7447,Z2942,Z2942⟩⟩,⟨⟨(R u45 Z633 45),Z4236,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1626,(R (R Z5241 u26 26) u90 90),Z1626,Z1626⟩,⟨(R u109 Z2358 109),(R Z6476 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3151 109),Z7776,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z4467 u26 26) u90 90),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1870,(R (R (R Z5439 u22 22) u26 26) u90 90),Z1870,Z1870⟩,⟨(R u49 Z2579 49),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1006,Z4536,Z1006,Z1006⟩,⟨(R u109 Z1918 109),(R Z5484 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2662 124),(R Z7002 u70 70),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z183,Z3722,Z183,Z183⟩,⟨Z1292,(R (R Z4802 u8 8) u22 22),Z1292,Z1292⟩,⟨Z2085,Z5654,Z2085,Z2085⟩,⟨Z2818,(R (R Z7358 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨Z489,(R Z4006 u8 8),Z489,Z489⟩,⟨Z1523,(R (R Z4987 u26 26) u90 90),Z1523,Z1523⟩,⟨(R u107 Z2269 107),Z5834,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3019 43),Z7533,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4328 u22 22),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5270,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6767 u16 16) u80 80) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3209,(R Z7829 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1040 u88 88),Z4604,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1966,(R (R Z5596 u26 26) u90 90),Z1966,Z1966⟩,⟨(R u113 Z2708 113),(R (R Z7061 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3774,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1391,(R Z4844 u8 8),Z1391,Z1391⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5708,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2846,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4072 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1576,Z5027,Z1576,Z1576⟩,⟨(R u45 Z2309 45),Z6000,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3091 124),(R Z7653 u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4427 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1779,Z5309,Z1779,Z1779⟩,⟨(R u113 Z2513 113),Z6798,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3263,(R Z7852 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1126,Z4680,Z1126,Z1126⟩,⟨Z2012,(R (R Z5613 u26 26) u90 90),Z2012,Z2012⟩,⟨Z2762,(R (R Z7293 u16 16) u80 80),Z2762,Z2762⟩⟩,⟨⟨Z331,Z3861,Z331,Z331⟩,⟨Z1421,(R Z4879 u8 8),Z1421,Z1421⟩,⟨(R u43 Z2210 43),Z5749,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2878,Z7405,Z2878,Z2878⟩⟩,⟨⟨Z599,(R (R Z4201 u26 26) u90 90),Z599,Z599⟩,⟨Z1608,(R Z5210 u22 22),Z1608,Z1608⟩,⟨(R u109 Z2326 109),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3115 45),(R Z7679 u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4449 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1837,Z5372,Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z6858,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3319⟩⟩,⟨⟨⟨Z156,Z3671,Z156,Z156⟩,⟨(R u87 Z1191 87),(R Z4743 u8 8),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2051,(R (R Z5632 u26 26) u90 90),Z2051,Z2051⟩,⟨Z2781,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2781,Z2781⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3906,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1471,(R Z4955 u22 22),Z1471,Z1471⟩,⟨(R u107 Z2233 107),Z5778,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2968 u26 26) u60 60),Z7463,(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4252,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1647 u64 64),(R (R Z5246 u26 26) u90 90),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6552,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3176,Z7784,Z3176,Z3176⟩⟩,⟨⟨Z990,Z4478,Z990,Z990⟩,⟨Z1877,(R Z5446 u22 22),Z1877,Z1877⟩,⟨(R u113 Z2602 113),(R (R (R (R Z6920 u16 16) u70 70) u80 80) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1017,Z4552,Z1017,Z1017⟩,⟨(R u109 Z1931 109),(R Z5493 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2668 124),(R Z7011 u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z187,Z3739,Z187,Z187⟩,⟨(R Z1304 u90 90),(R (R (R Z4826 u8 8) u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2089,Z5665,Z2089,Z2089⟩,⟨(R u87 Z2822 87),(R (R Z7364 u16 16) u80 80),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z500,(R Z4016 u8 8),Z500,Z500⟩,⟨Z1549,Z5000,Z1549,Z1549⟩,⟨(R u107 Z2273 107),Z5848,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7577 u64 64) u88 88),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4342 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1743,Z5275,Z1743,Z1743⟩,⟨(R Z2483 u80 80),Z6779,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R Z3234 u64 64),(R Z7836 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1064 u22 22) u23 23),Z4616,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1980,(R (R Z5600 u26 26) u90 90),Z1980,Z1980⟩,⟨(R u113 Z2718 113),Z7068,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3813,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1400,(R Z4851 u8 8),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5715,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z558 107),Z4088,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1584,Z5035,Z1584,Z1584⟩,⟨(R u109 Z2313 109),Z6202,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3096 124),(R (R Z7659 u64 64) u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4431 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,(R (R Z5341 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2517 113),(R Z6819 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1142 u70 70) u88 88),Z4702,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2020,(R (R Z5618 u26 26) u90 90),Z2020,Z2020⟩,⟨Z2769,(R (R Z7301 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z335,Z3874,Z335,Z335⟩,⟨(R u124 Z1446 124),(R Z4899 u8 8),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2216 43),Z5759,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2889 u88 88),(R Z7424 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z612 u80 80),Z4206,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u87 Z1612 87),(R Z5218 u22 22),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2330 45),Z6330,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3134 109),(R (R Z7686 u64 64) u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u87 Z967 87),(R (R Z4453 u26 26) u90 90),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1856,(R (R (R Z5431 u22 22) u26 26) u90 90),Z1856,Z1856⟩,⟨(R u113 Z2553 113),(R Z6868 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3324⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3682,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R (R Z4771 u8 8) u26 26) u90 90),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2057,(R (R Z5637 u26 26) u90 90),Z2057,Z2057⟩,⟨Z2786,(R (R (R Z7336 u16 16) u80 80) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3970,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1492,(R Z4960 u22 22),Z1492,Z1492⟩,⟨(R u107 Z2237 107),Z5785,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z2975 124),Z7476,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u109 Z657 109),Z4276,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5256,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6610,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3182 u64 64),(R Z7793 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z994,Z4496,Z994,Z994⟩,⟨Z1881,(R Z5455 u22 22),Z1881,Z1881⟩,⟨(R u113 Z2613 113),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3503,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,Z4572,Z1025,Z1025⟩,⟨Z1950,(R (R Z5587 u26 26) u90 90),Z1950,Z1950⟩,⟨Z2673,(R (R Z7021 u64 64) u70 70),Z2673,Z2673⟩⟩,⟨⟨Z191,Z3760,Z191,Z191⟩,⟨Z1381,(R (R (R Z4830 u8 8) u26 26) u90 90),Z1381,Z1381⟩,⟨Z2093,Z5674,Z2093,Z2093⟩,⟨(R u87 Z2831 87),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4044 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u78 Z1559 78),Z5013,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2277 107),Z5862,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3044 107),(R Z7617 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z767,(R Z4366 u22 22),Z767,Z767⟩,⟨Z1754,Z5283,Z1754,Z1754⟩,⟨(R u49 Z2505 49),Z6785,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3238,(R Z7841 u64 64),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1071 87),Z4636,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z1991 u70 70),(R (R Z5604 u26 26) u90 90),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2734,Z7087,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3829,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1408,(R Z4857 u8 8),Z1408,Z1408⟩,⟨Z2176,Z5723,Z2176,Z2176⟩,⟨(R Z2864 u64 64),(R (R Z7392 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4104,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1599,Z5049,Z1599,Z1599⟩,⟨(R u109 Z2317 109),(R (R Z6258 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3100 124),(R Z7668 u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4436 u26 26) u90 90),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u43 Z1802 43),(R (R Z5345 u26 26) u90 90),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2521 113),(R Z6823 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1146 u70 70),Z4716,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2032,(R (R Z5623 u26 26) u90 90),Z2032,Z2032⟩,⟨Z2773,(R (R (R Z7308 u16 16) u80 80) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u87 Z342 87),Z3880,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1456,(R (R Z4924 u26 26) u90 90),Z1456,Z1456⟩,⟨(R u43 Z2222 43),Z5766,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2924 113),(R Z7429 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4216,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1617,(R (R Z5237 u26 26) u90 90),Z1617,Z1617⟩,⟨(R u45 Z2335 45),Z6372,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3143 109),Z7750,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z971,(R (R Z4462 u26 26) u90 90),Z971,Z971⟩,⟨Z1863,(R (R (R Z5435 u22 22) u26 26) u90 90),Z1863,Z1863⟩,⟨(R u113 Z2557 113),Z6878,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3339⟩⟩,⟨⟨⟨Z175,Z3707,Z175,Z175⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z4779 u8 8),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2066,(R (R Z5642 u26 26) u90 90),Z2066,Z2066⟩,⟨Z2793,(R (R (R Z7340 u16 16) u80 80) u88 88),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3990 u8 8) u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1497,(R (R Z4979 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u107 Z2241 107),Z5803,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2986 124),(R Z7506 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4312,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1675 u80 80) u88 88),Z5260,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6688 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3189,Z7809,Z3189,Z3189⟩⟩,⟨⟨Z998,Z4520,Z998,Z998⟩,⟨Z1886,(R Z5473 u22 22),Z1886,Z1886⟩,⟨Z2626,(R Z6943 u70 70),Z2626,Z2626⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1003,Z4529,Z1003,Z1003⟩,⟨(R u45 Z1892 45),(R Z5481 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2652 u60 60),(R (R Z6979 u70 70) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z180,Z3715,Z180,Z180⟩,⟨Z1254,(R Z4797 u8 8),Z1254,Z1254⟩,⟨Z2081,(R (R Z5649 u26 26) u90 90),Z2081,Z2081⟩,⟨Z2815,(R (R Z7353 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z474,(R (R (R Z4000 u8 8) u26 26) u90 90),Z474,Z474⟩,⟨Z1517,(R (R Z4984 u26 26) u90 90),Z1517,Z1517⟩,⟨(R u43 Z2247 43),Z5821,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3015 43),Z7526,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4322 u22 22),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5267,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2446,(R (R Z6730 u64 64) u70 70),Z2446,Z2446⟩,⟨Z3206,(R Z7822 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1036 u88 88),Z4592,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1962,(R (R Z5592 u26 26) u90 90),Z1962,Z1962⟩,⟨(R u49 Z2688 49),(R (R Z7036 u64 64) u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3765,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1387,(R (R (R Z4836 u8 8) u26 26) u90 90),Z1387,Z1387⟩,⟨Z2099,Z5691,Z2099,Z2099⟩,⟨Z2841,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z545 107),(R Z4064 u22 22),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1572,Z5019,Z1572,Z1572⟩,⟨(R u45 Z2306 45),Z5976,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3085 124),(R Z7646 u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z776,(R (R Z4424 u26 26) u90 90),Z776,Z776⟩,⟨Z1772,Z5301,Z1772,Z1772⟩,⟨(R u113 Z2510 113),(R Z6794 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3260,(R Z7848 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1082 87),Z4666,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1996,(R (R Z5610 u26 26) u90 90),Z1996,Z1996⟩,⟨Z2755,Z7279,Z2755,Z2755⟩⟩,⟨⟨Z328,Z3847,Z328,Z328⟩,⟨Z1413,(R Z4874 u8 8),Z1413,Z1413⟩,⟨Z2203,Z5742,Z2203,Z2203⟩,⟨Z2872,Z7401,Z2872,Z2872⟩⟩,⟨⟨(R Z591 u16 16),Z4192,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1605,Z5198,Z1605,Z1605⟩,⟨(R u109 Z2323 109),(R (R Z6270 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,(R Z7675 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4444 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1828 107),(R (R Z5351 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),Z6845,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨Z139,Z3656,Z139,Z139⟩,⟨(R u87 Z1188 87),(R (R (R Z4738 u8 8) u26 26) u90 90),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2048,(R (R Z5628 u26 26) u90 90),Z2048,Z2048⟩,⟨Z2778,(R (R Z7323 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z348,Z3885,Z348,Z348⟩,⟨Z1466,Z4942,Z1466,Z1466⟩,⟨(R u107 Z2229 107),Z5773,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,Z7448,Z2946,Z2946⟩⟩,⟨⟨(R u45 Z634 45),Z4240,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1627,(R (R Z5242 u26 26) u90 90),Z1627,Z1627⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6477 u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3153,Z7779,Z3153,Z3153⟩⟩,⟨⟨Z982,(R (R Z4468 u26 26) u90 90),Z982,Z982⟩,⟨Z1873,(R (R (R Z5441 u22 22) u26 26) u90 90),Z1873,Z1873⟩,⟨(R u49 Z2587 49),(R Z6886 u70 70),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1007,Z4540,Z1007,Z1007⟩,⟨(R u109 Z1924 109),(R Z5487 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2663 124),(R Z7003 u70 70),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z184,Z3733,Z184,Z184⟩,⟨Z1293,(R (R Z4804 u8 8) u22 22),Z1293,Z1293⟩,⟨Z2086,Z5661,Z2086,Z2086⟩,⟨Z2819,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2819,Z2819⟩⟩,⟨⟨(R u78 Z492 78),(R Z4008 u8 8),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z4989 u26 26) u90 90),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2270 107),Z5837,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7541,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z724,(R Z4336 u22 22),Z724,Z724⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5271,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6773 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3210,(R Z7831 u64 64),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3551,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1041 u88 88),Z4605,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1967,(R (R Z5597 u26 26) u90 90),Z1967,Z1967⟩,⟨(R u113 Z2712 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3794,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1392,(R Z4847 u8 8),Z1392,Z1392⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5709,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2847,(R (R Z7383 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z554 107),Z4076,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1578,Z5029,Z1578,Z1578⟩,⟨(R u45 Z2310 45),Z6010,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3093 124),(R Z7654 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4428 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1780,Z5312,Z1780,Z1780⟩,⟨(R u113 Z2514 113),Z6801,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1128,Z4688,Z1128,Z1128⟩,⟨Z2015,(R (R Z5615 u26 26) u90 90),Z2015,Z2015⟩,⟨Z2763,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u87 Z332 87),Z3866,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1430,(R Z4884 u8 8),Z1430,Z1430⟩,⟨(R u43 Z2212 43),Z5752,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2880,Z7406,Z2880,Z2880⟩⟩,⟨⟨Z605,(R (R Z4202 u26 26) u90 90),Z605,Z605⟩,⟨(R u87 Z1609 87),(R Z5211 u22 22),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2327 109),Z6296,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3117 45),(R (R Z7681 u64 64) u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z936,(R (R Z4450 u26 26) u90 90),Z936,Z936⟩,⟨Z1849,Z5375,Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z6859,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3321⟩⟩,⟨⟨⟨Z161,Z3672,Z161,Z161⟩,⟨(R u87 Z1192 87),(R Z4744 u8 8),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2052,(R (R Z5633 u26 26) u90 90),Z2052,Z2052⟩,⟨Z2782,(R (R (R Z7333 u16 16) u80 80) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3910,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1477,(R Z4957 u22 22),Z1477,Z1477⟩,⟨(R u107 Z2234 107),Z5779,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2970 u26 26) u60 60),Z7465,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4262 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5247,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),Z6578,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3179 u64 64),(R Z7786 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z991,Z4480,Z991,Z991⟩,⟨Z1878,(R Z5447 u22 22),Z1878,Z1878⟩,⟨(R u113 Z2603 113),(R (R (R Z6923 u16 16) u70 70) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,Z4556,Z1018,Z1018⟩,⟨(R u109 Z1936 109),(R Z5494 u22 22),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2669 124),(R Z7012 u70 70),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z188,Z3756,Z188,Z188⟩,⟨(R Z1305 u90 90),(R (R (R Z4827 u8 8) u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2090,Z5666,Z2090,Z2090⟩,⟨(R u87 Z2823 87),(R (R Z7365 u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4020 u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u78 Z1553 78),Z5003,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5849,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u107 Z3037 107),(R Z7596 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4344 u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1745,Z5276,Z1745,Z1745⟩,⟨(R Z2484 u80 80),(R Z6781 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R Z3235 u64 64),Z7837,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4620,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1981,(R (R Z5601 u26 26) u90 90),Z1981,Z1981⟩,⟨(R u113 Z2719 113),Z7075,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3820,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1403,(R Z4852 u8 8),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5716,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,(R (R Z7388 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z559,Z4092,Z559,Z559⟩,⟨Z1585,Z5038,Z1585,Z1585⟩,⟨(R u109 Z2314 109),(R (R (R Z6246 u16 16) u80 80) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3097 124),(R Z7663 u88 88),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4432 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1789 43),(R (R Z5342 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),(R Z6820 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1143 u88 88),Z4704,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2021,(R (R Z5619 u26 26) u90 90),Z2021,Z2021⟩,⟨Z2770,(R (R Z7302 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u87 Z336 87),Z3875,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1447,(R Z4900 u8 8),Z1447,Z1447⟩,⟨(R u43 Z2217 43),Z5760,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2891 u88 88),(R Z7425 u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z613 u80 80),Z4208,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u87 Z1613 87),(R Z5221 u22 22),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2331 45),Z6332,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3137 109),(R (R Z7687 u64 64) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z4454 u26 26) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1858,(R (R (R Z5432 u22 22) u26 26) u90 90),Z1858,Z1858⟩,⟨(R u113 Z2554 113),(R Z6873 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3325⟩⟩,⟨⟨⟨Z172,Z3683,Z172,Z172⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z4772 u8 8),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2060,(R (R Z5638 u26 26) u90 90),Z2060,Z2060⟩,⟨Z2787,(R (R (R Z7337 u16 16) u80 80) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z406,(R Z3976 u8 8),Z406,Z406⟩,⟨Z1493,(R Z4961 u22 22),Z1493,Z1493⟩,⟨(R u107 Z2238 107),Z5788,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2978,(R Z7502 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u109 Z659 109),Z4280,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1658,Z5257,Z1658,Z1658⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6612,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3184 u64 64),(R Z7795 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z995,Z4508,Z995,Z995⟩,⟨Z1882,(R Z5457 u22 22),Z1882,Z1882⟩,⟨(R u113 Z2614 113),(R Z6932 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3505,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1029,Z4576,Z1029,Z1029⟩,⟨Z1955,(R (R Z5588 u26 26) u90 90),Z1955,Z1955⟩,⟨(R u124 Z2674 124),(R (R Z7026 u64 64) u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z192,Z3761,Z192,Z192⟩,⟨Z1382,(R (R (R Z4831 u8 8) u26 26) u90 90),Z1382,Z1382⟩,⟨Z2094,Z5678,Z2094,Z2094⟩,⟨(R u87 Z2832 87),(R (R Z7371 u16 16) u80 80),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4048 u8 8),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1560,Z5014,Z1560,Z1560⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5868,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u107 Z3045 107),(R Z7622 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4368 u22 22),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1755,Z5287,Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z6786,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3239,(R Z7842 u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3578,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1072 87),Z4644,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1992 u70 70),(R (R Z5606 u26 26) u90 90),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2736,(R Z7112 u88 88),Z2736,Z2736⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨Z1409,(R Z4858 u8 8),Z1409,Z1409⟩,⟨Z2177,Z5730,Z2177,Z2177⟩,⟨(R Z2865 u64 64),(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4108,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1600 87),Z5052,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2319 109),(R (R Z6260 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3101 124),(R Z7669 u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z4437 u26 26) u90 90),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u107 Z1815 107),(R (R Z5346 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),(R Z6824 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u124 Z3303 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4718,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2043,(R (R Z5624 u26 26) u90 90),Z2043,Z2043⟩,⟨Z2774,(R (R Z7310 u16 16) u80 80),Z2774,Z2774⟩⟩,⟨⟨(R u87 Z343 87),Z3881,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u124 Z1457 124),Z4927,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u43 Z2223 43),Z5767,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2928 113),(R Z7431 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4220,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u87 Z1618 87),(R (R Z5238 u26 26) u90 90),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2337 45),(R Z6456 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3145 109),(R Z7753 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z972,(R (R Z4464 u26 26) u90 90),Z972,Z972⟩,⟨Z1866,(R (R (R Z5436 u22 22) u26 26) u90 90),Z1866,Z1866⟩,⟨(R u113 Z2558 113),(R Z6880 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3351⟩⟩,⟨⟨⟨Z176,Z3708,Z176,Z176⟩,⟨Z1219,(R Z4782 u8 8),Z1219,Z1219⟩,⟨Z2076,(R (R Z5643 u26 26) u90 90),Z2076,Z2076⟩,⟨Z2795,(R (R (R (R Z7342 u16 16) u64 64) u80 80) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3992 u8 8) u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1513,(R (R Z4980 u26 26) u90 90),Z1513,Z1513⟩,⟨Z2242,Z5805,Z2242,Z2242⟩,⟨Z2989,(R Z7507 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u78 Z703 78),(R (R (R Z4317 u22 22) u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1676 u80 80) u88 88),Z5261,(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6697 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3193,Z7810,Z3193,Z3193⟩⟩,⟨⟨Z999,Z4521,Z999,Z999⟩,⟨Z1887,(R Z5474 u22 22),Z1887,Z1887⟩,⟨Z2628,(R Z6950 u70 70),Z2628,Z2628⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1004,Z4531,Z1004,Z1004⟩,⟨(R u45 Z1898 45),(R Z5482 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u124 Z2659 124),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z181,Z3716,Z181,Z181⟩,⟨(R Z1278 u26 26),(R (R (R (R Z4800 u8 8) u22 22) u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2082,(R (R Z5652 u26 26) u90 90),Z2082,Z2082⟩,⟨Z2816,(R (R Z7354 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4004 u8 8),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1518,(R (R Z4985 u26 26) u90 90),Z1518,Z1518⟩,⟨(R u43 Z2249 43),Z5830,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3016 43),Z7528,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z4324 u22 22),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5268,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2456 u64 64),Z6733,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3207,Z7823,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3525,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1037 u88 88),Z4596,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1964,(R (R Z5593 u26 26) u90 90),Z1964,Z1964⟩,⟨(R u49 Z2694 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3767,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1388,(R (R (R Z4837 u8 8) u26 26) u90 90),Z1388,Z1388⟩,⟨Z2100,Z5700,Z2100,Z2100⟩,⟨Z2843,(R (R Z7377 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4069 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1573,Z5020,Z1573,Z1573⟩,⟨(R u45 Z2307 45),(R Z5984 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3089 124),(R Z7647 u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4425 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1775,Z5305,Z1775,Z1775⟩,⟨(R u113 Z2511 113),Z6796,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3261,(R Z7850 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3598,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u87 Z1083 87),Z4668,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2003,(R (R Z5611 u26 26) u90 90),Z2003,Z2003⟩,⟨(R Z2756 u22 22),(R Z7289 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u87 Z329 87),Z3849,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1418,(R Z4876 u8 8),Z1418,Z1418⟩,⟨Z2204,Z5745,Z2204,Z2204⟩,⟨Z2874,Z7402,Z2874,Z2874⟩⟩,⟨⟨Z593,(R Z4194 u22 22),Z593,Z593⟩,⟨(R u87 Z1606 87),Z5206,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2324 109),(R (R Z6272 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3108 45),(R (R Z7677 u64 64) u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z932,(R (R Z4446 u26 26) u90 90),Z932,Z932⟩,⟨(R u107 Z1830 107),Z5363,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),(R Z6847 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3314⟩⟩,⟨⟨⟨Z141,Z3658,Z141,Z141⟩,⟨(R u87 Z1189 87),(R Z4740 u8 8),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2049,(R (R Z5630 u26 26) u90 90),Z2049,Z2049⟩,⟨Z2779,(R (R Z7324 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z386,Z3886,Z386,Z386⟩,⟨Z1467,(R (R (R Z4953 u22 22) u26 26) u90 90),Z1467,Z1467⟩,⟨(R u107 Z2230 107),Z5774,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2952,Z7450,Z2952,Z2952⟩⟩,⟨⟨(R u45 Z637 45),Z4246,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1630,(R (R Z5243 u26 26) u90 90),Z1630,Z1630⟩,⟨(R u109 Z2360 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3158,(R Z7781 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z986,Z4472,Z986,Z986⟩,⟨Z1875,(R (R (R Z5442 u22 22) u26 26) u90 90),Z1875,Z1875⟩,⟨(R u49 Z2588 49),(R Z6892 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1008,Z4548,Z1008,Z1008⟩,⟨(R u109 Z1925 109),(R Z5489 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2664,(R Z7006 u70 70),Z2664,Z2664⟩⟩,⟨⟨Z185,Z3735,Z185,Z185⟩,⟨Z1296,(R (R Z4806 u8 8) u22 22),Z1296,Z1296⟩,⟨Z2087,Z5662,Z2087,Z2087⟩,⟨(R u87 Z2820 87),(R (R Z7362 u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4012 u8 8),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1547,(R (R Z4990 u26 26) u90 90),Z1547,Z1547⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5839,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7545 u64 64),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z738,(R Z4338 u22 22),Z738,Z738⟩,⟨Z1731,Z5272,Z1731,Z1731⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6774 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3211,Z7833,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,Z4607,Z1042,Z1042⟩,⟨Z1969,(R (R Z5598 u26 26) u90 90),Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R (R Z7066 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3800,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1393,(R Z4848 u8 8),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5710,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,(R (R Z7384 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z556 107),Z4080,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1579,Z5032,Z1579,Z1579⟩,⟨(R u45 Z2311 45),(R Z6070 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3094 124),(R Z7655 u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4429 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,(R (R (R Z5314 u22 22) u26 26) u90 90),Z1781,Z1781⟩,⟨(R u113 Z2515 113),Z6803,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1130,Z4692,Z1130,Z1130⟩,⟨Z2017,(R (R Z5616 u26 26) u90 90),Z2017,Z2017⟩,⟨Z2764,(R (R Z7299 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z333,Z3868,Z333,Z333⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z4885 u8 8),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u43 Z2213 43),Z5754,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2883,Z7408,Z2883,Z2883⟩⟩,⟨⟨Z606,(R (R Z4203 u26 26) u90 90),Z606,Z606⟩,⟨Z1610,(R Z5213 u22 22),Z1610,Z1610⟩,⟨(R u109 Z2328 109),(R Z6304 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3119 45),(R Z7682 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4451 u26 26) u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1850,Z5381,Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z6860,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3322⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3675,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1193 87),(R Z4749 u8 8),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2054,(R (R Z5634 u26 26) u90 90),Z2054,Z2054⟩,⟨Z2783,(R (R (R Z7334 u16 16) u80 80) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3926,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1489,(R Z4958 u22 22),Z1489,Z1489⟩,⟨(R u107 Z2235 107),Z5781,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z7467 u64 64),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4268,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5248,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6590,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3180 u64 64),Z7788,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z992,Z4484,Z992,Z992⟩,⟨Z1879,(R Z5448 u22 22),Z1879,Z1879⟩,⟨(R u113 Z2604 113),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,Z4560,Z1019,Z1019⟩,⟨Z1939,(R Z5498 u22 22),Z1939,Z1939⟩,⟨(R u124 Z2671 124),(R Z7013 u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z189,Z3758,Z189,Z189⟩,⟨Z1360,(R (R (R Z4828 u8 8) u26 26) u90 90),Z1360,Z1360⟩,⟨Z2091,Z5670,Z2091,Z2091⟩,⟨(R u87 Z2828 87),(R (R Z7366 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4032 u8 8),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1554,Z5010,Z1554,Z1554⟩,⟨(R u107 Z2275 107),Z5858,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3041 107),Z7599,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4356 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1748,Z5279,Z1748,Z1748⟩,⟨(R Z2486 u80 80),Z6783,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R Z3236 u64 64),Z7838,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3561,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1067 u22 22),Z4624,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1986,(R (R Z5602 u26 26) u90 90),Z1986,Z1986⟩,⟨(R u113 Z2720 113),Z7079,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3823,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1404,(R Z4854 u8 8),Z1404,Z1404⟩,⟨Z2155,Z5719,Z2155,Z2155⟩,⟨Z2859,(R (R Z7389 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z565,Z4096,Z565,Z565⟩,⟨Z1588,Z5040,Z1588,Z1588⟩,⟨(R u109 Z2315 109),(R (R (R Z6248 u16 16) u80 80) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3098 124),(R (R Z7666 u64 64) u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z4433 u26 26) u90 90),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u43 Z1793 43),(R (R Z5343 u26 26) u90 90),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2519 113),(R Z6821 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1144 u70 70) u88 88),Z4708,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2028,(R (R Z5620 u26 26) u90 90),Z2028,Z2028⟩,⟨Z2771,(R (R Z7304 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨(R u87 Z340 87),Z3876,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u124 Z1448 124),(R Z4903 u8 8),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u43 Z2218 43),Z5761,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2892 u88 88),(R Z7426 u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z614 u80 80),Z4212,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u87 Z1615 87),(R (R Z5235 u26 26) u90 90),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2332 45),(R Z6356 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3139 109),(R Z7722 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4455 u26 26) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1859,(R (R (R Z5433 u22 22) u26 26) u90 90),Z1859,Z1859⟩,⟨(R u113 Z2555 113),Z6874,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3328⟩⟩,⟨⟨⟨Z173,Z3684,Z173,Z173⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z4773 u8 8),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2061,(R (R Z5639 u26 26) u90 90),Z2061,Z2061⟩,⟨Z2790,(R (R (R Z7338 u16 16) u80 80) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z434 65),(R Z3984 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1494,(R Z4962 u22 22),Z1494,Z1494⟩,⟨(R u107 Z2239 107),Z5792,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z2983 124),(R Z7503 u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u109 Z660 109),Z4284,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1672 u80 80) u88 88),Z5258,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6622,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3186,(R Z7802 u64 64),Z3186,Z3186⟩⟩,⟨⟨Z996,Z4512,Z996,Z996⟩,⟨Z1884,(R Z5460 u22 22),Z1884,Z1884⟩,⟨(R u113 Z2616 113),(R Z6939 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3506,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,Z4584,Z1030,Z1030⟩,⟨Z1956,(R (R Z5589 u26 26) u90 90),Z1956,Z1956⟩,⟨Z2677,(R (R Z7030 u64 64) u70 70),Z2677,Z2677⟩⟩,⟨⟨Z193,Z3762,Z193,Z193⟩,⟨Z1383,(R (R (R Z4832 u8 8) u26 26) u90 90),Z1383,Z1383⟩,⟨Z2095,Z5682,Z2095,Z2095⟩,⟨(R u87 Z2833 87),(R (R Z7372 u16 16) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u43 Z525 43),Z4056,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u78 Z1561 78),Z5015,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u45 Z2299 45),Z5871,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3079 124),(R Z7626 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4421 u26 26) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1768,Z5290,Z1768,Z1768⟩,⟨(R u113 Z2507 113),Z6788,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3241,Z7843,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3581,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z4646,Z1076,Z1076⟩,⟨(R Z1993 u70 70),(R (R Z5607 u26 26) u90 90),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2742,(R Z7157 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z315,Z3831,Z315,Z315⟩,⟨Z1410,(R Z4866 u8 8),Z1410,Z1410⟩,⟨Z2178,Z5731,Z2178,Z2178⟩,⟨(R Z2866 u64 64),(R (R (R Z7396 u16 16) u64 64) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4114,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1602,Z5056,Z1602,Z1602⟩,⟨(R u109 Z2320 109),(R (R Z6262 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3102 124),(R (R Z7672 u64 64) u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z921,(R (R Z4438 u26 26) u90 90),Z921,Z921⟩,⟨(R u107 Z1818 107),(R (R Z5347 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),(R Z6826 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1185 87),Z4730,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2044,(R (R Z5625 u26 26) u90 90),Z2044,Z2044⟩,⟨Z2775,(R (R Z7314 u16 16) u80 80),Z2775,Z2775⟩⟩,⟨⟨Z344,Z3882,Z344,Z344⟩,⟨(R u124 Z1458 124),Z4929,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u43 Z2224 43),Z5768,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),(R (R Z7433 u64 64) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,Z4224,Z618,Z618⟩,⟨Z1621,(R (R Z5239 u26 26) u90 90),Z1621,Z1621⟩,⟨(R u109 Z2356 109),(R Z6458 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3147 109),(R Z7765 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z4465 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1867,(R (R (R Z5437 u22 22) u26 26) u90 90),Z1867,Z1867⟩,⟨Z2575,(R Z6882 u64 64),Z2575,Z2575⟩,Z3352⟩⟩,⟨⟨⟨Z177,Z3710,Z177,Z177⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z4786 u8 8) u26 26) u90 90),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z2077,(R (R Z5645 u26 26) u90 90),Z2077,Z2077⟩,⟨Z2801,(R (R Z7344 u16 16) u80 80),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z3997 u8 8) u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1514,(R (R Z4981 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u43 Z2243 43),Z5812,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2997 u90 90),(R (R Z7511 u64 64) u88 88),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u78 Z716 78),(R (R (R Z4318 u22 22) u26 26) u90 90),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R Z1677 u80 80) u88 88),Z5262,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6708 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3195,(R Z7811 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z1000,Z4523,Z1000,Z1000⟩,⟨Z1888,(R Z5476 u22 22),Z1888,Z1888⟩,⟨Z2634,(R Z6951 u70 70),Z2634,Z2634⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1005,Z4532,Z1005,Z1005⟩,⟨(R u45 Z1899 45),(R Z5483 u22 22),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2661,(R (R Z7000 u64 64) u70 70),Z2661,Z2661⟩⟩,⟨⟨Z182,Z3719,Z182,Z182⟩,⟨(R Z1279 u26 26),(R (R Z4801 u8 8) u22 22),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2084,Z5653,Z2084,Z2084⟩,⟨(R u87 Z2817 87),(R (R Z7356 u16 16) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4005 u8 8),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1519,(R (R Z4986 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u43 Z2251 43),Z5833,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3018 43),(R Z7530 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4326 u22 22),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5269,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2457 u16 16),(R (R Z6764 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3208,(R Z7826 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1038 u88 88),Z4600,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1965,(R (R Z5594 u26 26) u90 90),Z1965,Z1965⟩,⟨(R u49 Z2700 49),(R (R (R Z7056 u16 16) u80 80) u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3773,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1390,(R Z4838 u8 8),Z1390,Z1390⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5707,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2844,(R (R Z7379 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4070 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1575,Z5021,Z1575,Z1575⟩,⟨(R u45 Z2308 45),Z5992,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3090 124),(R (R Z7651 u64 64) u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4426 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1778,Z5308,Z1778,Z1778⟩,⟨(R u113 Z2512 113),Z6797,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3262,(R Z7851 u64 64),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z88,Z3599,Z88,Z88⟩,⟨Z1093,Z4676,Z1093,Z1093⟩,⟨Z2009,(R (R Z5612 u26 26) u90 90),Z2009,Z2009⟩,⟨(R Z2757 u22 22),(R Z7291 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z330,Z3854,Z330,Z330⟩,⟨Z1419,(R Z4878 u8 8),Z1419,Z1419⟩,⟨Z2206,Z5748,Z2206,Z2206⟩,⟨Z2877,Z7403,Z2877,Z2877⟩⟩,⟨⟨Z594,(R Z4196 u22 22),Z594,Z594⟩,⟨(R u87 Z1607 87),(R (R (R Z5209 u22 22) u26 26) u90 90),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2325 109),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3111 45),(R Z7678 u88 88),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4448 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1833,Z5364,Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R Z6855 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3317⟩⟩,⟨⟨⟨Z150,Z3660,Z150,Z150⟩,⟨(R u87 Z1190 87),(R Z4742 u8 8),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2050,(R (R Z5631 u26 26) u90 90),Z2050,Z2050⟩,⟨Z2780,(R (R Z7326 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3898,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1468,(R Z4954 u22 22),Z1468,Z1468⟩,⟨(R u107 Z2232 107),Z5777,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2963,(R Z7452 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u45 Z638 45),Z4248,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1636,(R (R Z5245 u26 26) u90 90),Z1636,Z1636⟩,⟨(R u109 Z2361 109),Z6502,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3165,Z7782,Z3165,Z3165⟩⟩,⟨⟨Z989,Z4476,Z989,Z989⟩,⟨Z1876,(R Z5443 u22 22),Z1876,Z1876⟩,⟨(R u49 Z2591 49),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1009,Z4551,Z1009,Z1009⟩,⟨(R u109 Z1930 109),(R Z5490 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2665 124),(R (R Z7008 u64 64) u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z186,Z3737,Z186,Z186⟩,⟨(R Z1301 u90 90),(R (R Z4809 u8 8) u22 22),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2088,Z5664,Z2088,Z2088⟩,⟨Z2821,(R (R Z7363 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨(R u78 Z498 78),(R Z4014 u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u78 Z1548 78),Z4994,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2272 107),Z5845,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7563 u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4340 u22 22),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1742,Z5273,Z1742,Z1742⟩,⟨Z2482,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2482,Z2482⟩,⟨(R Z3232 u64 64),Z7834,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3557,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1063 u22 22) u23 23),Z4608,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1975,(R (R Z5599 u26 26) u90 90),Z1975,Z1975⟩,⟨(R u113 Z2714 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3810,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1394,(R Z4850 u8 8),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5713,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R (R Z7385 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z557 107),Z4084,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1582,Z5034,Z1582,Z1582⟩,⟨(R u45 Z2312 45),(R Z6072 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3095 124),(R Z7657 u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4430 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,(R (R Z5340 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R Z6805 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1139,Z4696,Z1139,Z1139⟩,⟨Z2018,(R (R Z5617 u26 26) u90 90),Z2018,Z2018⟩,⟨Z2768,(R (R Z7300 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R u87 Z334 87),Z3873,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1445,(R Z4894 u8 8),Z1445,Z1445⟩,⟨(R u43 Z2214 43),Z5755,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2888 u88 88),(R Z7410 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z607,(R (R Z4204 u26 26) u90 90),Z607,Z607⟩,⟨Z1611,(R Z5215 u22 22),Z1611,Z1611⟩,⟨Z2329,Z6312,Z2329,Z2329⟩,⟨(R u45 Z3121 45),(R (R Z7684 u64 64) u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4452 u26 26) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1853,Z5417,Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R Z6862 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3323⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3680,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1194 87),(R Z4750 u8 8),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2055,(R (R Z5636 u26 26) u90 90),Z2055,Z2055⟩,⟨Z2784,(R (R (R Z7335 u16 16) u80 80) u88 88),Z2784,Z2784⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3930,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1490,(R Z4959 u22 22),Z1490,Z1490⟩,⟨(R u107 Z2236 107),Z5784,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z2973 124),Z7471,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4272,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5250,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6602,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3181 u64 64),(R Z7790 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z993,Z4492,Z993,Z993⟩,⟨Z1880,(R Z5453 u22 22),Z1880,Z1880⟩,⟨(R u113 Z2605 113),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z4568,Z1023,Z1023⟩,⟨Z1943,(R Z5505 u22 22),Z1943,Z1943⟩,⟨(R u124 Z2672 124),(R (R Z7015 u64 64) u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z190,Z3759,Z190,Z190⟩,⟨Z1365,(R (R (R Z4829 u8 8) u26 26) u90 90),Z1365,Z1365⟩,⟨Z2092,Z5671,Z2092,Z2092⟩,⟨(R u87 Z2829 87),(R (R Z7367 u16 16) u80 80),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z512,(R Z4036 u8 8),Z512,Z512⟩,⟨(R u78 Z1555 78),Z5012,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5859,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u107 Z3042 107),Z7609,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z750,(R Z4364 u22 22),Z750,Z750⟩,⟨Z1749,Z5281,Z1749,Z1749⟩,⟨(R u49 Z2490 49),Z6784,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,(R Z7839 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1070 87),Z4628,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1990,(R (R Z5603 u26 26) u90 90),Z1990,Z1990⟩,⟨(R u113 Z2726 113),Z7086,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3826,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1407,(R Z4855 u8 8),Z1407,Z1407⟩,⟨Z2175,Z5721,Z2175,Z2175⟩,⟨(R Z2861 u64 64),(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z579,Z4100,Z579,Z579⟩,⟨Z1591,Z5045,Z1591,Z1591⟩,⟨(R u109 Z2316 109),(R (R Z6257 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3099 124),(R Z7667 u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z4434 u26 26) u90 90),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u43 Z1801 43),(R (R Z5344 u26 26) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2520 113),(R Z6822 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R u124 Z3301 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1145 u70 70) u88 88),Z4714,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2029,(R (R Z5621 u26 26) u90 90),Z2029,Z2029⟩,⟨Z2772,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z341,Z3878,Z341,Z341⟩,⟨(R u124 Z1449 124),(R Z4922 u22 22),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u43 Z2221 43),Z5763,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u49 Z2902 49),(R Z7428 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z615,Z4214,Z615,Z615⟩,⟨(R u87 Z1616 87),(R (R Z5236 u26 26) u90 90),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2334 45),Z6364,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3141 109),Z7735,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z970,(R (R Z4456 u26 26) u90 90),Z970,Z970⟩,⟨Z1862,(R (R (R Z5434 u22 22) u26 26) u90 90),Z1862,Z1862⟩,⟨(R u113 Z2556 113),(R Z6877 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3337⟩⟩,⟨⟨⟨Z174,Z3686,Z174,Z174⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z4775 u8 8),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2063,(R (R Z5641 u26 26) u90 90),Z2063,Z2063⟩,⟨Z2792,(R (R (R Z7339 u16 16) u80 80) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z437 65),(R Z3988 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1496,(R Z4965 u22 22),Z1496,Z1496⟩,⟨(R u107 Z2240 107),Z5796,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2984 124),(R Z7504 u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u109 Z663 109),Z4292,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1673 u88 88),Z5259,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6672 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3188,Z7808,Z3188,Z3188⟩⟩,⟨⟨Z997,Z4516,Z997,Z997⟩,⟨Z1885,(R Z5463 u22 22),Z1885,Z1885⟩,⟨(R u113 Z2617 113),(R Z6941 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3517,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,Z4586,Z1031,Z1031⟩,⟨Z1959,(R (R Z5590 u26 26) u90 90),Z1959,Z1959⟩,⟨Z2681,(R (R Z7033 u64 64) u70 70),Z2681,Z2681⟩⟩,⟨⟨Z194,Z3763,Z194,Z194⟩,⟨Z1385,(R (R (R Z4833 u8 8) u26 26) u90 90),Z1385,Z1385⟩,⟨Z2096,Z5685,Z2096,Z2096⟩,⟨Z2834,(R (R Z7373 u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨(R u43 Z531 43),Z4060,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u78 Z1565 78),Z5016,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 Z2300 45),Z5970,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3082 124),(R Z7631 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4422 u26 26) u90 90),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1770,Z5291,Z1770,Z1770⟩,⟨(R u113 Z2508 113),Z6790,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3246,(R Z7845 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z4648,Z1077,Z1077⟩,⟨(R Z1994 u70 70),(R (R Z5608 u26 26) u90 90),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2748,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2748,Z2748⟩⟩,⟨⟨Z318,Z3842,Z318,Z318⟩,⟨Z1411,(R Z4868 u8 8),Z1411,Z1411⟩,⟨Z2201,Z5736,Z2201,Z2201⟩,⟨Z2867,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z589,Z4116,Z589,Z589⟩,⟨(R u87 Z1603 87),(R (R Z5195 u26 26) u90 90),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2321 109),(R (R Z6264 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3103 124),(R Z7673 u88 88),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z922,(R (R Z4440 u26 26) u90 90),Z922,Z922⟩,⟨(R u107 Z1819 107),(R (R Z5348 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3653,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1186 87),Z4732,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2046,(R (R Z5626 u26 26) u90 90),Z2046,Z2046⟩,⟨Z2776,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R u87 Z345 87),Z3883,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u124 Z1459 124),Z4935,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u43 Z2225 43),Z5769,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2937 113),Z7445,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z631 45),Z4232,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1625,(R (R Z5240 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u109 Z2357 109),(R Z6462 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3150 109),Z7771,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z4466 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1869,(R (R (R Z5438 u22 22) u26 26) u90 90),Z1869,Z1869⟩,⟨(R u49 Z2576 49),(R Z6883 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3353⟩⟩,⟨⟨⟨Z178,Z3712,Z178,Z178⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z4791 u8 8),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2079,(R (R Z5646 u26 26) u90 90),Z2079,Z2079⟩,⟨Z2804,(R (R Z7345 u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨Z459,(R (R (R Z3998 u8 8) u26 26) u90 90),Z459,Z459⟩,⟨Z1515,(R (R Z4982 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u43 Z2244 43),Z5813,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2999,Z7523,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R (R Z4319 u22 22) u26 26) u90 90),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1678,Z5264,Z1678,Z1678⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6716 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3204,(R Z7814 u64 64),Z3204,Z3204⟩⟩,⟨⟨Z1001,Z4524,Z1001,Z1001⟩,⟨Z1889,(R Z5477 u22 22),Z1889,Z1889⟩,⟨Z2647,(R (R Z6973 u70 70) u88 88),Z2647,Z2647⟩,Z3462⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30675 ok30675)
