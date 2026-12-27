import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s37475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372081034555501134010) (lf 792724801130463270) (lf 57349)) (node (lf 1946378251) (lf 12080930868) (lf 1946378251) (lf 1946378251)) (node (lf 173726729928732) (lf 138552693194836) (lf 173726729928732) (lf 173726729928732)) (node (lf 6510321741) (lf 8560027915313891016712) (lf 6510321741) (lf 6510321741))) (node (node (lf 40134926016521) (lf 3178773) (lf 1153035866567475262) (lf 40134926016521)) (node (lf 10847144904496058220550) (lf 100065222246416) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 110514274869385) (lf 950367283044712462) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 1044923083876270092) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789794823) (lf 3375437) (lf 43432789794823) (lf 43432789794823)) (node (lf 11879669903) (lf 786460) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465414) (lf 950352991003951142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438291535) (lf 7674584206371291693076) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013707411) (lf 3506559) (lf 12013707411) (lf 12013707411)) (node (lf 7852171315) (lf 16912842876) (lf 7852171315) (lf 7852171315)) (node (lf 9002984002601856041108) (lf 140751649931332) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724936101522781798452) (lf 1071954578587369522) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1335431) (lf 14093884496544902529118) (lf 1153055656166457382) (lf 1335431)) (node (lf 86441664369572064459407374) (lf 13423108168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325175) (lf 1004392885984198664) (lf 17114325175) (lf 17114325175)) (node (lf 1040479) (lf 7674611221371986198536) (lf 1040479) (lf 1040479))) (node (node (lf 92919001391241) (lf 3178789) (lf 1153052360450097232) (lf 92919001391241)) (node (lf 26940786647049) (lf 1143997876691763224) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560226109437932765320) (lf 950357387842568212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 1153025967607234572) (lf 1908841) (lf 1908841))) (node (node (lf 13892706439) (lf 3539291) (lf 13892706439) (lf 13892706439)) (node (lf 16040386703) (lf 98966650126366) (lf 16040386703) (lf 16040386703)) (node (lf 62127843434569) (lf 950357389318963242) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911055) (lf 1153049057888632852) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108257235091) (lf 13087637532) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098977826827436180) (lf 138550545711156) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023641) (lf 130856044576876) (lf 2023641) (lf 2023641)) (node (lf 139104664461493) (lf 1098992669026058320) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2483200005) (lf 9408965512754617893054) (lf 8781451916583824146480) (lf 2483200005)) (node (lf 10805821584) (lf 16913031292) (lf 10805821584) (lf 10805821584)) (node (lf 125907840344261) (lf 122604674187272) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 7674701293364533772296) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403029131) (lf 3326251) (lf 10403029131) (lf 10403029131)) (node (lf 15637749925) (lf 138548666662936) (lf 15637749925) (lf 15637749925)) (node (lf 59928551710789) (lf 122607358967856) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108608430249) (lf 1071944681774759950) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10035389090457605750792) (lf 3228009) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11879686289) (lf 98967321215016) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595533) (lf 1004400585250062384) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488242360368) (lf 765703206855852070) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3691241495) (lf 138551552344092) (lf 3691241495) (lf 3691241495)) (node (lf 135801968418983) (lf 9298113876334496874550) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288921) (lf 7010393326728413020168) (lf 6510288921) (lf 6510288921)) (node (lf 16577781943) (lf 8781397866791225835556) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 9003056039848619868208) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 139651063988320) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512007) (lf 950367282910494732) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 1098953083654602760) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835723) (lf 3309885) (lf 112711552835723) (lf 112711552835723)) (node (lf 129205167038635) (lf 1409052) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713566560397) (lf 134154579869812) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 140747018698766) (lf 16040943819) (lf 16040943819))) (node (node (lf 97317584773257) (lf 3506547) (lf 97317584773257) (lf 97317584773257)) (node (lf 92487031319405306755432466) (lf 9298059825442386935848) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1745107) (lf 950367285460631602) (lf 1745107) (lf 1745107)) (node (lf 1153054011328954544) (lf 1071950180540858410) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1261056275853246472) (lf 1144021518340046878) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 4228341787) (lf 131954818023496) (lf 4228341787) (lf 4228341787)) (node (lf 104576584825608356753915930) (lf 765699906710355976) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1908953) (lf 936838889694953508) (lf 1908953) (lf 1908953))))) (node (node (node (node (lf 155655) (lf 8389566573) (lf 8560172046994641551398) (lf 155655)) (node (lf 10671579275) (lf 12215148598) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 17046683744) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 6272640657369000624136) (lf 8389369941) (lf 8389369941))) (node (node (lf 79791760605869319544422404) (lf 3375385) (lf 140750239924286) (lf 79791760605869319544422404)) (node (lf 15503532199) (lf 109960827043856) (lf 15503532199) (lf 15503532199)) (node (lf 119311039013061) (lf 116008007073806) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274535) (lf 140748226920460) (lf 7047274535) (lf 7047274535))) (node (node (lf 113809185431691) (lf 3408207) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040468647) (lf 927851479636181020) (lf 16040468647) (lf 16040468647)) (node (lf 131405666967751) (lf 950363986120392742) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192090831) (lf 8560036929110215540756) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7748434236364146507923) (lf 13087408144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852171301) (lf 1144026467081896012) (lf 7852171301) (lf 7852171301)) (node (lf 974937) (lf 122609506025552) (lf 974937) (lf 974937)) (node (lf 16980549875) (lf 1044939577892864062) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1597579) (lf 115457101795695841518534718) (lf 1153018273038991402) (lf 1597579)) (node (lf 88521357582479) (lf 14228414548) (lf 88521357582479) (lf 88521357582479)) (node (lf 565315) (lf 950356287525617672) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 7231916385199915925512) (lf 1826975) (lf 1826975))) (node (node (lf 6198790635083801870468) (lf 3309861) (lf 140753058496616) (lf 6198790635083801870468)) (node (lf 11342766245) (lf 98966247473176) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 1044951121959649300) (lf 1663051) (lf 1663051)) (node (lf 57731139051561) (lf 1153035863212032012) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 9346855575561) (lf 3440993) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071953479747289230) (lf 109961766567966) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843434513) (lf 950373881993625642) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946281) (lf 1153052356423565332) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136316053) (lf 102265520603164) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512780695877238806) (lf 102266795671606) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728663) (lf 17181597804) (lf 1728663) (lf 1728663)) (node (lf 2023543) (lf 1099005863165591656) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 17249050865) (lf 7674728336952530599984) (lf 10000343173)) (node (lf 319523) (lf 927851487487967304) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 140751649439752) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 7674728314962298044424) (lf 1876163) (lf 1876163))) (node (node (lf 13624500363) (lf 3309873) (lf 13624500363) (lf 13624500363)) (node (lf 15637749897) (lf 9298113859841822457880) (lf 15637749897) (lf 15637749897)) (node (lf 44535388872717) (lf 122608298491966) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241481) (lf 7674611224670521081870) (lf 15638241481) (lf 15638241481))) (node (node (lf 97316511015053) (lf 3244397) (lf 97316511015053) (lf 97316511015053)) (node (lf 16174686353) (lf 102265856147496) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595473) (lf 950373882396278832) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074417) (lf 882796797167697958) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282175639) (lf 819744752982736926) (lf 12282175639) (lf 12282175639)) (node (lf 1499317) (lf 116560715481146) (lf 1499317) (lf 1499317)) (node (lf 14564368537) (lf 6124958618387998687240) (lf 14564368537) (lf 14564368537)) (node (lf 17249001705) (lf 7674638258362913259556) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 11208302727) (lf 3293449) (lf 140749300400176) (lf 11208302727)) (node (lf 99517413499013) (lf 1144052856904466556) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 950340894765252622) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258149) (lf 720654015100207116) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835717) (lf 3178821) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 139649520484380) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 17181696160) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930667) (lf 765699907515662356) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 6493974569610265067656) (lf 3309941) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 133603213615283) (lf 918833291573428276) (lf 133603213615283) (lf 133603213615283)) (node (lf 1744981) (lf 1098994319501459506) (lf 1744981) (lf 1744981)) (node (lf 111830139851395719213236274) (lf 882802294725836848) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10805780631) (lf 900827139132686376) (lf 10805780631) (lf 10805780631)) (node (lf 8254873643) (lf 116561923440716) (lf 8254873643) (lf 8254873643)) (node (lf 2056413) (lf 936836692550746120) (lf 2056413) (lf 2056413)) (node (lf 8389615675) (lf 8781695104366632828964) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153060609606975708) (lf 8781587019075087368230) (lf 77978150488493595035746308)) (node (lf 837756402512576650) (lf 1135014320695902262) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216672799) (lf 954876377143345230) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369885) (lf 7231871349203642138632) (lf 8389369885) (lf 8389369885))) (node (node (lf 92919001325703) (lf 3375389) (lf 140750642577476) (lf 92919001325703)) (node (lf 8486322021408760414342) (lf 9664462864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119310502109321) (lf 140751649488910) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 747674511205515276) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671497359) (lf 3391829) (lf 10671497359) (lf 10671497359)) (node (lf 12819194023) (lf 1135023662652096540) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125265038) (lf 1044957720237375526) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 7674647256766074994708) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 29139004497941) (lf 10939990040) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170901) (lf 102266661453876) (lf 12148170901) (lf 12148170901)) (node (lf 778311) (lf 140751650029648) (lf 778311) (lf 778311)) (node (lf 134706483601589) (lf 140750240350270) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1089541) (lf 141304358953199) (lf 7674728333653995716650) (lf 1089541)) (node (lf 8191210140627843104918) (lf 1597536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663171) (lf 950367282642059272) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 8781442887394336833544) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7379454317793767399558) (lf 3227943) (lf 140753461166188) (lf 7379454317793767399558)) (node (lf 97318121824393) (lf 7822257240352062128152) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893214411) (lf 1098994317488193556) (lf 13893214411) (lf 13893214411)) (node (lf 13282128667113555558440) (lf 720657313769357326) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361898505) (lf 3539297) (lf 44531361898505) (lf 44531361898505)) (node (lf 1450033) (lf 10603986974) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 116009886122026) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 801730904363253796) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954862087250813074) (lf 548892) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12282388631) (lf 112162400469046) (lf 12282388631) (lf 12282388631)) (node (lf 2023623) (lf 140753461993582) (lf 2023623) (lf 2023623)) (node (lf 2023667) (lf 17181180012) (lf 2023667) (lf 2023667)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 1153029268558086192) (lf 11074117765)) (node (lf 1368227) (lf 927853686511222860) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 122606285062156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 8781587002582412951560) (lf 1892547) (lf 1892547))) (node (node (lf 9887580933094851559428) (lf 3227955) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1342130966965346338) (lf 900812289282998300) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 59929625468941) (lf 122609506451536) (lf 59929625468941) (lf 59929625468941)) (node (lf 132506789159081) (lf 7674728318260832927758) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114908697059465) (lf 3162479) (lf 114908697059465) (lf 114908697059465)) (node (lf 132503030800529) (lf 109962437656616) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178546321) (lf 116010288775216) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419314353) (lf 1071947981517602854) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12282224791) (lf 10940039198) (lf 12282224791) (lf 12282224791)) (node (lf 12148088985) (lf 139650460008506) (lf 12148088985) (lf 12148088985)) (node (lf 761931) (lf 8559928836122088685576) (lf 761931) (lf 761931)) (node (lf 17248985305) (lf 7010564478907416199204) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 13355835527) (lf 3260685) (lf 1153025970157371442) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 86871082516496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259970569) (lf 950350790370050062) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 7674485122781442850828) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891648401546) (lf 3293509) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 792728653582860428) (lf 12214255644) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989769868) (lf 950357388916310052) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13429734148749317144652) (lf 936836693356052500) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7674638256168252850312) (lf 3219847) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 6863008549520194945170) (lf 12483657786) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400632852) (lf 122608298065982) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 1071953479075741744) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876937) (lf 1409187) (lf 10268876937) (lf 10268876937)) (node (lf 1126004372998078618) (lf 139651667968076) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728715) (lf 1098966279136378888) (lf 1728715) (lf 1728715)) (node (lf 16980599027) (lf 1098968476817391652) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1335429) (lf 139105000128732) (lf 9003056034351061729318) (lf 1335429)) (node (lf 10551960965571011592206) (lf 13087752250) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819325087) (lf 950340894362599432) (lf 12819325087) (lf 12819325087)) (node (lf 138553297895628) (lf 8781397851398063046664) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 92918464454789) (lf 3440927) (lf 1153049061915164752) (lf 92918464454789)) (node (lf 57727112241189) (lf 10200776728) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 950350790772703252) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 792710507479302156) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 3490135) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040583339) (lf 6862945487022662680606) (lf 16040583339) (lf 16040583339)) (node (lf 53331750412365) (lf 1071979318001647654) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718443) (lf 8560226080294565445652) (lf 17114718443) (lf 17114718443))) (node (node (lf 83417800140907063963435012) (lf 1080971123154092056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322573461) (lf 113261777895476) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038938879508502) (lf 1071984268823871592) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443547861) (lf 140750643003460) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630585349) (lf 9445881521099734106334) (lf 8781587021274110623786) (lf 4630585349)) (node (lf 88521357598865) (lf 16107724912) (lf 88521357598865) (lf 88521357598865)) (node (lf 97926681079912863791333380) (lf 1004417075240370184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 8560090965708674318344) (lf 942181) (lf 942181))) (node (node (lf 2885787659) (lf 3195179) (lf 2885787659) (lf 2885787659)) (node (lf 11879653541) (lf 113259898847256) (lf 11879653541) (lf 11879653541)) (node (lf 13893197963) (lf 116009618112550) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 882793497424855054) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44533509398541) (lf 3309923) (lf 44533509398541) (lf 44533509398541)) (node (lf 1369155862660448272) (lf 9371873817837565493278) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 53331750363153) (lf 1098994318964588586) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722499121) (lf 90170691780644) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237015) (lf 116561319460892) (lf 1237015) (lf 1237015)) (node (lf 16577454263) (lf 131953610063926) (lf 16577454263) (lf 16577454263)) (node (lf 6510288981) (lf 5239505895649074839560) (lf 6510288981) (lf 6510288981)) (node (lf 17114783987) (lf 6494001601647080685604) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221798021) (lf 3293443) (lf 9002947953457562779696) (lf 13221798021)) (node (lf 10773132748219717271556) (lf 116561319559252) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5302198343) (lf 1004399483322499084) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 8781695088973470040072) (lf 1925283) (lf 1925283))) (node (node (lf 9887797112474035109892) (lf 3522871) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12550774955) (lf 1134999473395925020) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 14161281132) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 8781587005880947834894) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697043081) (lf 3457393) (lf 114908697043081) (lf 114908697043081)) (node (lf 63225610018867) (lf 11275075624) (lf 63225610018867) (lf 63225610018867)) (node (lf 1080978823360086160) (lf 1099000916437008432) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1153054011731804336) (lf 801734202898137130) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1261021641035644936) (lf 954870333990141982) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 100067639099544) (lf 112163608428616) (lf 100067639099544) (lf 100067639099544)) (node (lf 679963) (lf 7674512142180183867400) (lf 679963) (lf 679963)) (node (lf 2007257) (lf 8560145024297365651492) (lf 2007257) (lf 2007257)))) (node (node (node (lf 1122313) (lf 3375377) (lf 1153029269497610302) (lf 1122313)) (node (lf 8412526040113556504708) (lf 11543904272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485877768) (lf 1004399483456716814) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 792721504743063564) (lf 15638241477) (lf 15638241477))) (node (node (lf 17043571204107) (lf 3424585) (lf 17043571204107) (lf 17043571204107)) (node (lf 95119165653132) (lf 13422362652) (lf 95119165653132) (lf 95119165653132)) (node (lf 61028331806735) (lf 1044957720103157796) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574827) (lf 1098966279941685268) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 13825835086) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470204565) (lf 116011630952516) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329415253) (lf 882803394237464626) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14563942553) (lf 112161729380419) (lf 14563942553) (lf 14563942553)) (node (lf 3959857181) (lf 138552290541646) (lf 3959857181) (lf 3959857181)) (node (lf 1663131) (lf 6493992579054663139336) (lf 1663131) (lf 1663131)) (node (lf 17114816747) (lf 8560054953404329705510) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 90117) (lf 2072701) (lf 1153018272770555942) (lf 90117)) (node (lf 3959660571) (lf 13087703092) (lf 3959660571) (lf 3959660571)) (node (lf 173731159162932) (lf 139652204838996) (lf 173731159162932) (lf 173731159162932)) (node (lf 8389402717) (lf 8781388844198808289288) (lf 8389402717) (lf 8389402717))) (node (node (lf 40134926082057) (lf 3227925) (lf 1044939574403203134) (lf 40134926082057)) (node (lf 10847144912192639614982) (lf 9371765723749927010320) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035271) (lf 936826793389326350) (lf 128107132035271) (lf 128107132035271)) (node (lf 1099005867796758692) (lf 87970326347788) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 9961593097067773902854) (lf 3391821) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16040468651) (lf 16107044892) (lf 16040468651) (lf 16040468651)) (node (lf 100948774286038799349235726) (lf 1004396186532397094) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503584177088541573222) (lf 8560027921910960783380) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10403111059) (lf 3539327) (lf 10403111059) (lf 10403111059)) (node (lf 64324987412517) (lf 17047060606) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 1044951125986181200) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724904574675183108148) (lf 1098976176351641650) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1597575) (lf 14093884496544902398014) (lf 7674638261661448142890) (lf 1597575)) (node (lf 88521357615255) (lf 13423370312) (lf 88521357615255) (lf 88521357615255)) (node (lf 140200551833759) (lf 950350789967396872) (lf 140200551833759) (lf 140200551833759)) (node (lf 778271) (lf 8560054936911655288840) (lf 778271) (lf 778271))) (node (node (lf 110511187435657) (lf 3195173) (lf 1153055658985029712) (lf 110511187435657)) (node (lf 57727649128485) (lf 86871619387416) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 950363984912433172) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129454243881) (lf 7674728317161321299980) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13892837519) (lf 3318163) (lf 13892837519) (lf 13892837519)) (node (lf 16040583311) (lf 100066161770526) (lf 16040583311) (lf 16040583311)) (node (lf 44535523123217) (lf 950363986388828202) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114718415) (lf 1071938082557493268) (lf 17114718415) (lf 17114718415))) (node (node (lf 117110136283283) (lf 107214463729692) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 139650057355316) (lf 1499191) (lf 1499191)) (node (lf 1777815) (lf 130856849883244) (lf 1777815) (lf 1777815)) (node (lf 139104664330421) (lf 140751448309840) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630683653) (lf 17249067261) (lf 7231979457584931782704) (lf 4630683653)) (node (lf 88521290481808) (lf 17046986878) (lf 88521290481808) (lf 88521290481808)) (node (lf 112713432342661) (lf 1071972718918615048) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 8560145008904202862600) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3178801) (lf 11476770955) (lf 11476770955)) (node (lf 128104447385737) (lf 139648178307096) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336231399437) (lf 116010423418930) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145189) (lf 1098966279539032078) (lf 16175145189) (lf 16175145189))) (node (node (lf 10035389090457605734408) (lf 3342697) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16174686381) (lf 7822230227550390878248) (lf 16174686381) (lf 16174686381)) (node (lf 114912858316945) (lf 1004407182319927344) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312604388730732592) (lf 792724804620124198) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268893331) (lf 139651063988252) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 109963645616186) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 7674476113383164837896) (lf 5973286937) (lf 5973286937)) (node (lf 17249001717) (lf 1153012775078117412) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 1153049059767681072) (lf 2617368583)) (node (lf 99517413531813) (lf 1135039055815114787) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503843527) (lf 116007872856076) (lf 15503843527) (lf 15503843527)) (node (lf 7315726437) (lf 140746616045576) (lf 7315726437) (lf 7315726437))) (node (node (lf 95117487743109) (lf 3326269) (lf 95117487743109) (lf 95117487743109)) (node (lf 12550758539) (lf 112161729380380) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 134155385176180) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943787) (lf 1153055654555844622) (lf 16040943787) (lf 16040943787))) (node (node (lf 114909770817673) (lf 3178869) (lf 114909770817673) (lf 114909770817673)) (node (lf 102816619602099) (lf 9298086847040151207976) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728707) (lf 1044951123972915250) (lf 1728707) (lf 1728707)) (node (lf 1990771) (lf 140748898172970) (lf 1990771) (lf 1990771))) (node (node (lf 84122774184073) (lf 837761900606865448) (lf 84122774184073) (lf 84122774184073)) (node (lf 8254906427) (lf 138551887888456) (lf 8254906427) (lf 8254906427)) (node (lf 1827037) (lf 792721504474628104) (lf 1827037) (lf 1827037)) (node (lf 1153056760913527000) (lf 8781587017975575740452) (lf 1153056760913527000) (lf 1153056760913527000))))) (node (node (node (node (lf 548871) (lf 8389501021) (lf 1153029267886997542) (lf 548871)) (node (lf 12550660251) (lf 13087719478) (lf 12550660251) (lf 12550660251)) (node (lf 34638576148511) (lf 138554572243056) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820701) (lf 6494001586253917896712) (lf 6241820701) (lf 6241820701))) (node (node (lf 84122371432583) (lf 3408153) (lf 1153035866970128452) (lf 84122371432583)) (node (lf 12282290311) (lf 112159850332176) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035269) (lf 122605076840462) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 738667311950757900) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365063) (lf 3457359) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819243151) (lf 109957605818396) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092566125297862) (lf 1004407181648838694) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 1153012774004375572) (lf 16175194347) (lf 16175194347))) (node (node (lf 1220629) (lf 107212584484888) (lf 1220629) (lf 1220629)) (node (lf 7852171285) (lf 1135039059036438640) (lf 7852171285) (lf 7852171285)) (node (lf 729111) (lf 1071972723750453328) (lf 729111) (lf 729111)) (node (lf 16443662549) (lf 104464342941758) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1335443) (lf 141304358985975) (lf 1153019372550635562) (lf 1335443)) (node (lf 105014166282391) (lf 14228676692) (lf 105014166282391) (lf 105014166282391)) (node (lf 614467) (lf 1004399483054063624) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 7674638242969750470664) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379382255801213173892) (lf 3326245) (lf 1153052362060709992) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 7822230218754297856024) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302231115) (lf 116008409726996) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 1071933684510982156) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 26939175854093) (lf 3473761) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071961176731369614) (lf 112160789856286) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750395977) (lf 1004417077522071594) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 1153055654958497812) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136283269) (lf 107214866432028) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503480342) (lf 7600896327959819272246) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827015) (lf 17181696108) (lf 1827015) (lf 1827015)) (node (lf 7986896951) (lf 140753058922600) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11074084997) (lf 141304291885296) (lf 8560172052492199690288) (lf 11074084997)) (node (lf 352291) (lf 954873085252239432) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 1004380791624548364) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 8560172030501967134728) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 3326257) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8560081976655523119240) (lf 94568603435036) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928820162573) (lf 116011631378500) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241449) (lf 7674638246268285353998) (lf 15638241449) (lf 15638241449))) (node (node (lf 114908697059469) (lf 3260781) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318390276241) (lf 7600896320263237877800) (lf 97318390276241) (lf 97318390276241)) (node (lf 132505178579145) (lf 1004417077924724784) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363537) (lf 936839992696242214) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671546515) (lf 819741998096760862) (lf 10671546515) (lf 10671546515)) (node (lf 12282306713) (lf 12483035194) (lf 12282306713) (lf 12282306713)) (node (lf 1777865) (lf 6493893499862860808200) (lf 1777865) (lf 1777865)) (node (lf 2105591) (lf 8560081973902582349860) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355786375) (lf 3178765) (lf 1153052358302613552) (lf 13355786375)) (node (lf 125906229502117) (lf 83572547584016) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 116009215311886) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 6272532573176966791180) (lf 7852630117) (lf 7852630117))) (node (node (lf 774698310208405636) (lf 3195205) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292621) (lf 12080021532) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769924) (lf 950350791846445092) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727060930661) (lf 792721505279934484) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7674566190327676371080) (lf 3252619) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 102816619585683) (lf 1080962878159061044) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 950367286265937982) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 936845490254381104) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893321) (lf 954870334661230632) (lf 10268893321) (lf 10268893321)) (node (lf 138001260109995) (lf 13690994764) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810587) (lf 1044923083607834632) (lf 1810587) (lf 1810587)) (node (lf 8523833459) (lf 9003056033251550101540) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 1106053) (lf 140754468946164) (lf 1153035864956862502) (lf 1106053)) (node (lf 1946329101) (lf 12482723875) (lf 1946329101) (lf 1946329101)) (node (lf 12819325111) (lf 9372081013107238862932) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 7674593206973476683784) (lf 14832804045) (lf 14832804045))) (node (node (lf 110511187370119) (lf 3391773) (lf 1044949470007853136) (lf 110511187370119)) (node (lf 1384489) (lf 131951059927056) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 116009215361044) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 7674611223571009454092) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124972175) (lf 3424597) (lf 113810124972175) (lf 113810124972175)) (node (lf 11476983951) (lf 138546787385372) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092016033906830) (lf 116009617686566) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114734831) (lf 9002812830075578630164) (lf 17114734831) (lf 17114734831))) (node (node (lf 46731190542357) (lf 13087473688) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443154611) (lf 837768493180338228) (lf 16443154611) (lf 16443154611)) (node (lf 974919) (lf 140752455336016) (lf 974919) (lf 974919)) (node (lf 16980549861) (lf 936856485370658884) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 872488965) (lf 141304358953151) (lf 8560172049193664806954) (lf 872488965)) (node (lf 8191210140627843104910) (lf 16107044899) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 936823494854443016) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 9002803816279254106120) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7379454317793767399556) (lf 3260711) (lf 140753863868524) (lf 7379454317793767399556)) (node (lf 11342766217) (lf 9297996766251510611992) (lf 11342766217) (lf 11342766217)) (node (lf 15772262603) (lf 140751649538068) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960348811304) (lf 792721504877281294) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 44533509398543) (lf 3162467) (lf 44533509398543) (lf 44533509398543)) (node (lf 62125695639569) (lf 131951999451166) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750395921) (lf 122606955888682) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856716849) (lf 855774099891798052) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230218758660702340) (lf 1597468) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16577388723) (lf 113261912113206) (lf 16577388723) (lf 16577388723)) (node (lf 1630359) (lf 140753462091886) (lf 1630359) (lf 1630359)) (node (lf 2089207) (lf 140753461575790) (lf 2089207) (lf 2089207)))) (node (node (node (lf 13221601413) (lf 3227907) (lf 8560226095687728234544) (lf 13221601413)) (node (lf 1400995) (lf 954875284275494988) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 1004393985764278284) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 9002947931467330224136) (lf 1892515) (lf 1892515))) (node (node (lf 81000833945388945089052676) (lf 3277107) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1342130965958639626) (lf 918826688060915740) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100344827939109294114947140) (lf 127557510103144) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638012073) (lf 1153029266276384782) (lf 15638012073) (lf 15638012073))) (node (node (lf 114909770817679) (lf 3285391) (lf 114909770817679) (lf 114909770817679)) (node (lf 1080961228892078224) (lf 112161460944936) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1080978823360118984) (lf 122607358541872) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132506789224625) (lf 1098969579281874982) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282159239) (lf 13087522846) (lf 12282159239) (lf 12282159239)) (node (lf 1482921) (lf 927843784262795322) (lf 1482921) (lf 1482921)) (node (lf 1007709) (lf 1152999579059339272) (lf 1007709) (lf 1007709)) (node (lf 2105589) (lf 7674647265562168016932) (lf 2105589) (lf 2105589)))) (node (node (node (lf 11208417415) (lf 3293453) (lf 1044932977333436466) (lf 11208417415)) (node (lf 8412526040113757855906) (lf 6862945479326081286160) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874249) (lf 1004393985898496014) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 8781289767206029213708) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828891447050372) (lf 3342661) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 96768634470564) (lf 12482723868) (lf 96768634470564) (lf 96768634470564)) (node (lf 990904631520952460) (lf 950363985986175012) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13429788191944845590604) (lf 1044923084413141012) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7674638256168252833928) (lf 3391869) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8929061901273753084066) (lf 918836590108311610) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 134704738771093) (lf 1071979319612260414) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846315699) (lf 1098975076840013872) (lf 16846315699) (lf 16846315699))) (node (node (lf 14563877013) (lf 1597612) (lf 14563877013) (lf 14563877013)) (node (lf 1126004372998013082) (lf 116562057658446) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056403) (lf 140748226887688) (lf 2056403) (lf 2056403)) (node (lf 16980599019) (lf 140748495093796) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1597573) (lf 140754468896988) (lf 1153049059096592422) (lf 1597573)) (node (lf 10551960982613777399830) (lf 918841538850160698) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325179) (lf 116009215262728) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 9002758780282980319240) (lf 1826911) (lf 1826911))) (node (node (lf 110510650499205) (lf 3473695) (lf 1071971067906326608) (lf 110510650499205)) (node (lf 26940786663433) (lf 927825091356753944) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906121) (lf 950352989795991572) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 1153018271025725452) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 3359067) (lf 13892706443) (lf 13892706443)) (node (lf 16040419471) (lf 92369580261406) (lf 16040419471) (lf 16040419471)) (node (lf 62127843434573) (lf 1098994318696153126) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943823) (lf 1153035863748902932) (lf 16040943823) (lf 16040943823))) (node (node (lf 83418980840616371454885892) (lf 1144021517937393688) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12148056213) (lf 116560312827956) (lf 12148056213) (lf 12148056213)) (node (lf 1777875) (lf 1071984269629177960) (lf 1777875) (lf 1777875)) (node (lf 16443547829) (lf 1044949473497514064) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1409392645) (lf 9445881521099733975230) (lf 1153035865225297962) (lf 1409392645)) (node (lf 88521290481808) (lf 16912449571) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681115941660810297348) (lf 1044951121154342920) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 801715507710803976) (lf 876647) (lf 876647))) (node (node (lf 2885804043) (lf 3244331) (lf 2885804043) (lf 2885804043)) (node (lf 97318121808009) (lf 116558433779736) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634004080183119200394) (lf 116009886548010) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404841) (lf 936836692953399310) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 44533509398537) (lf 3342691) (lf 44533509398537) (lf 44533509398537)) (node (lf 167133284016144) (lf 9298113863140357341214) (lf 167133284016144) (lf 167133284016144)) (node (lf 62127843385361) (lf 140751649718314) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129454063665) (lf 1071946882005975076) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2080579607) (lf 13087014940) (lf 2080579607) (lf 2080579607)) (node (lf 12282290327) (lf 138550679928886) (lf 12282290327) (lf 12282290327)) (node (lf 5973385289) (lf 720652915320127496) (lf 5973385289) (lf 5973385289)) (node (lf 16577880247) (lf 7010510435711887654948) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 1153035865627951152) (lf 7231862348606289805445)) (node (lf 10773348927599102173218) (lf 1080980471888609364) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 6912811079) (lf 950357387305697292) (lf 6912811079) (lf 6912811079)) (node (lf 1990851) (lf 9003056017858387312648) (lf 1990851) (lf 1990851))) (node (node (lf 9887797112474236461060) (lf 3178813) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11611234443) (lf 1144006672784883740) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114897932) (lf 14966587500) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742763) (lf 1153035863346249742) (lf 7315742763) (lf 7315742763))) (node (node (lf 97317584773261) (lf 3482023) (lf 97317584773261) (lf 97317584773261)) (node (lf 63225878454323) (lf 131952670539816) (lf 63225878454323) (lf 63225878454323)) (node (lf 1080978823225868432) (lf 140751649767472) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1085498367650955440) (lf 855777398426681386) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10330573011789929414664) (lf 1080971123556745246) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1531963) (lf 113263120072776) (lf 1531963) (lf 1531963)) (node (lf 1007691) (lf 8559955857719852957704) (lf 1007691) (lf 1007691)) (node (lf 17248887001) (lf 9002866882067200196644) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 40134925950981) (lf 3457297) (lf 8560226103384309628990) (lf 40134925950981)) (node (lf 1368103) (lf 918828891647868944) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 950357387439915022) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 801728703997820940) (lf 15638241445) (lf 15638241445))) (node (node (lf 17043571204103) (lf 3457353) (lf 17043571204103) (lf 17043571204103)) (node (lf 96768634421388) (lf 13690830876) (lf 96768634421388) (lf 96768634421388)) (node (lf 61028197556295) (lf 116009483468836) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574823) (lf 140748226986004) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (node (lf 1482805) (lf 14228488276) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 122608700719172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 64329148440629) (lf 936846589766008882) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7969714099905612644488) (lf 116561320181844) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8389091381) (lf 139651802185806) (lf 8389091381) (lf 8389091381)) (node (lf 2056347) (lf 6567779555349635563528) (lf 2056347) (lf 2056347)) (node (lf 17114816699) (lf 7231916401692590342182) (lf 17114816699) (lf 17114816699)))))) (node (node (node (node (node (lf 548869) (lf 8389615733) (lf 7674701309857208188966) (lf 548869)) (node (lf 3959676955) (lf 1080971125033140276) (lf 3959676955) (lf 3959676955)) (node (lf 1423205655862738972) (lf 16107044960) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 6510321693) (lf 9002749773083725561864) (lf 6510321693) (lf 6510321693))) (node (node (lf 79790579942186610048679940) (lf 3277077) (lf 8781695118660283990078) (lf 79790579942186610048679940)) (node (lf 12282306727) (lf 102264245534736) (lf 12282306727) (lf 12282306727)) (node (lf 114912455614601) (lf 1044951121556996110) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 1071944681640542220) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 3457357) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819243175) (lf 16912449564) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929465358) (lf 1004399485067329574) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503521126143666995278) (lf 9002749779680795328532) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12013723795) (lf 79169333723152) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412501) (lf 954873083708735560) (lf 64324987412501) (lf 64324987412501)) (node (lf 729171) (lf 1044957723055947856) (lf 729171) (lf 729171)) (node (lf 112434676543674628493180980) (lf 140749435043890) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1204363) (lf 14093884496544365527102) (lf 8560081977201117233194) (lf 1204363)) (node (lf 88521357615247) (lf 13691805772) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325151) (lf 1004393985495842824) (lf 17114325151) (lf 17114325151)) (node (lf 1827023) (lf 9002776794681489833992) (lf 1827023) (lf 1827023))) (node (node (lf 110512261177481) (lf 3227941) (lf 1071984262045859944) (lf 110512261177481)) (node (lf 57727112224777) (lf 92369177608216) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 950367283447365652) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 57731273269289) (lf 8560226075896518934540) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7600770206283894702214) (lf 3375457) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 855780697633505422) (lf 7600878300367170224158) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62128917192783) (lf 1004407181917274154) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762366017742) (lf 1098959680724369428) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 99516071190661) (lf 100066497314844) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638307680295) (lf 9298113875234985246772) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 134154579509356) (lf 1728711) (lf 1728711)) (node (lf 134705544077493) (lf 127554087125096) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630814725) (lf 141304359002353) (lf 7674701315354766327856) (lf 4630814725)) (node (lf 10805772432) (lf 17047249022) (lf 10805772432) (lf 10805772432)) (node (lf 125908377215173) (lf 1071979315988381704) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 855758703239348232) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3211569) (lf 13624254603) (lf 13624254603)) (node (lf 11879653513) (lf 900803494800850968) (lf 11879653513) (lf 11879653513)) (node (lf 59928551710733) (lf 122607493185586) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789388489) (lf 140748226936846) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 79724190736521) (lf 3178861) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879653521) (lf 6863008542915004121128) (lf 11879653521) (lf 11879653521)) (node (lf 132505178595529) (lf 950367285326413872) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363561) (lf 801732003874881574) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671562903) (lf 107213927727134) (lf 10671562903) (lf 10671562903)) (node (lf 12282405033) (lf 112162668904506) (lf 12282405033) (lf 12282405033)) (node (lf 14564368585) (lf 8559919828922833928200) (lf 14564368585) (lf 14564368585)) (node (lf 16577896681) (lf 8560054952304818077732) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 9597689991) (lf 3178761) (lf 1071953475720282160) (lf 9597689991)) (node (lf 95119098552453) (lf 1135039055815114819) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893165191) (lf 1098994316951322636) (lf 13893165191) (lf 13893165191)) (node (lf 7852597349) (lf 1153052355618258952) (lf 7852597349) (lf 7852597349))) (node (node (lf 112709673787525) (lf 3350935) (lf 112709673787525) (lf 112709673787525)) (node (lf 15772115115) (lf 116559775957020) (lf 15772115115) (lf 15772115115)) (node (lf 114912724033677) (lf 17181179987) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 738678309751390228) (lf 15772246187) (lf 15772246187))) (node (node (lf 114910844559497) (lf 3228021) (lf 114910844559497) (lf 114910844559497)) (node (lf 133602945179827) (lf 9372080988917983051816) (lf 133602945179827) (lf 133602945179827)) (node (lf 1990867) (lf 116010422992946) (lf 1990867) (lf 1990867)) (node (lf 8255348851) (lf 801737501433020464) (lf 8255348851) (lf 8255348851))) (node (node (lf 10268893333) (lf 11275624488) (lf 10268893333) (lf 10268893333)) (node (lf 3959840811) (lf 139651399532616) (lf 3959840811) (lf 3959840811)) (node (lf 1810643) (lf 801728703729385480) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 1153035864822644772) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 155659) (lf 14020088513050675347548) (lf 8560226090190170095654) (lf 155659)) (node (lf 12550627475) (lf 900827140072210486) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 139654083887216) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369933) (lf 6567788562548890320904) (lf 8389369933) (lf 8389369933))) (node (node (lf 92918464454791) (lf 3424537) (lf 1044942872938086468) (lf 92918464454791)) (node (lf 15503646887) (lf 113259361976336) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 1071979316391034894) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 6494001588452941152268) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956871) (lf 3539279) (lf 9731956871) (lf 9731956871)) (node (lf 16040583345) (lf 1135019264605519900) (lf 16040583345) (lf 16040583345)) (node (lf 8191291231262545068174) (lf 950367284655325222) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735783) (lf 792714905525813268) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 15944596496403) (lf 107213927677976) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987297813) (lf 100067638165556) (lf 64324987297813) (lf 64324987297813)) (node (lf 680007) (lf 1071979320820219984) (lf 680007) (lf 680007)) (node (lf 16443662517) (lf 1071961175657136190) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1597587) (lf 141304358985967) (lf 7674701312056231444522) (lf 1597587)) (node (lf 105014166282383) (lf 1335392) (lf 105014166282383) (lf 105014166282383)) (node (lf 1614019) (lf 950357387037261832) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 8560081958509419560968) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454313395251101828) (lf 3162407) (lf 1153055660595642472) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 100065759117336) (lf 128104447402149) (lf 128104447402149)) (node (lf 7181295691) (lf 122605479493652) (lf 7181295691) (lf 7181295691)) (node (lf 13282160193960349040680) (lf 140746884481036) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 44531361898509) (lf 3490145) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071961176731336846) (lf 113260301500446) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62127843418185) (lf 1044951123436044330) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 747687708834709540) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 810731505810817156) (lf 286748) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819292339) (lf 7822257256844736544822) (lf 12819292339) (lf 12819292339)) (node (lf 2023647) (lf 1099009165123027054) (lf 2023647) (lf 2023647)) (node (lf 8523800631) (lf 130852622024812) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221568645) (lf 3162371) (lf 882802291236175920) (lf 13221568645)) (node (lf 417827) (lf 1080973874818842696) (lf 417827) (lf 417827)) (node (lf 125907840311429) (lf 950340894631034892) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925351) (lf 8560226073697495678984) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3162419) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 10603446300) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 122608701145156) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175145161) (lf 7674701296663068655630) (lf 16175145161) (lf 16175145161))) (node (node (lf 88520417992841) (lf 3309933) (lf 88520417992841) (lf 88520417992841)) (node (lf 132503030833321) (lf 9297996775047603634216) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912724066449) (lf 1044951123838697520) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419363505) (lf 1044926383753330726) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12282159251) (lf 878301993499017246) (lf 12282159251) (lf 12282159251)) (node (lf 1499305) (lf 131953878499386) (lf 1499305) (lf 1499305)) (node (lf 14564270233) (lf 7010402333927667777544) (lf 14564270233) (lf 14564270233)) (node (lf 2023657) (lf 792723701618835492) (lf 2023657) (lf 2023657)))) (node (node (node (lf 10134610055) (lf 3195149) (lf 1153055656837546032) (lf 10134610055)) (node (lf 125905692565637) (lf 9663905808) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 122606285078542) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 6493893502061884063756) (lf 7315693637) (lf 7315693637))) (node (node (lf 918813498284261508) (lf 3227973) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 95119232770189) (lf 954862082686615580) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 1004393987374891044) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930637) (lf 801728704534691860) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674638247921714299016) (lf 3449251) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 133603213631667) (lf 1135006073687605300) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632900) (lf 950373883335802942) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 1044931881311469616) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520954912905) (lf 1134999473396146216) (lf 88520954912905) (lf 88520954912905)) (node (lf 855786745484361882) (lf 131955086458956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056415) (lf 87970057912328) (lf 2056415) (lf 2056415)) (node (lf 8523833403) (lf 1153049058962374692) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1138821) (lf 1153060609606975708) (lf 1044926380263669798) (lf 1138821)) (node (lf 10478164980977407000588) (lf 12483584058) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911309471) (lf 122607358337072) (lf 105015911309471) (lf 105015911309471)) (node (lf 16980353237) (lf 8560036922513145774088) (lf 16980353237) (lf 16980353237))) (node (node (lf 110512261111943) (lf 3359007) (lf 8781695128555888640080) (lf 110512261111943)) (node (lf 26940786663461) (lf 138548129792016) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668971721) (lf 122606285127700) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 7674638245168773726220) (lf 16577847527) (lf 16577847527))) (node (node (lf 13892722831) (lf 3359063) (lf 13892722831) (lf 13892722831)) (node (lf 16040419495) (lf 1135039055815114780) (lf 16040419495) (lf 16040419495)) (node (lf 1712209) (lf 122606687453222) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 1153019371074240532) (lf 16175194319) (lf 16175194319))) (node (node (lf 46732801155093) (lf 900827138058944536) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 109963242962996) (lf 99517816152213) (lf 99517816152213)) (node (lf 581655) (lf 127557509677160) (lf 581655) (lf 581655)) (node (lf 16980549845) (lf 1044942876427747396) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1409359877) (lf 141304358887615) (lf 8560226092389193351210) (lf 1409359877)) (node (lf 8191210140627843072142) (lf 16107462768) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 950373879711924232) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 1153018270757289992) (lf 843877) (lf 843877))) (node (node (lf 1138699) (lf 3326247) (lf 1153055660998295662) (lf 1138699)) (node (lf 15637749927) (lf 109961363914776) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 116009483894820) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960214593576) (lf 801728704132038670) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 26939175837705) (lf 3195235) (lf 26939175837705) (lf 26939175837705)) (node (lf 167129056083984) (lf 138549069316126) (lf 167129056083984) (lf 167129056083984)) (node (lf 62127843418129) (lf 1071972721200316458) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 936838893184614436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954862087049461892) (lf 109964249595932) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819292327) (lf 116560447045686) (lf 12819292327) (lf 12819292327)) (node (lf 2023575) (lf 140753864646772) (lf 2023575) (lf 2023575)) (node (lf 2023655) (lf 140753864228980) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 936845486764720176) (lf 11074183301)) (node (lf 1466531) (lf 1080976073842098252) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 950352989259120652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 1153035862943596552) (lf 1990891) (lf 1990891))) (node (node (lf 9887797105876965343236) (lf 3359031) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 10994736881380117200906) (lf 954855485616750620) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344237589254090412032012) (lf 127558315409512) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855486620552901755048) (lf 8560226076996030562318) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 88520417976457) (lf 3342703) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466419) (lf 113260972589096) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 1071979318672736304) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303419117745) (lf 140748629737510) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6715326495144419672198) (lf 900827138461597726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482905) (lf 9371873833230728282170) (lf 1482905) (lf 1482905)) (node (lf 761883) (lf 720657313366704136) (lf 761883) (lf 761883)) (node (lf 16443580633) (lf 9002812838871671652388) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 13356032135) (lf 3326221) (lf 140749434617906) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 92368640737296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877828) (lf 950352989393338382) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 738678309214519308) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891648401540) (lf 3375433) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 792728653582860428) (lf 900822184887795740) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989720716) (lf 950367284521107492) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13429788193594314358860) (lf 87970863218708) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 8929043885775664726162) (lf 13423181896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 950373883738456132) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 140749300826160) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805780617) (lf 112161729380387) (lf 10805780617) (lf 10805780617)) (node (lf 1126002723126591642) (lf 13825212494) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728667) (lf 6125057697579801018376) (lf 1728667) (lf 1728667)) (node (lf 16980598971) (lf 1153052357497307172) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1138823) (lf 2089087) (lf 1098969576329019430) (lf 1138823)) (node (lf 10551960982613777399822) (lf 1080971125435793466) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551866527) (lf 122606285029384) (lf 140200551866527) (lf 140200551866527)) (node (lf 794719) (lf 1153012773199069192) (lf 794719) (lf 794719))) (node (node (lf 110511187370117) (lf 3490079) (lf 1098992666073202768) (lf 110511187370117)) (node (lf 57727649128487) (lf 954846689523630104) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 950356288330924052) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 7674701295563557027852) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480967) (lf 3391835) (lf 10671480967) (lf 10671480967)) (node (lf 12819161231) (lf 11544018974) (lf 12819161231) (lf 12819161231)) (node (lf 44535523155985) (lf 140751649685542) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203773452495) (lf 1044916484659019796) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 83418980840616371656237060) (lf 107212987154460) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16443154597) (lf 12080382004) (lf 16443154597) (lf 16443154597)) (node (lf 1827033) (lf 1099005866588143720) (lf 1827033) (lf 1827033)) (node (lf 16443416757) (lf 114359947591760) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2483134469) (lf 9445881521099197104318) (lf 1153049059365027882) (lf 2483134469)) (node (lf 88521290481808) (lf 16912769148) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681115943859833552900) (lf 1044957718224109576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 9002812823478508863496) (lf 942183) (lf 942183))) (node (node (lf 5033517067) (lf 3260715) (lf 5033517067) (lf 5033517067)) (node (lf 128104984289445) (lf 10201333784) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679437) (lf 122606956314666) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 1044923084010487822) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035389073414974177288) (lf 3178857) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1369155862660448272) (lf 11544100904) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 62128917192721) (lf 140752455024682) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510992464) (lf 1098968479770247204) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677910023) (lf 131954482479132) (lf 1677910023) (lf 1677910023)) (node (lf 16577388711) (lf 139650191573046) (lf 16577388711) (lf 16577388711)) (node (lf 5973385241) (lf 6124949611188743929864) (lf 5973385241) (lf 5973385241)) (node (lf 17114783975) (lf 7674593222366639472676) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1105927) (lf 3326211) (lf 1044931877821808688) (lf 1105927)) (node (lf 10773348921001831055364) (lf 1144030866671910996) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893181639) (lf 950363984375562252) (lf 13893181639) (lf 13893181639)) (node (lf 1597603) (lf 1153049057083326472) (lf 1597603) (lf 1597603))) (node (node (lf 95117487743115) (lf 3244349) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772000427) (lf 98967589650460) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082885) (lf 130856850292846) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960491) (lf 1153049057485979662) (lf 7449960491) (lf 7449960491))) (node (node (lf 114909770817677) (lf 3506545) (lf 114909770817677) (lf 114909770817677)) (node (lf 92484965266054652776169490) (lf 138549740404776) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 696403) (lf 140752455073840) (lf 696403) (lf 696403)) (node (lf 1153054011731607728) (lf 936842191719497770) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1261056275853262868) (lf 1134996726899245086) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4228341811) (lf 116561655005256) (lf 4228341811) (lf 4228341811)) (node (lf 614427) (lf 738678308946083848) (lf 614427) (lf 614427)) (node (lf 2105577) (lf 1153025969217847332) (lf 2105577) (lf 2105577)))) (node (node (node (lf 22541666230281) (lf 3490065) (lf 936853183346114622) (lf 22541666230281)) (node (lf 10846928731713944436742) (lf 98965710602256) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912455614661) (lf 950363984509779982) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 855771899526365196) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789811215) (lf 3539273) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879669927) (lf 13825064988) (lf 11879669927) (lf 11879669927)) (node (lf 43435743043599) (lf 1071972720797663268) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574799) (lf 6567779561946705330196) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (node (lf 3557187621) (lf 1409120) (lf 3557187621) (lf 3557187621)) (node (lf 8117540287063797563540) (lf 1071972722945146948) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329169461) (lf 1044932980823097394) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269787) (lf 131952938975299) (lf 1269787) (lf 1269787)) (node (lf 8389091357) (lf 14227865684) (lf 8389091357) (lf 8389091357)) (node (lf 9224371956932425629850) (lf 7010501413119470108680) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16846315707) (lf 7674638259462424887334) (lf 16846315707) (lf 16846315707)))))) (node (node (node (node (node (lf 90119) (lf 8389615725) (lf 8560145025396877279270) (lf 90119)) (node (lf 10671579283) (lf 1144021519816441908) (lf 10671579283) (lf 10671579283)) (node (lf 173731159113756) (lf 16912449632) (lf 173731159113756) (lf 173731159113756)) (node (lf 6241820749) (lf 1153011673687425032) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760605864921497911300) (lf 3293461) (lf 1153049060707205182) (lf 79791760605864921497911300)) (node (lf 11342766215) (lf 9371783738148436525072) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147913) (lf 1044957718626762766) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 1098966279404814348) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956875) (lf 3359055) (lf 9731956875) (lf 9731956875)) (node (lf 11879637135) (lf 17046683676) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929432590) (lf 950357389050527782) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735787) (lf 1153011674492731412) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013756563) (lf 10939924496) (lf 12013756563) (lf 12013756563)) (node (lf 3557072917) (lf 1080976072298594380) (lf 3557072917) (lf 3557072917)) (node (lf 729159) (lf 116012436258896) (lf 729159) (lf 729159)) (node (lf 13724936101521842143284) (lf 936853186835775550) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 1335435) (lf 14093884494345342271550) (lf 8781442906086034505770) (lf 1335435)) (node (lf 105014166282395) (lf 13826023502) (lf 105014166282395) (lf 105014166282395)) (node (lf 1144019321196298398) (lf 950352988990685192) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 2089183) (lf 7010555456314998652936) (lf 2089183) (lf 2089183))) (node (node (lf 110512261243017) (lf 3260709) (lf 1099005860212736104) (lf 110512261243017)) (node (lf 57727649128457) (lf 11543969816) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443753096) (lf 950373880517230612) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129454227497) (lf 8781587004781436207116) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (node (lf 1071961176731369638) (lf 102265185058846) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750412305) (lf 950367284923760682) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 140747421351956) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235077) (lf 107214597963804) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544503578646) (lf 1135006070466150452) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023635) (lf 134155384815724) (lf 2023635) (lf 2023635)) (node (lf 9298262528114529304756) (lf 1071984265401319528) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 9463472261) (lf 17249067249) (lf 8560145030894435418160) (lf 9463472261)) (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 1098994316682887176) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 8781505937789120135176) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3244337) (lf 11476787339) (lf 11476787339)) (node (lf 15637815465) (lf 8855355973274968883224) (lf 15637815465) (lf 15637815465)) (node (lf 59928820162629) (lf 116011228725310) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388457) (lf 8560036925811680657422) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 88520417992845) (lf 3195245) (lf 88520417992845) (lf 88520417992845)) (node (lf 16174686377) (lf 100066832859176) (lf 16174686377) (lf 16174686377)) (node (lf 114912858284177) (lf 936845485086998576) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192074449) (lf 855775199403425830) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268893319) (lf 878300893987373086) (lf 10268893319) (lf 10268893319)) (node (lf 12282405017) (lf 113262180548666) (lf 12282405017) (lf 12282405017)) (node (lf 1777877) (lf 720654014831771656) (lf 1777877) (lf 1777877)) (node (lf 2023669) (lf 6567833613938326896676) (lf 2023669) (lf 2023669)))) (node (node (node (lf 10134560903) (lf 3260681) (lf 1098975073887158320) (lf 10134560903)) (node (lf 125905692598437) (lf 1135039060579942512) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503777927) (lf 140751649472524) (lf 15503777927) (lf 15503777927)) (node (lf 7047258181) (lf 1153055654153191432) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552868493) (lf 3547567) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 131952938975260) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510062301325) (lf 17181597856) (lf 121510062301325) (lf 121510062301325)) (node (lf 1126030764498567338) (lf 747685509006147604) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 114910844690577) (lf 3277173) (lf 114910844690577) (lf 114910844690577)) (node (lf 102816485367955) (lf 12081004596) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728659) (lf 1071979318806954034) (lf 1728659) (lf 1728659)) (node (lf 7852679219) (lf 855780696961564720) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520954929289) (lf 13087604776) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959775259) (lf 113263388508236) (lf 3959775259) (lf 3959775259)) (node (lf 1810635) (lf 855771899257929736) (lf 1810635) (lf 1810635)) (node (lf 8523849851) (lf 1044925280752042020) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 548883) (lf 141304224768245) (lf 936839989206581286) (lf 548883)) (node (lf 12550627467) (lf 954870335600754742) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705567) (lf 139654889193596) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241755165) (lf 7010510420318724866056) (lf 6241755165) (lf 6241755165))) (node (node (lf 110510650499207) (lf 3522841) (lf 1071964470836559940) (lf 110510650499207)) (node (lf 15503515783) (lf 116557896908816) (lf 15503515783) (lf 15503515783)) (node (lf 128107668906181) (lf 1098994317085540366) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 8560036924712169029644) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431687) (lf 3375445) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040468623) (lf 113256140750876) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125297806) (lf 1044951123167608870) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 7010564470111323176980) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944596496389) (lf 878301993096364056) (lf 15944596496389) (lf 15944596496389)) (node (lf 12148170917) (lf 7822239241346715402292) (lf 12148170917) (lf 12148170917)) (node (lf 679959) (lf 1098994321514725456) (lf 679959) (lf 679959)) (node (lf 139104664576181) (lf 1098982773421408318) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 7158066364012550996100) (lf 141304358985919) (lf 1153025969620500522) (lf 7158066364012550996100)) (node (lf 8191075032088930599054) (lf 786499) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630403) (lf 950363984107126792) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 792708308456046600) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379454317793297612932) (lf 3211559) (lf 1099009158747635820) (lf 7379454317793297612932)) (node (lf 11879653543) (lf 102264782405656) (lf 11879653543) (lf 11879653543)) (node (lf 99740291179273090748661770) (lf 1071972719723921428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807456308923179341512744) (lf 1153055654421626892) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 26939175854089) (lf 3514795) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071961176328683662) (lf 116558836432926) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 44535388905489) (lf 1044957720505810986) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856913489) (lf 792723705108496420) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954846693886673028) (lf 1335324) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282388647) (lf 109963377180726) (lf 12282388647) (lf 12282388647)) (node (lf 1826967) (lf 140753461166163) (lf 1826967) (lf 1826967)) (node (lf 7986798647) (lf 134151156957292) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 8781532981377116962864) (lf 10000375941)) (node (lf 1351843) (lf 1135017070347386952) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 116009215295500) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 936823496532164616) (lf 1990887) (lf 1990887))) (node (node (lf 42333143965709) (lf 3195187) (lf 42333143965709) (lf 42333143965709)) (node (lf 1342104577679573002) (lf 11274616860) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 59928551661581) (lf 116012436684880) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145129) (lf 1153025967741452302) (lf 16175145129) (lf 16175145129))) (node (node (lf 97316511015049) (lf 3342701) (lf 97316511015049) (lf 97316511015049)) (node (lf 132503030833297) (lf 9371783751342576058408) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 1044957720908464176) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419314385) (lf 91270203408422) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671546503) (lf 878304192522305566) (lf 10671546503) (lf 10671546503)) (node (lf 1499289) (lf 138550948364346) (lf 1499289) (lf 1499289)) (node (lf 1777817) (lf 7674485120582419595272) (lf 1777817) (lf 1777817)) (node (lf 17248985321) (lf 1153018272636338212) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 11208351879) (lf 3244301) (lf 9002866889763781591090) (lf 11208351879)) (node (lf 125906229436549) (lf 1134986279256293392) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 950349690858405902) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 7010402336126691033100) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046280383705464964) (lf 3260741) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 837769590141796380) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 950352990869733412) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13429788193594314408036) (lf 855771900063236116) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 133603213598867) (lf 12215222326) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762089264516544363790356) (lf 1044951124778221630) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 96767761547312) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805780629) (lf 107214598930486) (lf 10805780629) (lf 10805780629)) (node (lf 1126004372998078634) (lf 138552156323916) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826971) (lf 1071944681372106760) (lf 1826971) (lf 1826971)) (node (lf 17114833147) (lf 1071946878650515492) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1204357) (lf 140754468946140) (lf 8781695105466144456742) (lf 1204357)) (node (lf 1302559) (lf 12482797626) (lf 1302559) (lf 1302559)) (node (lf 140200551866551) (lf 950336496316022792) (lf 140200551866551) (lf 140200551866551)) (node (lf 16980353229) (lf 747672312182259720) (lf 16980353229) (lf 16980353229))) (node (node (lf 84122371432581) (lf 3408159) (lf 9003056057440805912656) (lf 84122371432581)) (node (lf 22542605918217) (lf 139647641436176) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013001) (lf 950349691261059092) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911047) (lf 8560081960708442816524) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480971) (lf 3424599) (lf 10671480971) (lf 10671480971)) (node (lf 12819193999) (lf 6715371534432717832222) (lf 12819193999) (lf 12819193999)) (node (lf 44535523156041) (lf 1071972720931880998) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485263) (lf 1153025968144105492) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46732801187861) (lf 918841536568459288) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573477) (lf 112162266251316) (lf 134702322573477) (lf 134702322573477)) (node (lf 974871) (lf 127558314983528) (lf 974871) (lf 974871)) (node (lf 16980549813) (lf 1098986071956291652) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 2483101701) (lf 140204578889967) (lf 936842188229836842) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 16107044931) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 55530505183301) (lf 936823495659749384) (lf 55530505183301) (lf 55530505183301)) (node (lf 876645) (lf 7674647250169005228040) (lf 876645) (lf 876645))) (node (node (lf 1006739467) (lf 3162411) (lf 1006739467) (lf 1006739467)) (node (lf 128104447402121) (lf 112160387203096) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772278987) (lf 122606553661476) (lf 15772278987) (lf 15772278987)) (node (lf 16175145191) (lf 855771899660582926) (lf 16175145191) (lf 16175145191))) (node (node (lf 44531361882121) (lf 3228003) (lf 44531361882121) (lf 44531361882121)) (node (lf 167133284016168) (lf 139648580960286) (lf 167133284016168) (lf 167133284016168)) (node (lf 62128917192777) (lf 1071979318270083114) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 1044925284241702948) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954862087250813060) (lf 116559171977244) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819292311) (lf 12214599734) (lf 12819292311) (lf 12819292311)) (node (lf 9076798002143725928598) (lf 140753864745076) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023607) (lf 6272640672762163413028) (lf 2023607) (lf 2023607)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 8781587024572645507120) (lf 13221666949)) (node (lf 1351717) (lf 1144026468625399884) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 950356287794053132) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 1044909887589253128) (lf 1925315) (lf 1925315))) (node (node (lf 9887797112474236461066) (lf 3424567) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 10994736881380117200906) (lf 1080956277062172700) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344827885064449117683724) (lf 10738303059) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1925227) (lf 936826795067047950) (lf 1925227) (lf 1925227))) (node (node (lf 97316510998665) (lf 3375473) (lf 97316510998665) (lf 97316510998665)) (node (lf 32439284441139) (lf 116559507521576) (lf 32439284441139) (lf 32439284441139)) (node (lf 1080978823360118928) (lf 1098994319367241776) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1153054011731804368) (lf 792727003643379754) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1253401) (lf 918841536971112478) (lf 1253401) (lf 1253401)) (node (lf 1384601) (lf 1135009369001033786) (lf 1384601) (lf 1384601)) (node (lf 680011) (lf 6124985639985762959368) (lf 680011) (lf 680011)) (node (lf 2007273) (lf 1153019372147982372) (lf 2007273) (lf 2007273)))) (node (node (node (lf 7305658333200028598407) (lf 3326223) (lf 8560172060188781084734) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 7527028265980833103888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135164195684672269221896) (lf 1004396184921784334) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 747685508469276684) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3408201) (lf 1171471) (lf 1171471)) (node (lf 96768634470540) (lf 1135009369000722460) (lf 96768634470540) (lf 96768634470540)) (node (lf 1695823) (lf 1044951123033391140) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1071944682177413140) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (node (lf 8929061900174174208146) (lf 13691617356) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134705007206549) (lf 1044951125180874820) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007157) (lf 855781796473192498) (lf 2007157) (lf 2007157))) (node (node (lf 119307817394313) (lf 112161730093132) (lf 119307817394313) (lf 119307817394313)) (node (lf 9224227823600260169882) (lf 131955220676686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056395) (lf 6272631650169745866760) (lf 2056395) (lf 2056395)) (node (lf 17114816755) (lf 1153055656032239652) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1204359) (lf 69826975227967) (lf 140748629311526) (lf 1204359)) (node (lf 10551960982613777367054) (lf 1135014320964337722) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819292319) (lf 950349690455752712) (lf 12819292319) (lf 12819292319)) (node (lf 778319) (lf 7231889363602151653384) (lf 778319) (lf 778319))) (node (node (lf 110512261111941) (lf 3522847) (lf 140751447883856) (lf 110512261111941)) (node (lf 57727112241161) (lf 1134990677302804504) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 1004399483859370004) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 8560145011103226118156) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955783) (lf 3440987) (lf 113810124955783) (lf 113810124955783)) (node (lf 16040583335) (lf 918828892587393054) (lf 16040583335) (lf 16040583335)) (node (lf 53331750412361) (lf 950356289807319082) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718439) (lf 9003056024455457079316) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516071190675) (lf 107213658325020) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 131953475846196) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777863) (lf 140753059340392) (lf 1777863) (lf 1777863)) (node (lf 139104664461525) (lf 1071971071261786192) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630618117) (lf 9445881518900173848766) (lf 8560090987698906873904) (lf 4630618117)) (node (lf 10805821592) (lf 16912449603) (lf 10805821592) (lf 10805821592)) (node (lf 117111747322053) (lf 116007604420616) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 7231979435594699227144) (lf 942187) (lf 942187))) (node (node (lf 9597722763) (lf 3309867) (lf 9597722763) (lf 9597722763)) (node (lf 11342749833) (lf 131951596797976) (lf 11342749833) (lf 11342749833)) (node (lf 59928820162635) (lf 116010289201200) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638257833) (lf 87970460565518) (lf 15638257833) (lf 15638257833))) (node (node (lf 10035389090457605750796) (lf 3211625) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879686313) (lf 918828893258481704) (lf 11879686313) (lf 11879686313)) (node (lf 114912858317001) (lf 950357389721616432) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510795824) (lf 140748495519780) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3691192343) (lf 138546787147804) (lf 3691192343) (lf 3691192343)) (node (lf 105015642841255) (lf 9371873831031705026614) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288969) (lf 6493884492663606050824) (lf 6510288969) (lf 6510288969)) (node (lf 17114783927) (lf 8560036937906308562980) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 8781695110963702595632) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 138551552344160) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503794375) (lf 1004407179904008204) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 1071931485487726600) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112709673787531) (lf 3277117) (lf 112709673787531) (lf 112709673787531)) (node (lf 102815948431499) (lf 100067101294620) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912724082829) (lf 134151156957267) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846282987) (lf 1071934784022609934) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844559501) (lf 3424627) (lf 114910844559501) (lf 114910844559501)) (node (lf 92487031319406406334308386) (lf 139649252048936) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 942163) (lf 950363986925699122) (lf 942163) (lf 942163)) (node (lf 9445818464106941382832) (lf 1044928582776586282) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1261056275853262856) (lf 1135014319085289502) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4228341803) (lf 13422559304) (lf 4228341803) (lf 4228341803)) (node (lf 1007643) (lf 747685508200841224) (lf 1007643) (lf 1007643)) (node (lf 2105561) (lf 8560226089090658467876) (lf 2105561) (lf 2105561)))) (node (node (node (lf 40133852274697) (lf 3522833) (lf 8781587032269226901566) (lf 40133852274697)) (node (lf 10847144912192706764834) (lf 6863008529720864587792) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128106595147973) (lf 1004407180038225934) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 936836692819181580) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789794827) (lf 3342667) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819243179) (lf 14227767324) (lf 12819243179) (lf 12819243179)) (node (lf 61028197556239) (lf 140751649669156) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438324303) (lf 7010501419716539875348) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10403094675) (lf 3473791) (lf 10403094675) (lf 10403094675)) (node (lf 3557187605) (lf 16107536496) (lf 3557187605) (lf 3557187605)) (node (lf 9003002018649834406036) (lf 1098994320709419076) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 64328208916533) (lf 97867273175090) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 2080612379) (lf 131954482970736) (lf 2080612379) (lf 2080612379)) (node (lf 8389042205) (lf 131955623329876) (lf 8389042205) (lf 8389042205)) (node (lf 6510321749) (lf 7674584199774221926408) (lf 6510321749) (lf 6510321749)) (node (lf 16846250171) (lf 8560081975002093977638) (lf 16846250171) (lf 16846250171)))))))
set_option maxRecDepth 524288 in
private def p37475 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93c88b827304e2392433d80511c9a370c2778737099e2e1c53d89f506421d6a89cc8511ca6393c1bd826f1c56093c36c86db1ca23884563911704e239240288dc309de0c6c2678a7a958f0dec1278381071638dc6ec8055030209dc32382d906ed2146727837b04de093c33f827304ee005c018805100b201546e18e4909de376456388510db638841bf8e3705b24462563ce4f229238aa428ce4f0cda133c214837b04de093c378894910aa23b421e819506fe38dc3b783750fae1f4c1e78761158d002e89c8e37001609bc71582c11c9a393c39b86630552384c344829310a209fc89ad13d115921461378e2b0582393472787370cc60aa4709868905260e94720913b109e22b418b83598502018c6e7400b858239341548e130d1244e471b82931c4244d489983591172214445782810016393c331893aa297231c13f88b190aa22c24fbc24f04f21a047248e4f04de38ac6e184ef099e27dc53d493ba28a1b6c460864110be24ea8a1c4bd099e1b84724514183de37a289cc37b049e44e46ec8055228609e432390bb03020dec8a051458db60b428a1d1391bb2060402a829306f6093c8a18e21228a0aa416091351c2639341d191330d1242ec45c88bb0cb61d8c3b787fd10a2215472988af126e1994140910d001601746e78641005e1b741078e5106460fca8a4c737228f39343e78e54a28b450c89c8dd903020dec1278371074644d671082932269450e89c8dd9030201541bd824f05b20dc48a0c3cb035944fe456896f118544f6427913b927a1ab289cc38b1ca644de3e98e54a26b0aa41608e131c9a1a2413f88af10a222e4899c2d107cf1b6c727426f87ce09ba898c971117144be466896f12c544b60bd835ca257233c46d5129919e21aa893c42d00b21a0422851258616373a890c42d00b21a04229511b8b8e1602443c24904fd216e42d888693f322b413f48cf92de22da27ac8af12e2233a277c4f50bce13ba1f3c24f05de0ba47278dc31c42446c4fc8e490d020f9c19f827689a312d427843e98b9a12921f3c9f91c921a0472782ef1b860ba4710911b01721b6c1bd91211bb2448c71b83971ca619ac72988091bb200ec10980b90db6092c61b8c33186a449442788b705aa0fa41f384d10de60364439c94d10c7248c43944d1842610b425e84d1098a114422a85e10b8a246c2bf88630c2a24943188b12a24b00ec109842d10d6258c06c84bd08aa15a43c351238076084c21680b904960f940bd82d5116e213c435888101b2066c25e856908a944861bd86db04960e541cf8e371ca60f9433588090ece0b5445b884f12c61e024fcc2ef1b860ba471080b91c9e1b6c125866d099e00fc4fc91211c6e0f9416a88b7109e21ac4a280d90de6084c4048dd9073e394a890c03f08520e541cb8dd91ca6084c2b580d9087a447e437911d92d623b24fcc2ef1b8600fc72784cf0cda10a41748e21223602e436d824b049e0cfc13b86470cfe394c40486f3128a25244278855116e23b416a843d07b60f942b58e3713f2376288dc0b90db6092c12780170062016413480551c923764214866d099e084c06c886b10de213c42a88b711da0b5421e83db07ca15ac71b8e5322331dbc1bb426f8572093c88b8e49223600c402880551b863764137827306f60e3c1ce8e371ca609340bd87670ad6084c0cd9119110109be02a8dd900a2370c01880170852093c32386610cf619fc1378e4d1c9e394c267856b087a23a4476884f10aa22b4499886f223a388405c821301b14476181830105fa39446e78e130db21a1c03182490c820a0c3b383a306ea38da88dc2b9222e3924127827104ea0dec1cd838f073a19846ec8e371ca6393c0bd856b049a1d9c404878512c6446642788cd06c20f941ee8e2105fe390288bc24f00b21a0413a511592922da64b588a4967f19bc020826093f306041bb49f786621a8488b49f59c261a84198829d167e2da434489f513ee27e400b803100a2016402a8dc314f639246ec8667222a388488bc31b1ca21cc43ad8b86a22b02e4889884f115a22dc13f82cf07460d5c1ed83711c6d444e43588e901b2065c21e4b3f853a0f4c59f511190aa24dc320510f916e25bc4a24a7b9b860cc46e7816d025629ea886c24b00c60a02885c879221325e444a51079bfe0e1c6ec4f0387120e2c781510580c21a241405103a1661ca485a48fb92b623ea700c29d052a3802872c62521c9440606182eb01d5317e247847f0b6d317662e8c5f0b6d43fe36f8724a1fb1ffc3fe865ea1f7434411b84a7841200ba250c4a70b3e1282370c42d0af219f422a46df8dc21b7c2fe50f9924e1ad64ba89108d671ad431a86b2a1ef082406550f58c0a085431690f3912625d449350f189561352877c4b90a2543b631385b7105617f2875c62508ba12c429f850ca1d31fd4873c2d907e5439622e8510a1c71fec41e50e18fea206286fc4b109d5437620c8aaea1b70c6c1f950d9912a25e444450d790460fbe44e892f13010fb61f785fb07d9435636d86eea1a71a1c36e8704a1a3072c1038236a19f082c11850cd86ae0e9a865c61d0b7217fc31750c98382086a863ce511c9e1cb471550c58c3a14f42e08632a187180430e85332183170431550bf818203142fe46598cb2191402a8278a17b092c1ef82d0a17706041ba50b9848e097285bc04f01d9) (ReplayFast.packedGroup 6 0x10412382d11c42441c12c88a3114a25c44b588c511ba0cd420081270426370c16c80eaa29b002c6ff88ad1c26091c31d828100c645346e7514f848e0b3a8a6ce4f0db61b64710831b1ca1452e0058dff048e0e8c1d78e13052a09fa61bc261186719cc3348b8ba28e394a5c3c7dd1ca92dae2bc81b494cb317c36a49418fae394a49ec00b06fa37fa427c07505211b8602b86e082ef0dec128800b1bfe441c1be83891c6e394c1d7876f2175002e0bb82a900150f9e463896b128109be107820d005d002e0bb829300163884709826f0582393434483e714c6213c461893d1c550f9e00583e71c41298e12588ad116e0a0400382d293fb393c40486f293db3944398833692d31b74728484d909a00424b2c12b0669248610683f0801705dc149826f1c560aa41608e131c9a0924344892100160bb46e1831b1b9e018c0958281115a25bc4618334924305dc1548e1304920b04726826f1c563944398892104c60e741c78e531c6e19943b38e4f0eb620244fe9154924305dc160826f1ca21d6c0bb82c11c9a09bc71587312295223e3b78e52801705dc1608e4d04de38ac4b28e510e62223c71b838f001624824b2c177058239341548e130d120924149826f1c560c6c6e78063050222b442788c3127b0cdc39b8e4e911f05dc14982a91c260b047268689111e213c456886092431d6c5b5488f927a05dc1548e1305823934344829304de38ac72787370cc61ab2430c24904fe0a041d280631c820c5c6e748558e621ab240dc96b12911d9621486710ad610f223fc5c50afd05de89b8e5308fe00c4028805900aa370c7248dd902ee13364048e4e82f325bc46641778426002c61b8c33080e15ac338842911ba215444188ed12ca066c0ce843b087a1e140bb81790b86133426187650bc224843c3c1df10c2223a23fce55226e394c72788090cd6206c6ec800b04de38ac127847f0c7e1d9c71b838f14f609dc724867b0ad6393439b878688ff44dc7298e4f101219ac40d8dd9001609bc715824f08fe38dc1c78a7b04e209dc724867b0ad6010c5c38e4d0f0a133c39b89651b862154176894921aa388223fc9ed226e394c72788090cd6206c6ec800b04de38ac126835502f611fc42788cd06c20f941ee8e211c8225a433d86811c9a392439b842922aa0c6472849698016206c6ec817b049a0d5423f884f119a0d841f28e21226e394c72788090cd6093c13a82ed1b86084c01d885b0ad215ac724842d08aa185c40c89638bee13c242dc7850336216c4b4447fa26e394c72788090cd6206c6ec800b128a258c3c285690ad63924216868108aa12f423f86f30db638824f6c81b1bb244dc729800b04de38ac727866b101227b43ee8e4d0e6e45345328b8b14c6299c1c7826b1c6e1d9c0bd91551ca2453c466884f128a258c37a91438f0a12f48a1514f80160d841f2914ea2ab1b6434391538dde4546320894512de24ca4f6c81b13da1f7472649eda26e394c72788091bb2002c13786a10eb645341c78e37049a1d9c0bd89ed1c820f741b0840313ef27dc46649eda26e394c3b388090cd609bc715824d06320c7c7108e1307ca0a7434489ed1275453e1ee8e21063239028a6cdd9226e394c0058c3514f639242b58ba50fbe160240dd1371ca6002c137824f073609dc33d8e4d1c9e202440d876110922e8240dce4f04de38ac39b914c9027204c2f4881aa29b0e6c8a5c00b173d4526349829100e601d43ed87c90b6d450e2b4856b08aa392289ec0710b6d44ee2168454a27301d42db513392ca1e0223fc42d226e394c72788090cd609bc715824f186a30e437986f50dae1c9c39b90c71c9a1a3432f86d50f6211fc3ba85f70fee1c9418d850ca2271a3436a4b87885210f43c288ef12a6259a4fbc96f11b51e1e377894910aa25943c349f5863e390242bc6ef066e19644a3478391de215c4b3878286b71b6c125835a90db0cec428c86d0cb325c446243578cfe093c1ce827280170d5c4fa800b049e214471083e522750d6e05c84cf22250d5e5c389f500160f6c1bd824f06ae19fc13c801700aa44646ec837f1c6d0d5e1608e4d170e27d4005824f1ca60d5c71b91390716388432c8dd886af0b0472686650552384c3448b87052627d4005837b049e0d6c1ab83851bb2015413c86811c9e392421486591c421b6c13f8641115e25c449a465986f6196402a89f500160f6c12782e7018627da5c3c9f50016093c5c38e21226644ee71b913987b60dec1ef8e41075a0dcc1b8876f0302394c1c58dd8a2672e1c71089f507ca002a889c6f1128a213c45b82d2970f099414989f5001609bc71582ed1c9e370c1fd8b871c6e0dfc1c083571bb2394c15482c12286384c726868904fe198c39b88b50dea217e42f894e970f27d4005829307b60dec1378e2b049e444c0c08dd90716394c3b782a905820dcc7098e4d07462e1a889c9f500160a4c1ed837b04de38ac127837107460aa41608e131c9a2e1e344873722960cda563c96f115927d61248e130552092c710885190a227d45638e5280170dec0058a7b1c9210a41278e4f10a2394c335913913ea2b1c7108b8704ee00c402880551b86376405c84cf2226233c16a4b878016214472989f5158e3884727866b04de38ac33d8e4d0e6e202486a8945109e22dc8994a7b849e0164340827693eb393c1bd826f1c56)) (q (ReplayFast.packedGroup 6 0x37fc12382e7114225bc456830322c50b9e0058dff1bb201048838247186d09fe0058dff1bb20104883824704fe25bc4508c3684ff22b445b916082ef0b541d78e13075a3904173836b07660ec41b183a304aa002c6ff82471c9e05dc450896f115a22dc22a91611b8638841f5888f04fe392427784cf16ed09fe1d1842d12ce0b8c13f4967801637fc72785790aea394c40c838910122db2447c00b1bfe091c16a83a31c9e05dc450896f116e0ebc70983ad1c8222b48b08e2105b20b9a3b1c63b050509fe0058dff048e015c017805d04fe0a0c33c86891c9905de0058dff05aa0b9c1b5836302ee00f422a8dc282ef002c6ff866f048e09840bb83891715133621484cf08791156027914103590b560058dff05aa370c01e8e4f099a459c729867305ce0f6c12a8247111e202413088a5114e25ac4a988dd12ce101410991551bb215a41c890bb0ec61e1216ace4f001637fc26691671ca619cc17383db04be091c22a82eb1c42223c8808e4f04be11541758e210db613348b38e531012223c0058dff0ce60b9c1ed8255048e000c02082d51bb222ec1c890bb12d61d8c89944559c9e13348b38e5304aa002c6ff9143006201140208e491bb210b41c890bb0c8e1dcc447880916da206430b861508a9450e266888f1c9e002c6ff84cd22ce394c33982e707b6091c13088a512d623748a151018db644041305169919e22828b3c25507261dbc1ba48f1924623c28aac2131bb237a41c881ef0361223e12a800b1bfe0dec1c4888f06e9451e56388a0a20322844b788b705a105de0058dff0cd2091c0bb435984262b920bbc26104ba05dc1ac44cd9c9e060400591071bb2005c01282e707b6097c6ff82470cde2cfc452896b1292237489b8e53101210141098de91b86056c88080ed1c4212f44fe43598532384a157c2af05210b9e0058dff05ce09541ac83730ede394c1b881811bb20e342664359875e384c1d182e704aa002c6ff91551ca644640c08dd9220e01048a3800b1bfe091c334868905320d641305155a2aa2e1c72651658fba204a8aac00b1bfe0ebc70983a30d120a6431e8359914225bc1ac5125830227e602781ac86b3002c6ff824713f109fe0058dff048e30d461c845318be3934344829904fd0b9e0058dff0726394c33983911bb201041bd825f04aa091c13088a112de22b445b915506b244941bc83a3075a0ebc7208e1322c2388406182e70dc6458e1808e511b9e1a2c0318282a2c30f7c16882cf0c76001c1415125801637fc123867306f6010413088a512d6252401280171bd2056c88080ed224a38828aec4e90bf9449625e8e4f101227f636d86f286b345540058dff048e0e4c729867306f60e446ec804104c2229c4a98885114a25ac4a488a112de22dc12a8c351872370c10991251c260d6414c8e4d07920de400b802d02ea06140cd85690ad639244fe867908a6317c8abc68f0cbd27f632289fd097a1152892c25f06120c1417e8e511c8242f47104359872237640058dff048e0e4c729867306f6010413088a112de22b412f912506b21a2c1818e5086b3002c6ff824706020d62892cdc3116e22b40058dff048e388405c82d322ae18ec1ef910d224a39024fec6d7001637fc33989fc85cf0bac17351598e5245728aac37b072237641c984cd1ca5452639491548f03118401744cd8ec6002c6ff82470ce6010413088a712a6259c266878084bf09540058dff186a30e4715825f05260a541518e131c9a0ebc3498291003e01d4039915922920de28afc4290ad610ea8acce2b001637fc12f82951c260a4c1d7825505463934349829100e601d400f8247186a30e48a4837506f60e441c98dd91ca60104339915904c1453612380bb059e22ec4b588a504c145263b889f58fc216da12fc25f13ea38ac12f83af04aa30d461c83151ca245343988e4d1caa0ad48a44b6b803e0de24face2116d622844b788b713ea02ec6e78321063a394472090bd8dba42f28a6cb6b1146196419b514b8426456a4fac00b1bfe091c169914f0dba0f7c4fa8e5084bf097c4b788a116d7002c6ff82470c7a394c1c98e4f0cde096c12e9107006201140c08b6b1c9118f612386730712096a12fce131c5609540058dff048e22b48a5825f06f60e441c98dd91ca6453431e8e2122ae0f7c7208e5522be298e728868b0dba298a8afc3230fba373c7268689221918f60058dff048e010412c88a512d62524339863d0dc61334863463d801637fc1238e2b00820964452896b10de18f46e1821322b6373c06382fb05cd18f60058dff048e38ac0208259114e254c4b388a512d625244518971118a19cc0618e4f1012431c18d8dcf00c60cd414081270c7618f43798785097a15ac07680531c91431e7278e51218e457636c86eea2b702dc09580d0a29b002c6ff82471bb2010412c88a512d623748a68e52a29722dc456800b1bfe091c1d1914b04fa18ec345800700c639446e782d30636388212fc25504be0dc41ba876f1ca6002c6ff8673048e0e2412d9159914a25ac46e914da29a393a8abc8b7115a0b44167863b000e0a028a6c3db22872024201425f916e38ac12a800b1bfe091c0128017005a06046ec8041229a455c1b986470ec61dbc7298673071a097c45288a712d6254c4a48967001637fc1c686731c9e20248a186f2a2af0f6c0058dff1bb2) (q (ReplayFast.packedGroup 6 0x24b61058629219e23568be8236875316f48d043558ac218548cd4283963a106414191c1129e04441e782448507082c59e8b7d0c5218143108b6f05062a9c0df85c106aa091453c823300fa048c0ef8b79111a149c4b6892921810d565b781bf0c52188408882370b4616a48ba818b0322064c5b38b7b0f2e460a141cb6f0f5a1fd410583f106aa2cf431486050c4207141418237047203dc53c812316f2149c318892512f22354483892d0752165428385030dfa12ac8e7492d8c0a188429386311262239c43f892d125e257407b91cb23a204fc0678b77239a2dfc37e8740a3a30ccc14d8b7f027a2124067896916ed473e5bf8b77239b21244b451cb81ee0a7c14e81410a4e048c5bc51c98ac2466a8e3c40f21af188486b51c58f221e9432f51c38356068c01751c18c5207441058236a37f185440c51bd819e08528ddc4b10bf946e62fc84f2a33f187430187e7233d435e86b821a929f18a44a751b78b924402531c5eb0bc6298a8dac097011600ba8d9c97911a946c638c91aca35f116448ac979122a16628d6c7b90f7a197a8d5c5df12cd15fe2e4857ea35325fc485c95b1215469e2a784f0a34b01fc0ef51a38c2a20528d0c19303b945ae311841122d5467e41189ed0c5d436e86d9132a33b18a420e90cea33706a42bf462b8b7e14dc3155199822643aa8cbc539232b01fc0025193a17e00ba8c8c7f11029463e2a48510a31b1f9c4b3518b8d86461c32f518980fe076a8c3c7f3102145ae3f3916b219146162df85390c59460e30a857ea3030454875517f8c0a25028bec111048945ee2f585fb103145e64a081bb1262086c44fc8e7113d45de44c83a711af25b446b51758c0a17044a0917383ba45c6494916f92da22328b6c7b50f62197a8b5c3ef12cd458e3fa8814a2ab18a48aa51618a723e8a8aac419219d450e314841905052dae5b58894a2831fe43fb865ea26f15943fb8774a237158488d51338c4e1fec20e8840a20f044c28651018ac2184c2bf50c78ac215fa729c43f0af539462a184b109d9393e25484f29c9315842bd4e37925e24b2709d0d903b937fe31384250e2620fa059c1cf08c216da058c0b1002602ca6e1c627084a20ea430c6c310c130e63c58799186f1c6438f865e986b1e343cd865e98671c4c41c4b87908e1ecc31387890f261fbc5c34b8b86c60fb25c3c83916db1c1c386865e914b18844524b6b92f22492531c1d104612296317892512f222544bb88a493eb0824082822e91b3239c46c49ed924a25ce4bc897692d3185c40b49678c421eb42088822929f10540e890ce92831704317493d92ea25ca49bc0cf00fe36ea489c0cf0dda3a0a469c47b122223364ba88f6917325b448948b78aba16e42b888b3a1f2432a456c91112ea222a452c21b0b2e208a44ec41b1075224e4888975112d21863d986270d6e197c3fc87071071213e07e81408ec715843cc86df0cbd1a763c487930cbd13d6497889c86bf25d4449435d912a25e44484283838a433a12ec04504b905de309843f0af903d634e869b0b6d003e128869d109d001607a800f1c5605dc71b800b1bfe091c14180051c262e1c72682a311722284451896f12e222dc46688c506be0d84006914f06b90d7e141800f1c56002c6ff8b871c9a0a8c45c88a312e22314450896f116e001470980f5048e18fc168835d9c420c544f6400985ba197a002c00f1c56002c6ff829502ee38dc0028e41074a03d412388b9114225bc45688cd04fa00241ae42af82f22282141c177127a38da07ac0051c8205dc1ee8e36801f001472081771c6e0f740bb8e37226e394c3b3800b1bfe19cc1c18247186a30e41418e2101ea384c1288309060e21847288dcf01760b5c45d896b11a224dc1af83610746003c32086850d0e0abc726807500e61f344fa40f5850638840bb8e37226e394c3b3800b1bfe0e0c0028e41048e0e941af88d312a622cc45e84f51b9e0c3c72886dd0d1603d227ac0bb00c61d8c16b428382ee38dc89b8e530ece002c6ff8383000a3904123830105fa0c0c6e78e131ca20e94031868b06be13d4141486185fa0c244b48e2081eb0a0c00382d6800b03d40028e2081eb21840058dff05fe0c4471582951c250016430800b1bfe091c002896b117603d471582951c260c7c18e8966800b21840bb8e37001637fc452893714c6253c182830d1c26394414c86dd0d1639344a0824707061d9c0028260929f298c430800b1bfe091c71582950546384c726831f063a39446e788df118223944a78e4f218e20244a04a63801630cc6ff486182ee38dc0058dff048e21847098311063e0c747108e511b9e237c45d896b114a2daa430c1771c6e002c6ff837d10c238840058dff117218d44508dcf12de0c8c5314005800a1902430c1771c6e0c64728868b10c222b44b788a102ee38dc0058dff16d70df445c4659866a196445140f5861a25a40058dff048e0c2c5b640f181e2005407a43c184aa1dc41e08b6b05212db613f8dce85ab095416a49679ca2373c46fc6dd04fd22e60058dff048e237a31ac063048e22e414086350c76096c8b4827e9173091c45688af12de25c445088b904b618dc13f48df9866096a447c06d0b6d11564a988de85cf1fbc40a42d583020e6488c427f81760b4a12fc3c10b6d05de16a83af1c260eb472083a304be05dc13f8e210016) (ReplayFast.packedGroup 6 0x2092410c6211041141e30f85068a03187c28045058c3e141212cc24704b12176497885c90fb24bc43e485392d6214a441c96b110524664b8891891d725c447548a392e2228a48bc971128d24164ad890490f7256c43d476992da1da22ccc96d0b3123fe4ba88fe920725d448148e592f2245a257c8e5095d24ce4728954924723944a148f391ca23ca434c92310d122164a988848c8325bc320484d92de213248fc96f12a11da64af8768923b25843b446419266190248dc9390c81246649a86408bc3247c2f049179236178247fc91d0bc1166648b859890bb24642cc44af91fe12ba008c85d0021214e4298010a38f1fb410291c68c571874315524d8382086e311821aa4971704316c61d0c5947061c9876f030a0ec41ba4e538b8a184c72948278c42209a2bdc6150af522562e6889487831a6c1e0476580861d9246fc24b11bd446612a9118a1c7189c87150ef8c4a43ba13cc24f04f109de127827688a710b422947758aca1dd20c4c567031109ce127827284eb093c13a4271849e09c2148c2510521160e2b085828afb15842be45818ac2160225dc4310975113e216844e88a310b4228450d8c4a1432234c42f08d1143e312850e8a17189428545118c4a1442289c6250a25210631388409073189c41c483d8c4e20f21bbc25506ed0de612a837886eb09541ba437184aa0dc21b9c25506e542ee12a90ba846b18a411a422f8c5208ba867c629219d08c63148230846718a4119483b8c4e20ea41fc627107d105620a91c0a3971fbc8e551378f7244da868c62921a148de91b8b7ea4931a8415284a1222e3cd2923c04d015149160e8841f046f18a411b48ed91da0772921c45f0b6d49065bf8b811caa15345bb86ed1cc548fe298923d8dda427a91dc2190bba140a919d23916f21294251854d086648cc5bb523988ba151c25252378a4a479c08a8b78a3eb14948fa91e6a46b2ddc5bc92338dda48c625584d2a45f2dbc916c1bf2183170430e81df22e24302915c5c1244e432a914c4b109e1489e3c38930a44b172c42492238d9a1f8a910c0470151483e2a6849e8af715843cf857aa41b189422e85b6a40f115c29b86ab08f1227631387b3113927d631489f4a3a715ac6ab491196fe0a0c9038b3c8c5f2dec1418b8116fa18bc4888aa6928318748e94911832616e430e855d0c2225044938975122215c43be8b670c3a0f248ba88ed837e2dba317c62f16f9206e40d88ec8c5f2dec906828317022dec2dc86110c3a18bc4938975122215749078570a43f020c864c61d2191487648889751116076290dc1ff22d548661ff8b66919b11648788477119a240a864d0c9128148360cb920ca42f19ec36a52158f66211c908521385062e041ff920ca423189c44ec7fb1139483e3be920d87aa2d9a8bfc61d22fd481e53c83530666481a905c1052413042c017520794f22dfc5c08b7701e21bb40678e98a40b187431751fd8c4606ec10d51f38a3e47aa8d1c795234546860c581d8a3371fcc3f8865e91f325b447c50c9a2e20762619c65f0d3a1ec43f14a638b86077a46ac41f03a218a42f588d514c522560e28239014607ea422c8450fde22524bbc9790c4225dc41148d18c4e1c4c8f948958c4e30ca446c96b11a10a0e1418b7c905345bc0ec4283967a0a0c5b891fd10522dfc8cd8b830fde472c5538203240a2dd4446842116dd22362e086050c3a06fc8d08889111a25e44b68895125243248608b1d0a62149429e8b7716f2466453c52058b82181430e80830a6e1aac860892912da23e444684790b2a46828cdcaa70c3a45fc492897912ee48048cd482996e220a45c191ed90921fbc31387b3186520a6414919b96de0f248f648298fda212455385c10c0a187420687ad037e4684444888d12f225b44bb89291052430437b851523360d2453c918516ea480e3668756a4031fb4310840d0f5a208a8ffc6050fda080c20788a5914a162c2c490d6a3fb0a0c5b883d523d9239e4738a78a3f7033c73f51f9847207143148349022205c4117808b012e081c25351f78f7e189c37b84211081393e7278500a20f18a422e8547220d47d60898b7886ab17241aa51f3884a20f28f8c90711e947be072802ea3db0fe45b3456f8aba15ba8f5c45908f146f630791bca3d3062c8c1c5c723050a0e1418623167a2df430291e9154e06ec2e08941125225b444691a0a3d31fd414181ff16fa188c2e791e912f2225486483cf16dd47a630289250c5e18c486585bf16f62dd43ca86151ca6468c5bb88490a622dfa864c6231c3243245c184092395479e29885370a4a2ddc5ba90eb16f1466e28a919a90b300444918858a3cb18140ff91798c4645e21aac7a306a9478e0dd81dc8aff158430a857ea3bb0d248ee51e1841e12d42fe51df814647762a88170a3b701f40ef4e198c46104486448e796ee03c406785331cfd21fe473887e9c07396470182991c31241e4bc890683c31fd43cb881483b307842c581d8a30715848c14e538ac2394a0bbc56102ed25664ad8958a3b3185c40851d78f6a1adc3f151d58b6e1f8c3668468a3a706fc8ba4283850647463fa841b2395473e3fa841d239515ee222857aa397189c42187b3107546860ee81df031606440c9808316ce2dec5ba847f8ac218543d1847e85070a0c5c1492d882a074449651838f2a460a8cdc8490eb9)))) (q (q (ReplayFast.packedGroup 6 0x4562488ca7900fa152c5be8b7701e248b40678b6f1b7631443db8e4e86a7235459e8aa704e629e403e8ae105062e04308862f16fe0d4c48883331bc602c487d8b3e92f3235459e8aa704e629e403e8ae105062e04308862f1bd22df4058924b11ce45c459f48d584e609123e4c7cf093909ce5538b3d15c218bc1398b75010625e428a8283170218443e48b7d249624a48b785c30a922de422c88f908ee10cc8ac922d16de235458e81bb21811f265be8ae10f920a0c5538b3d0c5e2e04308827316ea020c4bc85c316fe1aac5b8843322ea2ddc3768fa51bda336c28a85610b8e48b45b78fb10f6e44b43e780af009216024bcc27316ea2b841418b810c5e171c5be89790a562ddc30990f50e86392287ac7c915c218bc5be827316ea25e428f8b790a562ddc2588b3d154e020c22591851be643d48b8917ea30b02bc032806b0a1943d62e381d90fa6062c88049798f922b843178b7d167a2a9c1398b7501060a0c5c086110ac2171c6688de9245a2dbc3db912d015e012402690f51de11f26553827316ea170c59e808315c20a0c5c086110c5e1f2428a89790a922de45be823f08b2492c49488f922de11dc2199159245a23545b749798f9209cc4bc8b74a2eb1454309915921f72df48b7892924952dc628a847b11f224a43168b7c92f32cf45bf86ab0a2a2a9c2e1808315c20a0c5c0861116fa492c49488f908f2165486047c9967a2a9c1398b7501062b84317828317021f244bc8b7d047e147c2958b7916ee044c30984b10a1e143437b871108ca2e0c3f3917f124a24a44b9916f21f6112c8ac49798f922a9c1398b750b862cf40418ae105062e04308862f12f205340b08b7116fa492c49488f922de1d84350847908f6115c22c843316f245642f3850ca2b3171c8d0857c96e32a9c2e18b3d01062b841418b810c2218bc2e3884717062df43f3924b124a24a44b988f922de2dc423b843303b2062c87ac1910b023a963ce8b6696e3115c2c9845910422de437b851092f3020c00247c984e62dd45bf897915c209cc59e8aa716ea020c87a8155029a0a0c5c087c916fa08fc5b88ea88f932b841398b3d154e2dd404190f50c5e171c1418ea50f9e1f240578049009a16023e4c7c90ac2171c033806b0b6e4416313884a9d4b2cf41398b7516fe1aac553808321ea0554752814d220a2df28a2c049009a15f2896c1d3224701ac2db5105954e2b841418b8116e208fa87acb7516fe00144bcc53716f925d62248e4884e72b841418b810c2218bc2b085c7154e09cc4ba85150aa2151c2a68b7f16f22ddc5be84ab0dda492c66d8fb1124e24ac425890312b21ecc269843312f201e4727c4851c9e16da4bccfb10fba37b47d885c7167a3e9491982a7053e117c230873f1e9e0a443e991f70bd239224bac27315c218bc2e38b3d154e2df44bc86cd21ea01e44ba917f1f563e8c494916f167e2ddc28c8b7908ba127488b8f3f05460d247ba49758c5e171c4bc86cd21ea01e45be85c10ac245fc494916f167e2ddc4ba851916f2077c3e581b9241925d687a809b00f22cf47cd897506923daa4bac2a31e6a076413a91170cfe25d287acb7d167a128491c843f16f22ddc28c8de924923e6a4bcc62f16fa0a0c5c0861116fe45fc4938929120645bc4bc90f516fe14c48f38b77028a380287acb7f170243d45bb86ed1f3943d603c8b3f8b8e46840bb497996fa171c59f89791f452cfe298852516ee2de421f845d093d25e62e3897884e72b841418b810c222a9c139851502a615442a3854d16fe2de45bb8b7d047e12ac376924b124e240c5b884d892eb062c2c0427395c218bc1418b3f047e18a413986cd12ea05843b049758d9a171c2b08b8113e6129491c85b30b62117c23091d50e871e7490c427395c218bc59f823f16fa0a0c5c08b7f04e647d40aa8e01247a2dda139cb7f167e2b841418b810c2218bc2e38b3d154e2df411f91f522fe4904493892b120625644ba86a10d9209cc3a1905b0dda056c7008b7684e70a847f2827504e6445c1ce80550b012cfe5708283170218bc2e38aa7167e211c3668b7d047e2e0c8bf87e7124a241c4b990f5029a0584047809b21f61bdc3ad50fb93e227cc412882108121eb44af81d116dd2dc610983fd12822dc420a8b6ea1eb1294250923908ae10fc5bc8b770956146428086f706921d6a59fcb3f00f20534047809b21e907360e6802ea1eb2dfc57082831702184455389f113e62df411f884b23ea10944af8e4f83724302700c43f09dd2cfe5bf8ae105062e04308862f0b8e2a9c5be823f23ea45fc493890312f31f744bac4a1247210cc21f923492e3187c727496f8d6e462a3b1c78b0ec525b61bf912292d7187c91d493b849624ea4b0c61d22e9257e31490fa92b7187487a4861908e218245bc5ff116d2556312918e92a718748c2425d8cea0972059c62901652546331915884ff092413f44cd8cda13324a3c29b1c01250e126912c92730a7c882493584964512497c247167d0876311821c84fb092413e46338c3a18ca1b0c24d06c10a06124828085a7092c16942cf84960b3a168c24b05a10b5e12582d6887310a421c443b885210ea21ec4290879096e123825a84c3091c13045038c3e140a2b8c55d0ae115b62ae856c8c63187431848238c42208a110c623044108663118218843f188c10f48258c42) (ReplayFast.packedGroup 6 0x25de4bb8924a60f01f40ec41b78c2e13aa0d8c1b7002e06c2982c533019e256a981c12321d54c065bc8506a5ff172c366849c9127086c449857092c306444b0401191e60042075c05101d54bf6063802ea5f71ddc40952f98246144a97bc19312814bd60dd92f383262582978d2730a0d4bbe0ca81dca5db432c975d25f12494ba60349220a5cf013489d52e5886217f2871c71321c54b8e0408140a5c324c443f8140a5bf17fc31652dd96d6432a1f7c3ef104d4b6e2da8236a5b30a2c01752d788164b561028925221249328d5c97d23554b4e102840f0fda2292968c4b1061e142a489c0fd12261412967c2e507e54b3607e813ca59703f410c52c980fa48b2963c2610e3b23cc45547178e3a1c5c32f52c583fe3862961c1ff04354b0623485b6a31f07048c752bf8412045c11752bda212241c5bbcb77043143ce8799204a57703f475d52b98ff6210295bc45d0a154ad613989268bb71bb42ed84d2a56738dc31852b189562392957c7b10ee94ab62d085b503f54aae2a78760a553014c22752a78bf213c2952c0fd04394a8e22c8b70a54332d465c829919a54a7e2ff85b90a5610d491e529d821e00ba924d2490ae14a6e11b9299822e0474017529581ee495e2a084b124ad48d69428818a1bf150486f49558e2a2552909cb6b0c59471642187ef15c31ecc41c40f181e20f5c9098ae09d47033c7514b818f5a48d2365c6cb0cbd2dfe258851296fb1a0489d4b7b9f363d2c14c8f3496f3242c4954b778b2a140a5bac51916e12cf621984a2954f153424f816d0886037c0174a798816081492649138bba0862476c45d0aad235638f87190d391d0e1af821481e32df40788b7911a90d462d8851281e323b45bd80f10c2a2a9c570835114f22df45bf853d12f224a449385c10f2a171c59e8e49086609cc5bb8e5316ea01fc94a4273819e49a2078caa706a229e45be8b7f0a7a2e04078874316ea01fc570860504e51d0e4768b7b1ca623b45bd874315c103c65c08b7f06a229e457091c516ee03c448948ed96fa4a645bc88eca5332df41a88a7916fe14f447652978bee2062469c4350c0e234c2b7529591f245bc8d052938dee208242ec621037e1eb442e898110412de628a835114f214e4299852716ea2ddc5bc845d09624a4638a850aa51f14048d4882084e709cc5be528d8a8a4362945c8f908ed176e2ed880c8c1318240ca877d0ae14a263ca8e48a50f16540ef52858bee13ca941c04d0155370e3f78dc2a5031b4c3658450a31f08148c7527f80ca02aa93ec01f035949ee21292798ff620ea93bc569086a2c748485275907620e420486f7043e1414939c90b113549c68cd85fca4df1024412526d8fce2082935c6a1094549a6307835f120608542ee84d4a4cf1eec1b28774a4cb176c410526385c60fca04fc09f24c3111c24f525fa21225cc8d5d1ab1c3149763df84211075496636c86630d5e1bc4929c917127d48be1058236a3af1c8c28749f1882227c44b351c586a209128d0c5c723061e540c58e4903b610cc2ca8476a1b311742864815a3ae466c40a4b8388ae141a5b3c4b509d909ce1398aa7079a48ba48cc4590a051ab63568919127d2c76026844e93e712cc2fe41cd83a607324f8c98109ea087a1a8c8d50a2a09cc5be90d906a227c45bb852b0a322dd45bc80a513e604540b849f391aa2df44f88b770a562dd428a8273014a436436884a10a322de41a8823f220e044c25c816d00a603ca4f8c27321b20d445be88d50a2a2a9c8d08b750a3e2de4258925915c2494c03c89f11702185c278814524ad27c630284b10b8227c44f98b83240a062c0c98191124a2dec5b39109163a1434287859f08c61c248e29100963b03dc0898b1d24b706ec0ff8218a4a718142e0817101ee044c58e81bb24a5496646a8b7d23422dd428f8b790962436428a823f0226495e38a850ea34309cc86c8b7d11aa145455380a50da21284219843f16f617fc2e090cb124e1ad48d0856ea4ab1814929d20503fe48de4929109043143665be923711a92e0e30185c1170603dc0898b1d037607fc0ed90d904310d761ae82189707143c37b871117061f9c9028925125225cc8b788210b2e076a928c9ed2409493e2b792498d6a249c9025241846616d42fd8840a47b15bc35a923b924e18b291cc1cb005d48d63f388228e7f1bb439f5233884a472a90cc5c10c6547de065802ea3eb248c35651e78cfa11428eac4b10a1546860c98ae0a31f1fb420590d6a31712ac28151858bba140a8bac6692171456631690f9a1f215c287dc1cb031123b613983d316ce2a9c2e085ff032a23b43164ea5883e3a9248dc859123543d633c84509d4b0a141964e4f8dda1cf213cc0590d0209e25b8c4ab0a0125e6302924a91db24a48b78273154e0f3447648d5954e2df42e08aa704e625e45708aa716e2492c8b98273154e064446a4b718c0a2df25b7c11108292cfe258850c967b171c0c581911d4a431a4bcc1bf079a2dba473c1bf075123561e98b668c5f10248e5435390a621ba139cae10c5e171c1398a7911aa0d4c28a8b7d0a72239c29e852716ea10fc5bf8b790d9a244622e849c86a7235459e8aa704e629e403e8ae105062e04308862f0ac2171c4bc835312222dd40588b3f16ee03c40678dba967f170c309854116fa2de49258459125223e48b784770866)) (q (ReplayFast.packedGroup 6 0xf8c68284ff074617841d28b191a820f441c88393193e356440c90c710122cec5598193080917863138629081a102c59b44ff910e09f434580631aaa0c6c63c43e386f6354c337825b114222ac42f891f048e18943138629062a0c4c6aa8c79168a1c0c1428a7307c613fc59c840d164913fe3128627081e102c5df43e38c4e13e427f8d4b07c6103c20580fd1982057454143e3982a189c3148b3707c60f741f086d90c3618a4206881f0e021bf44e586410de21bbc30688090ed21782539c37b0cde096c455885f115221a43148b270c4e33045398b1701fa29fc2088a86962f18943138bd508222eaa539c6d90cde1894093815502ba30ac6a5803700be021c39584f90de214ac5e947038c4a1c0c58b93e1169629cc27c8cc102ba352a58bc3dd075e3502381c6d90c520a4458c86850d26353c3948703081a103c58b4b459aa61b6431285ed0c4e178c00f828b050e2c641ee8d4106f21dbc6ac881910121bbc5b286fd16c52c66313862916322d145a746d7969a0bcc9f6837b195a1b5a695c2471a07097412c825b006e0104334867318ef19bc63b8d96995b0cfc3a483df169131de6208cad1b4e35ec2bc93c28e930d0c1a086251a6619bc36c825b1156217c3a486f30dde12f439585571a551d263138803109634f236bd3ed06f61b5c3a493851a5e19a412d88a1158e0c3c63b830927d6340a9f9c06305014e169c280f70c6a0c249f986db1a294e169c2830f19154e1636d8309061e4fca3a4cd371b3619a41ef8da304b61b6c3a446d7a7da0dec36b8d3707be368c36d866f27e91d269c288a08daf0dec31286270d1a1d243928309061e1b5c9f987dd1a794fce9f98c8b0cde0f7c9fac2d122d2096a9f9c0bb0c6a0b4c68a88bb0cde2da412d53f18d160a029f6cb4d07aa4fb29f7c0bf02494fb6314823f196d4fae031868905014fa61e48426968b10445a253e783fe181410a53e5924a4b7e2dc92dea7c71e5c40c53e18c4a18a458c80fd169535c63148240969b4f7c5a64c5198a235c29efc62907aa08fa9eecb5d27b70ff45a453d996b22d5428c8b52a7af248c45a4cbd80ca0492628cda3063e34525a6c26318a20bb466d8cbd0bde17b42f1838f073a33141fa8ce310320f944048b4ca7ab00f412c53278b96173c05741e383c64c9a069c03f0872447c06953d3806e42e29e8c03d21714f3e2469126a79b018c3448339227e0a029e5c4590a3e140a9e4c5250a094f1e3b78374a71f011c0a2938ea78b019c0f193a8a513171c30a9288a4e3185c93853c3892619e40268452a59b147496653c18b7e147c31653bf8b7e4e0a9dec5bf0c6545263319148a7772ad47298ab6a773161c2ca862d16d6086a9dbc5250dfa25fc41085890b2618b45bc850092ff25fc4c0890b1c6e14042c3862ca76b172404b81a703f54ece2df853712ed4ec60268679092611429d7cfad1ee21cdc7d340f385da014407953ad92b224aa7dcc6150c2e44ea705c1f1035937e633e88129beb37e4151829d054e37d26fccdf9054a0a647054df99f7237e29d5cdeb1e9a0a5c79b53a9809202ba9d3c1f103614e96009801f035d4e8e1f2902ea2b316e48ac53a190fe24c29cfc0cf02854bee0cb92fa9f730a7c7dc539d809e06d29cdc5052733174431653978c0218b29cac6010a6218b208cc11f023200ba9c9c053271d4e460978ec4a71f02fc076538d818603b2008c01108754e2e02a80590af94bae9759204a713152c3b05387881247929c2c8cf05a14c6698c8926a707180c3164743912e033c3078742a6ff39249bf90c6a703431c724818126ff015c0d6537d8bd217ac1f9537b85b20bca5c9c3fd17250fbe20883ef25894de6144869ea6ef43449ba823712be17e4232850ca6eb16cc0e7850d26e712e401753718a22143c2d985f9046d05de2e28176a6df013c029857ca4174d3c905536d850e0c92905d20b26d74d3c11a8233039e129a9b4d1ad107d4d9e083810d005d4d9604c808d005d46c641d91b110794d8e29c9324a6c31704902535f8c8e0dca9aec52512ed48ee481923aa6b71fb44bb53599eca0f947ab53578bee13aa9aac20b04654d4e2d185b309454b7696e924c821f1194087850ca6574d4c1bf932aa6a73bb41c38f30a6a32dac925519f8f5a467a9a7c207039608c29a6c77d116d49262ff9248a6971c7421c50fb840e43ea9a4c1bb12c14d1e16c82f6a68b16e4302889722120d7c35a8925042a15bc264862ca6870e041d352fb8b72182c299862d124e1ad497d8570a68306fc4b0533f808e03b299ec519267712ac282533985b20fb299bc5f710794cd61068374a473073c91c4f0f86fa3c3a999c11104694cc60c88efaa65f1bdc41c51af8c3e46ba996c7130eb14bc60ff91fc84434bc4110532b86fa3b92994cb6910dd4c9e0be81d49c2706ec70991fca64b01fc8605323904e27b43164495892a120c2db53218d221a3c2db531b8bfe15c2562c5b90b7a16ec562531992061362609d319182525de4bb862ca6330e0498c50c3a2e6430a6dbc1bf03b9304e98d8f8296772f0459d8411182536ae6d588091b6d4c7e21a856ea63b02ec167531b86fa3cf298cc3891e614c5e16c82f0a62b0b641fa531385c2197a46cc8d913054c462388f98a26344c4462530f9cd2371c09a8eb2a61b14f4318530b90be1bc2984c19103b9) (q (ReplayFast.packedGroup 6 0x4546b8c54721b1359e0e8841f04693566303931e9a5f0a749e64c8b8c0a4baa5b1c1bf261127c60e089f091a716ec469491d84a22d8a2afc5ff22b1027e2e2809e895f157c48e442b885612ba63bc6271a5d182633e8c8a85630ac463b41e380ce078a079c0c301e509762de8608848f091c12e44cd807e13326aac5b90bfe48f22bdc5c50af5354e1b491369a971444287846526e5350e28f84590a013506035848108d134f610586290fea185c2fe4d378f5a208a699c4ab279534be2b1842f0b9e34ae3d985b69a4b1fb49db4d198f2e204a682cd051c060a7c1528fc09a2b153467c4d11886a4232685d09320a61cb484a4d059cb2405c14b8fe899bb154467c49479bea33744a38fbf05423852681c40f1046165c10d4a518fea205a449c60b1125292620792a4836f145466d81b7148f291c28c852b1491291e528851f148d06de2168431036d2416482892a99f310b421780a30b9a127a676c551015133766fa8e2d1f960a5c7ff4cdb885a10bc97f42bd857a316266ac5c70af933362e78563085e1edc0e485b6997b06540c889b89127065c0ff8892995b289421a8a2a993f042425c850c991b211c570473f8a6a1cfa488c5451221322e2bc8452990f0b6413582f08d971afc36549eda2fe27b49004b6b8c622dac10e4c7f8ba6177c8bc4c7996be2c6c2088b46987b1c3c385865e80c7018c0784c258dce197a49cc24912710abe1578360984330946768cf9053e3082612cc79184a0a6461e4c79852e0a946884c7782ae4ba2639c069015117be2f785ed07e20c441fa4c5d8b724baa62cc67b00a209d2629c1550481314636e82d098971d9c1b04a83807a2a0a622c67b0586012c13a4b17856e2c5a620c08710d222a2381c56b16210e4e31387551095018e031834307261c0a615c5ef0bda439a381cce90e06018a539c2dd05b62d8c5398290983b0e448634c1585b600ba5eac69905212f4e01d914a977f12ac3f393b6975712640564b39a21e4352031d3df00c62ce431386290792109c6644b65807a02dc541ca8304c12d8e328828f005d2d3e3498290969b01a4032832880c717bc2f682d907ea018c1c783d50c5208fc6608cb7054633a43ee8cd4967317bc2f6840921ce2ce25a5c2db25b12ce61e48b38968b03f46364b398c4e18a459c8b3b8e9219063208b369673189c3148b23177a2c962078ba89633237c8b4826086b719b41ad4b178d262ace0348290923f1b6c16948e190c6238240fc6d90de113e627c90d289ff44c419d43e38f5a463a1e8c12704790cd6235855280c7207c48f8063019a0dec19f82f105b60cd431483d1047d0cd63128629196e33049ea88a3118a0cd4093813507c632f427f481f923e018c06686250c4e18a458d8b5f16aa207c1788341068629d46b88b5b01fa1bf4636830f19b9207e16c881e950f16fc5ee4a83a652034253fc5ef0bda189c3149315084d247e2f785ed123e0e3c98a4a738046197a4e5c7e71149247e131881f96922d643138b5f0c522c6c8ff8ace8ed3103c5af47498822103459347038c520d0412046d780c24fc2320c40b17a113fe3148127048230721f1c629024e04ac1208c6c84fb02ec1694063969a018c19882fb169a4fb403183e30c820dec01b825911422b1c45188c50dae030c13e43938bda189c2f1839284fb09f419a4393a7c6212a13ec6250bda18a42f18127025e13fc092831b06260c5c02e8d191ae609f41d28d67066e0e4c3938819220a36ca27fcc8d09fe0cda36bc33105e519060318331169a1904179461b8c4a18a405f861a8c830f8c031833127da2d341bd82fb0ed2228c462837b0c82049c19c876911422b1c27f8c4502aa3372320c37b0c4a0cdc393876911422b1c27f8c451b461cdc39c8d9b1b1a12642ac44ff8e4e189431386e3062a1c9418d86850d1a13fc39b8c8b27e6345227fcd1127e6321a1f1c06327da0dec1f184ff0dae190438183370e5a1d246204703824e1c0c19c872d18811da6123825d04b2096c31e80410cd231da381c12702b21c0c19c47498c4a1c9c39687310e06156424c8d968c830dec27f8641066e1c0e399872d1b1119061bd803704b222a443488f1018613fc320846b0e921c0c093814b0672021c396805f19151c0e31287030aad1d2601b86250c5212f407384e50e920ce4043872d00ba017c3b44749806e1894314812f0e9208f40eb833701121cb402e8769824a322a3a4ccdb199a19bc21c46418c4a190407385590e071c9c19b46418c4a155432085528daf018c1988b4d05e5190639381270671186e0a28cbc8bc31cc434386ae8b3b049c07644ff848e231c5b48d0287c7018c1988b4d05f5018e2d585ad0b5e16741f1806309fe0bac17f8c5c89ff0dec9f680631a56228446783e30bc2190427f86350c3631fc1878d728c370c341858c8c89ff186c27f46419a4a0c3469b461b81760b4c36d8c508bc334ac45088cf158e1d2436e88df05a6001c9f884ff89fe0c2c1828c7289ff31fc1838d0a80c72d3417983e31a864fb41bd8d530cde096c4508ac7062e0c4418c8c791a0a355403193f0880b01a401743e38bde17b420490e727da0dec36b83e305d634ac4508ac7080a0bf41808c531896018c13e440587460cfc2f08b1887c71b5c9f6837b0bda189c31485e30b3a31646a9866f04b622844538ac708aa) (ReplayFast.packedGroup 6 0x1c8ca7b45dd81fa149ca808631081224944209109120e1bdc48942219076102407e85272976162c2c392750bba0882a83d25f29e154162939184aa0714e49de55018a4e18c48c28924a9ff152c27854fd8d7a117c24e54fb8e42144a2d0c5cb0d9a1f8c2d083d8a9f3149c07e85bf12a611644929399120e25aa8b9d1730c6553de20d92b8a9eb1c4c64654f381021aac72e54f1924a18c2a77d17103b553b616c834105ed3b2e3fa91cc9ce339c409a8ecaa9d7159c2b28374a9d30b8c06554e7a1d60c3ca5f54b189624bfaa4ad4b1292a2f82a58c5372961539629e92c898ff17040dd84110f5a4bac63f85d521ad538e3d690d6a9c3171c8804fff8b823ffa959d2b31301537e041922ca30b241c88480fd043e08742ca9184993f151c64f48cb8d8a537a077c05101dd0ce64658338a9bf1ae432f54dd896a032a972c56325c9536e29e8632a7f74fec49254d7a9ae2a2429e8be0a9b313cc27784b10ab1535e29c85371525535608a850f8a8612c428754d3910a23ba2b6c5ff0ad953462b3856506f1533e1438d9aa99b152c3ad51bb8c4a46eaa65c44b0af936262588d88a9931bdc22b8b7ea98f202484f523d823648f2a61c5b100ed244ea618912927f23ac49f49138a4e244aa62c0fd1226530e2ca8506a0470f7c81154c1810211e2a5fc4b10a7e4adaa5ec41b23614e6644d9109121624949cc8502a97720e441d86f708124e6c10e85d50bba18b45bc8504a973149c300862d124a44244838b76a96f17543164b77895603f45bb54b58432244c2ea8907124a492a9cdc89b2212242c492939aa96711744aa51a78c2e469a945c51f25164f02a4ac537292939367268fdf052e4032879c60521e64f9aa58c52517b5464e2d481c723254dee1a0937aa95f0d04a4254ad87f22f42a55c4630b6d52a61fc8bcca26314c489854a787ca3d7a931c26f24c552969268b46a9471bf457e549ba9362e72a50c1931735527e0c58214a93b064c94f49b9898626e2a4dc3f91795526686385830b8a449aa4bc5370a622f62a4ac51f17ed524e79f82951ea952460c0948f80aa06d2a46cac70501096e337825a8c13015c304548b8a6e18ca4a5c455129552262be91e7218d521e22c93bd124a241c5ba548588264ba2a22c61701ce5112a41cdf31e7e0a5c7aa4da3833e368a98bc34105b20c9202dc5cd034e016a85fc341262d0d8e1b190bea9033e8c41a8f869b1b023c0e98d8ca8ff095412983eca8fb37e489d51bf8f4646fa4aac11512a923ee47d892aa8f70fe45e7547984263a22a3bc10f04dd51d61ff8ba2a8e70ffc5cd547188b2145c23b546f865651b60378290a8d70ffc5ce546987fe2e52a33c3ff1721519602781ae921b243444f8218a8c7098c9bd45a18b6216843689408a8c30ff45e54b3f8a862cfaa2fc16900f2517610981daa8b703dc0b75459881645e2a2bca7b09e551562a6843f09d9223e038888ea2f3180c8bc54538a322f1a7ffc6031ffd51460b78173020e513e032802e8bb718342ed4da3841a368a954c4e52551498e931802ea89b106ca15544b900e23faa24c54f02dd511e3fd9432a88b12c42a184f0a88719a4130544188364ce231cc3610c72098285fc413267112ee85f84ba80b7111c8a2936f2716016a951c517254550fe61b9416a87b01e40fd543b887e17143c0808f093d50e626e85fca86f0b247cd528ba51624a2172c4b305ca1b9aa1ac603240950ce38994168a1314242db543183760862a17c5510ec150b67ba8df305423cfa59ec457167950ae16c937ca85314648c54b2588222c92a0ec4ab2839509e2098285068e0cb23dfc7c1248503be17680ee882f1efc20b92b88f1f1e843c7865ea84b22c443746e58dca12eaa11c51d21e1508607d884ca83f1bdc95c541d8a3a140aa0dc3b10b6d438e20d90e28f0310bc3c0541990f20502a0bc7bf084221024e6c45d1399505638a875aa82710cc26954118f7e108441f47e98fce1fa45e8540f8f3e20628bbc37f22ed503614283450649502e2a390e4a813029425254078956241c472858d16e150160289308a80717c4289540181ea0a429ffc31f0a254ff62678da4a7f725cc4134b7d80b22df29fcc0b11be54fde1cd93f580aa09da9f8c18106ed136e127825305e1135e26b85d109b54fb613182f0a1eb122c87a53e183020e441ba53919be64e447ba53df901242a29eac28705954f3607e8502a70b019405449f793ee10029b9c1bb25954cbe1428324a65301e40b8531f8eee157a94ec519272d03be06180ee8213042494e531585be0fca984c67f04ed46ae44c91aaa5ff119428952e985b20caa96cc2d9064d4a9638a8510939b2734288923d824200ba8c7c5f90a19456613482fa96970cb45a5832aa29701e48604d898a8a3622898c51917ed430e0df90c291db128c47684a0993f117464f510587da0ebc19350d98e4621042fb90958a1e144c22e855aa02f18049b04fffa3c63fa68b893609f9706ec8e34fc18f524cba35dc6bb0d8e45027dfcd511b2a1cc46d04e15885e158c2db4e0381ba038c0174d8d821a0a2c6c64da386ce368a6fac59b0b5207ea6d1c1c30311366e0e380769b1b118403b49b98aba181c47f49b7936e26e401749a5934e26940174d898e2a4ada4e6c11b21dd27264e489cd005d27764ee89df005d35ee20c93549ae7))))) (q (q (q (ReplayFast.packedGroup 6 0x57161508f2cab8717045b155c18b8237e60df91da902b4a243ca86151bf22052adfc1f303ca16daadec029005a084497248d38106064c46952c98a664b22a0cc0fd298a506276ac48b1da956ee27290f4a7af16dc1de9400a21b1a2435793d7221956e62e48e48a2bf010c8af427180aa0e6c13855b780ce07ac0544c4b82f6312a8a3d1470dad3b463448ed0ab6b16c43f147b18f620dd2ad9c46b015556c62b5804310b705ec3b3838510b556be19f82f08e3b1c7412355ad8222359aad5c2450482071491755a9a47216da283c4590a46141aad3c7ed104921863d9884710c21f8aad2cd512b4720246ab5265a4ca350a528c61714a115be0c9856ea7f74fec8bf4fc18c3a2dd47e08598837b017c0de81daa98f531c85155a18bf608ca9ccc7b324f54cde99b9398a59b033c5bb88792599567e2e38e48ab3b1e74a7048ed8da623b2acdc60b03260852a11c60f019e508aaccd1c3218d4ad6a8d85332569565e0e28419245d56563cb8956ab270b6489a48d591aa4712ac8c4352091563e0888d7aa8ab08148bc520d8b964832a1dd54d0bf217ac2a6817728aa2d9c0bf951701be50ec8e1554d8bf217ac2a6844301ca13b291ac61724694e4e2729392873f19fc1cf513584161fec20e83f2a0631a2c36e954c84ff2b1c467910d0c7609fa76ac2c70da9393676a8fbd053e393276ac257054a3932768d1350501373e76a8dcf08e23b42710d03108e238823abc8610ead56362128123108217dc2fd85130b6608daac5c2f101e1562694c8317269d561e63b8a44ab0b04a40ed55838aae394c2ac42d38db602e406c912905a556062b28376aaff0714117557d9cf204a46f1557ba23e0362abcc47101a555de0e39122897712ec2fe5575852207ac07a557384a2094c19451938386464a62fc68f2642317c0adc5c708a505260ad8149045d384e2de81ff032e384aab8c209045d4f7e9ef90aca58f01149638438aadf024c04e9315805e09bc98a49578c2e438249fc65f21fa1e341b492ae83f324fc35841e983f207a42db473f8dfa14a43f3873f12ae55b6483897316e255ae2c98820aad314c43185567809206d2ab0c20b2ac155964248d18a1b7082c3fd87b321b5558e4f9865eaac31064874555f81ee359a6e1c7b31b85218643087f71919557621091caa5b74b6c420555b8b52159c2f8823709d613c4029929890b3216445f528b8b7e11649455489a28a5222aacc0e101d200ba8bec1d10c7f08c48be82368c6f1ecc41f42af8c6e18fc1578260984b158c2b285f10be6309213ec6db04f91e0e2b5878322bd33262d183bb00e5331e6648cc70b6d18e645d8b69111a18e2a89d51304ed555e1ee83e51eb5555636d82d69fab1a4c0394f138fba3dd2039c00f052201cc2db4f05803a00540564efd9dfa0e1c1c4837d1e253bf677e837f07163f5277ecefd07023c12aa9c12d1cf1554600e80150151534e33782611142233c36d827e8ed71dac3b883a08337534c0cd554f802a0b6c13a48b5916a2304aa6c281000e0b4aaa5c5fb046d46962e191a4a7f3049c03f93f8aa93081c117521d824609146b3425d832a487412e4b77920e44240ff8b7696cf028c2e68613087e05dc2a6805b093e06843c080df16cd534ea69843c833305ec0cc4fd7852e0a848014f159e2a3c1c1bf8fd69e2b0e1c1be8f14a177117c2514399873242ea858c7310e6e42c2aa3c9252a8b1bf4282523783fe48dc3185543818e0bdaaa0c29b1cb90d76879858b06b954fe0ff92dc86bb07fc1ae93e6aa7b18149f3835f124e18c298cc60d26314e8653d82770cf6128a5b5c1ff16d54c6625585190dda4c64318413fa74204faa9dc2f704e154e602595378cf609daa9ac5670ac206d2a99d53320c61cbc82d55338e661cc484c53f58ede0dca1cfc39f27e923ae3338939087223ac4575531858a07d4054552f8a4e4ee2a96c58b0b2a11e2a95c20b0ff6436a8e4c5c9239154a6109819a8a0b241c4b98504aa4f00ec10980d0a25b02bc1ec87b70fbe44b2a92c39d26114f4615193d0aa4701a415580aeaa43084c571551f81ea4b021d5c7ad0755547661e8758aa3718042998630aa33255c4ae89071c6e18c431985d10b0e1402a8bc17f035952ee2b085650f4d16360888341046e05b486881cf1c0513ee2c684fb11fd141628385050b264992486c527298a2494a5d890c843b149ca82939b124a0872a8ac7fb1071544e00b801306ea193c1485511824e535c5ef853b1809543e30a879522c55436302920495c31fbc421872315c152de09094b0a407152c901421f97a21bf45e6421d843e08742c594b6a98b241c88494c4a737226c9cd890b0b0e141a486c6310c66174448653b98c0618c2939c527230b4614492927292eb1e642e38974a63716e498d456d8b7215b26acc5bb1ab1468630a91a094e70944539527788d649da4b7c84912dd4dd60e59374919b145c466539986a220fa524c40f040a03f42938a4927724e62a85c4b30dcd54263ca8e529c67202471955018da6128a949c4570b264a4c289542181f25082a71c6030b8224a48b78927127a20341c591e29a0708144b991090fda340a83fd07f20fa1ca483d53cd8382538a939c0fd0a4e540431985d50ba2161c10e9273279924362c5890ca9771754318490d81fa243428252758f6653da489c7b31077) (ReplayFast.packedGroup 6 0x276403f899893431bf43d688209337152c66d49998326375227ec4fd1315263637e9264931706dc50c482588124b0a27ec98d079e13f411f801b134200b495d81af25ca263451386570ca220942a787251332270c4c589bd0dfa268c77b4999933629744cc92f514b5297637e8ef71326064c515499b93364bd452e4825a5ca2634513801b005a4aec0d789bb1a2a20944c58ef1134732f44d14d15a4f6249c494835f22de264c51585b903fe06ecacd819324aa076c06680f700f205aa62ec9e1144e195c32887252bee276a527c6ab23d526364d08a27003600b4014802313764b9452788251386269420887ad18ba1f9c4bb85bf131931764dd8c5d1381293e97289a1144e4ccc52289bb141607fc2088c8b24be31fc96e85bf124a580468a8a4ea6674b940ff89a1148a45ac50549ef86560b644f752e589fa274a4d0c4fd1342274a4e3c99d07fe27141b189c69343189c4d08ccd257628ac4d992f513254aee216801b005a171c3098e492be633563098cd4934326cc27e87b30c4e26840ea85c71416264c51581c125e526864dd8a27113a211c4d08631124a241c3d994f70dee10b468a8a2308b203c407389fb0bd625c24fdc41b0ff6189c2188563285617f24d0c525147113f627e958e931b26d42e08d15131513f6513823909fa1fec972861316de26ec4c6944d1341263693d892922de27eca26898c9b5f064c6db49fb8b8227ec6db944d13dd27ee0c9944d13f513f695d8239137610c42b18d3d144e195c3288725109626cc4c98a41148a28e493d85c10fce149437e8925276e42846d7850509fa054c42e841514154aee21692b393d203c293dd17f2c01484e3d9884724f547f607394eca36706ec07e8527273652d28bcc60503fe149c07e939b298a572a866c51d2575410616093f699f308e40e28cf89b874e545bc92a299f310949994b4584724cca3d1c7a303592926040800493d3153c07384ee92b708e4ad6455f80fe157c2e58a22836f06dcb03455f885a10bc03c807f2a02288a110c07f00fa27a20dbca310abe06dc51391c50dee210c3f787b30442370c4e9455f944e06dc5188527168a256c4c98a491482180c9698fc10abe274a524ca31168a264c2e081b7144e149c4ad842d251228ac2ff92df149224944e989732402157e50595f10b96288c2af89b294c3289c32b86510e4e1bf439285572141281eaab8f7692b7266c530852712b6270a4c1c20526e5256e2e0842d040625e41fc8927140e0d7c4c191bd07fa256c52b8a69019a297e3cb9234930710b40c581932bb62972412c51f0a4a26d4afc89bc836f06dc5228b45132628c44d983fd1482472c20491e5084a297a2afc42d0a3e157c9449602836f2d14513842d0fda28c44c989890b8220944e9898314161eb420689b313764d748cf8a39148206dcafc92890abe288a4c1c62914620744af88e150b96288c28f855f1365227e492929c8abf28ac2e0842d0406064c4ad8d550abe0334656877707fa48d45204825968a264c518840f040a17048bc91fd2212227c4928983144e20948658633036e57ea66ec3e520812d165138b4519ba262467c89d3038a561c518852713763f06959920099f328c4293840b23092d1666e85cf144e00a4011898914163334af889d3024a09045a245858b0a23fa52cd21325852776216801b005a00a401189d9251227724ddccf9137618443058a58949f10b45259289149d33e630195fe99bb289c2168a312c0a29049448a2b0aba16e42ff93e5144633e468a8cdd0a2a289451c84ab1a4a4b7cac38a45124a24a40dc81c923961fbc1ea88432366241c7e08a0b0812280c2c990cca7cb28c4216960514824a2451585ff27ca44244b9960b2c12274ab05c5cf2be2071450592012b0d4f96518851f27ca28aab04ca7925a6282c0e49586ac0f2904b02c3fd1365580e1fe8a40ac034f0431889950a2a149466d8998abff18142ff89c0abfb071463b41b7944e147c28a81b719b6293aafdc42d14b64a2453355f98aa2336a988d3111f5520963f686fd104929662168a58abef1bf477b4a5f933a075c216801b005a4a2442189d9035e064c11f8efa94b3297c9448a58938310b400d802d0052008c4db92891381268e1e489a28847108c8e555f58f66211c6ff55f38f3a06b270ac5c70f6e3852aedc5c72bb515f62e4857ca5cb18a410592e4aa730b0ca9c55f18f6e18a40e88e148e8707fc3a192c2abdf17cc2f685b6a3e716fc8f955ed813605caaf5c6151c9157a649988c0abcf0afca9255e5825636eaa38d5250fc518d614a8634a3e337841f28de48a07116421a84ab28e247c428155e38efa4c6a40ac815085a4a2240ac5c710294d7e9af8276abc34f0422c9300abbf1bf4ab648d9881a1eb446c9200abbb08bc2fc9106abb317e427548d991b25762aedc79d0b0157660df90cca1b710740e2820b21b608daaebc1c504724552966c51d259957560e28111045d574e105919d083a16d4a958232aba3048c6bd55cf83623beaa8fc1931ab146262e19188a5cf19f49734897a272547a1d3c0cf0f5a4b140e08411112e22641af88d727ce0dfc1d350df8c2e437a1ccc76f07314c7e29c931eab9b02fc85b46c58d8a1d820eac023005a075470a55cb843224942c5862cab9315342784a638106298a466c4351199571e79682a31e99)) (q (ReplayFast.packedGroup 6 0x7145a241dd8b6a18fa0dbc3ff1481050651881b70282262c522820b13f603c20a0c98b03ba05040db8a25144e194428c820b2b1e106447346518cae2dbcaeb84190222263c4d3865103aa4fea32bc51916de082cac786570812239e300842d047218c44d989931252170431f916f16c6168c50188e714561e742c0889f8316250232bc4090416146421695d70222263c11b89a7037219444cd87e725e628449448a0e8ca31bdc37e8bb9069227ba110c50529e1075628c86010b12164c3168b7916e106de0ee8a25036e28640a0822103aa19443d98a270a3210b421791d129ee1bdc52086ed0cae173ca43951914461cf4051926a8caf1bb428c8601085a10bc31894872a322494494873d120e45bc3508b750b2a161c4c98a230b9626620eac651144e06dc50e91d114ce14643d9862729ee484437b9487149a172c32b81d5137a0ffc4ff83631409195e2e5842d085e028c3ee84a28ca328e432b86510e4a289c4e981b7113e14643008631124a241c99d80f71432291492f8a0b295e03c244fca270dfa29122ecc413220908864e98a27036e07740a095f9148e088430f8a191392227c5118a25148a282c22c85bf038210443d6929d124a442448a85d92499227eafc889f037617045118a2508b2180494e89252212241c4b580f7284e279c04190c0913f0f3c4c9455580f21a848f54221944a57e45238a270dee521cafc8a22843b16fc9518907113d05060ee81b7144e00a40118989044204944cb8141133a155437b821d121a273a10ec6f7144e149c4e387b3108e49e4204821d13ae277c99d8b792a5d271e37b8a270a4e24344eb89df13c21f9c4cd4555948215544e389cf13c227263d988472a29271e4e485272772271c49249c99436485452b49c796ee26ca4e2c343290915562938555230a1024078834306560b6450c45558aaa273a4cec52701fa275c4e789df242a27843f3899b0dee15564e283430aa9266e30084ab12fe55b441089250b1218b22aac2d9003600b40148023290a0cac4e484091702260471b952e8283265c0118029024a26240db8a27085a10bc4cd85550b961b342518079028203f44e7880313ba275c293801b005203b44ce92df126221fc9cf8331268e27120a0c8030a4e05044eb89dd0c0216e44ce862d019e24c443f813c8283212421692891006149c0a089c1259a294a0a0d2df124a24c4a62887f0dee050419887589337149c66d899b01fa090475d499b900610b400d802913ae27744ea843501da3a8c4ce4997944e26244e389970aae008c0148125144e262429386570ca2276c76d88430e4a3b6437e89e11336295a4edc9db14aa266e12090cc932f155c0118029024a289c4c48527036e265c4cd87b30ff6271c76b89eb13b6295430085dc93d7149c4f59185121a1024a0f49eb93ae1bb44ef49c781fa274a4cdc557004600a40928a270a4e266c4e3884b247e3b6c07e89da932f286c50f89cf143a03f43768ed6844307744cb898b0442289c4c48527085a006c2178029144a29043009289145603b44d985b9019e18b44938931120621fca118cad1446172c4f586cd094601e409e80f708322836ad58d7a93d7291451386570ca2155c3928a390dfa3a9a4e3ca69109629845334997931608848e78a40844308842ab8a271312149c4cb89c71f3927664258fa2938f20247d189a38fa63e824cbc9970489266e52a884b14c2295a4cbc8030442155c51389890a4e10b400d80292bfa212c845909f01da3aa42678a248443289c0db89891432484c3018527085a10bc32880230c62249448389730442282c5128a4517021f9cab6840901e21bdc16c834306560c9c07b82911a661b3c51185cb09460aac17949958b96128a110c629144e2624293801b004657c420a8ccd0b9603dc2aa80ab079a001411089971a66265227ec601177d077627e898909fa07744cd8241134526de3d6898c9347289c4db80fd134526de01184fd0052266c0928a271316268c4e389b718da333450549c78f661fec4dd85dc936f268c5138527230a104452249a393a6266e4c584310ac634f452089b307fe08f61ea8a0283bb264c0ee84fd131608f44cd8245129d266e2e08a270a4e26ec316892922de006c01692bb035e13f401180ab131608f44cd87270ab2268c0df89c7136e46944da49c7a32a292a4dbc92922de36ba4d1c01b005a00a40118a0d134a283c03f81931bb1266e00d802d035e008c0558029133628344d28a0f00fe064c1228dd49337170429389bb0c5a24a48b789250c3e006c0168029004606fc4cd89b7136a26f42ae8459242624543d689c2933706fc2e08db70326469452541dd83ba13f412241dd847a172caf8898b0b82289c293842d003600b42178029004626ec95d862d125245bc0ee89a3134a06fcae0899b133d268e2e585c1085a10bc0c98a0f037e57044f5899b8da62666251807903bd07768aa81b903b908f64c584fd144e006c0168029004604944dd92bb047a06bc4cc85cb1336268c4ce89d903263bec62e8c9510861ecc4ef89c703a9268e2e08527137618b44929109085a006c0168029004603f48d981bb2a0a4b2c75c8eb10dee10240ff89b7137a15ac37e8ec31d8a270c3e192b893331704293862d124a442400d802d035e08f401180ab133206ec96594f903fe26d24ccc9d5133a) (q (ReplayFast.packedGroup 6 0x31d46918daf184e04d4a938007063a021414d8d0083db021c044839b19dd021e2b385650be617d404382f507e9021e2b2856706ee34840448cef0ac2021c62a805103da0dfc1ab8279193507b62b2856706ee34840438c5503da022467780510d62219616095368d63309c0448cef1a5a336c5ca82718ac216942cd84a3094a13945be41ed84e234c40448cef0be615842f282bf0dca07b453d8d391032326c6938809071b15ac5d24271811233bc15f8356810f0bc40448cef019a021c613804b057e54ea043c0cd0aca159c1bb8d2105e2022467780871a020e3415486b105ee09c2358c2f1019a326c10982f715b91abe2b08567291d0e360448cef05520d5a043c03305e2347c09a80cd0aca159c1bb8d21011233bc2b0808706fe0d5c64d805504f30f5c0d9408785e2347c14d808919de0e3413c8d2d0d120bc468f829b00c2349c2388087291a21921c6c08919de158433d838d05821f5c9fb8d27168634cc69c438d85e20224677827985ee09e2178c08919de0ae40448cef0bea17cc2b2856705e20e3c1bb82f586ea0eb41f942f1811233bc17a8d3105de31541788c270bea17cc2f885610bca34841fa838d07360e7464d8d391032084c4048af7168a0f746938d2316fa448465e84f10a9a29ba1c6c08919de0bd469083571a620bbc62a85f10bca29ec69384f306b3133c5cb4357811233bc1bf838119360e7c69c42f5811233bc17a835701120ae467742f5811233bc69c82f5057202241388cee85eb0224677856119360ae488b8d270ad60bd46968c5906b2315217acc9b011233bc15c91171a4e15ac1788c270ac216942cd86a108e2128c5c242f181e2022467781ed1936012c15d95251a7217cc2f885610bca0bbc62a8d31103220241098b110ad6349c5be912104af123427841ed809615842b3839b03e206ca044c08903da326a044cd3b01120bc412b814d1975095e17880411a2a34b4334838d04c222a4478808905ea095c6938a5508da34a40b18cba84af022407885f50be2158c2b3804d04ae340412880691c0647da17acea305e3010468a8d2d0cd20e3413088a1158e02241788d2710d2340412b82c50d61095e68a8d2d0d120a64044804d1156248c4508ac701e2095c2b08d1f27e631d417a845308d61234357873b1a510bd63258c9505e91ac668a8d2d0d120a6435893f318e91ac6044804d0d6121a6044804d056601a46d780a88d5f19a414c86890d5d0bc607880411a2a34b4334838d04c222a447888a7110a2284563808904ae15ac3b28a5508d621a414982c50566340434493f318ea283c93f804705e1283e04482b3058a345412b8a0f197521a625e8561151e02c478281d7033a033c99f8c5483db022402481ec8d6336bc9c245e188d602c2044cd15184e03c412b8d2d1d8634b46138037054a3ae445589230cd2022469a86870d6102266968cc9024e309c01b82a51d7222a443485e11a3e17d42d48eb118ea017c0448cbb03ae090c76bc30d046d3ac62f08d1f1a5a309c01b82a51d7222845638eb09993309c01b85e11a3e0a9475c88a910d2228456380f104ae3324761ccdb05f13326043805f1d6231d22f0cc27066217847618cc88bc3309c2f08cc99a2a34b22f0c2a1006e3ae44548869199231d4455892311422b1c33485e11a6a0c8449c8d009d8703c412b8cdb05e93ae685c86730cd234e43eb8d2c9d630c3c1838d350dae3402751c34101e1336e2b08cda9bb317cc2f2881891d711c44754d3b9a721f4c69d4daf83ea32ea699c56b193534563ee8d3a99b711ac23884731a4e4aa46944cc980be04bc043404f809e54d2656c5f10ac217946564cbd825204d463a830b1a3d32b6278844e83db07b465d4c95808e158c2b380bf289d07b62b0856703da06ba265c4cf1ae90ee62658d78876f0edc1dc95ee98db212c3e788188f771eec8ab4c5d88e210ea625c5b5199116463fd94bc89f7164427d4bbf883a54aa5c0c03b2a5123ae01c88ea96d702fcaa14b4b8c0a48da4f4c04513d1195e2dc8656902b212440a4b458ce256c2534c6012591024604894ce8adf16f42b74a6782c254c2530c66f13f929764249202887b19d421e4a5b870a312a52cc14b2725295e1c3892e94ab19c48af4a538096548a372c04b2bcd0af617782bc8193032437249758c2625d22d0c5510b412936ab98b4a9497170c8d04a478c3e501a513c5c12185287e25e9276943b16fca454a1b8b82478a21ec0450879284641091a90a0d283e0fa82ca940b181452c49ff8e361b9a4fdc1c5276a482a4f7c2c12a4927ae36d80b911d223c447988cf129a21d416b86f307fa0362266c667099e133439b881b0de927a633a934b048d27868548ff3054a398a4efc66f217127764a28949119e2da448f800304c1276e7d989d79f621ca47d549d58c26532a4e7c9cf13aa3f2414e8fde93ab0a6414a9052939f40347fe82a31f791e0e3388782818f094c00a8029018e4daa4e4c66f27a5271e9d7899d933a1cb43988fa4933b3dbc3948f6c910f0cdc89f888693333ecc7d1872b1f61265e3028b6a931f46742da913293170cfca31496b8e465632415c4250e46048c99b958d10564b6a49bc0e70a9e27a43ad93c302d9214e0c68852922b426484f87292141239e00d8023015600a40768993144a26cc4c489371445195e0c992488ca3) (ReplayFast.packedGroup 6 0x361c24c8ad0810f0b0c02580cd0bca17c443484f301120d5c0bc8213195e32ac6528c930cda09d401f8949129a4474431843908d6021c53b80d5029a02dc6344249819a17942f8886909e602241248c19186230fc10984cf02f1092639380cd10d206641dc8249059b35d43a78d808493033443483b9099e361c3a78da8833303342f285f110d213cc044835702f2084c6578cab033232943368274833304d442f833882f32b4c1318ae28113022414d8295066203342f885610bca05e464b82d7183e33ec9e184f319ea133c17d952082f3022414e829b04920d5c1668085071e0e740bc8ca91b32358c6ce82130d161d9c43341798bca17cc40c80cd0be221a42798199183230fc623821302f1066606685e50be221a427985f31032012c62281990fba36a20ccc249033232bc6528ca119621a2c36c84290cda09d43b391508333094c2b185670076084c0bc8dad1afe19b413a894d05b6218c017915b00ca323a0bcc249101219ac4df8b0d099e35f46b0868b0e5a1b643b3915281130b8c0bc80cd0be215842f2808916fa448443484f11a1e12341538c22811305e468982e3193200ec1ab8d17052603341bd85f10bca3434279866d099e09d44a4894d223a220c43187651a36084c1cb915b01b62b8c6838c71026a09a40cc8c23011232e2171c179193200ec1ab8d1706f6158467582a30542343c61193c31a1a19d413088ab10be344c13ac72d0db2133c378417982f20b8c1ab82cd010a0dec13a86430d26084c358803b0be6169c17a8313062221042028cfd19ee31bc398812b10da456a202c5a905260c4c2fa8311046e15942b382a3190a35bc8ad840510de29cc5b4804d04c219d46bb42f587461c0c1d783b519e20bd4679470387460a8c1d783b51ac635bc17ac3dd05e91ac635882a3054230ea358cc1f054e33da13ac1790bea0334171829306ae0b3404283310be6169c2d483130622210411b83c9052201a413a82fb0426101656f8ae908222b2a13accf3054230ba0bcc2cd010a09d4171829306ae05e41ce821304a615942b186850cbe553c2028c4705ba1ac2202c5630ace012c202468584d603c2126c8091b3905e6153839d042600ec06681791b3a0e3c18988691ad2323c6bf824d02f602dc02f915b08520d4a0bcc5e50be6206409a8213019a1a141898869042615841c781791aca3584404870282f3084c01d8561049a05ec0bc8d791902202405b805f22b626fc1a948698be215842f28b7d2242122c2784685866215846cc8d95071e1cb44048d63168a2c545378d770eb6153c5be427585c60d5c342869304ea0a9c6cc838f073a358c6ce824d0ece084c433cd9d0be6179440c8d950e5a1b64404866b0dde26fc8a842758d260b8c1ab85f30bca09d46218c3b04260e3c1ce8c2d188e09343b38c3f103220244df91488d63158488b8ae50ad630c213ac64305260b3404282530ac6159c13a42e385260b34042825306f6158c2b386b105c6190c3498ca9054e306413ac04b00d2305413a42e386f60b3404286b106ae0a4c12985650ac60b8c60c82a7195219ec32f884d85ba03c2171c253019a17d42f985f10ac6159c2d385a90bca012c034802f06260c4417182db108208dc65191170dea13cc5b98b1f081e2e22358c5610d62325c15182a11952306418993c318d2329405b812b0cea098445488630dea035216bc29505ad0d5e1ab8331019a100617d80f086af0b340428319071e0b3404282530dc621a41bd85a70b520c6c18a83c30802342464c8d0718e200ec10983dd06ae456a200c5f30bea0fc443384011099219e63e8d6f10ce0a74a1293ea8803084c2008c7b07ba0e945774401842600ec8ad887110c61154464840112ca0f7414e8d6290d315942b1868d0cf6197a426cc6919522134655486799462f4c63e484d82561cdc69746f59956133c65246b1807a00ec64b43b989920ee231cc8091b1d101e3398260859b0334166833106c30bdc078435791c21002178c22d047d0b5e14e8cf6855f22ec4468a5a84af0abc31c82d68113075c12b4087824e04ac056806518d102160448cef010e0e6c043808919de021413cc26301e1021613c808919de02140288d311012549469c427985e2022467780870bca17cc1ce881901e2098c69c838f1a42326c2b08c0104f2064c6d78ac085e30bc468f8087011233bc1c78d210be617d41fa839d0bca2064078826306c2348c1358085049e309c1ab8d2d16ba0a6c6808693063e30921b0c3dd179d0d5e61382f11a3e022467786a1054e336c1388b6085eb27dc4a1427985e2347c042808919de34c440480f10cd6021c1bd8561168a101c69388e316fa217c25e80e70dea29bc1998ad8810b021c0448cef010a07b613480f0810b15842b38085035e07b212bc14d270907b662a8c9b04261794043808919de17c42b0839d1a7205e46938b7d2242095c2b0808919de326c62a8213010e0e3c690839d1a7205e46938b7d097a44843b3817b049a00ec04282f11a3e0dec1278c27026a036c437886b111a0d841ee8d2304f207b465d427985e2347c62a8c27026a31d402f80b7109a26142a6816c83db158c2b3822d26ce08ea0bcc56b15fd02161788d1f18aa021c1bd808919de075c0f68c9b0076084c1c7839d1a4234e40bd81990ece2204442817910e2219c1b0915b07ba)))) (q (q (ReplayFast.packedGroup 6 0x4cea3c3c71d01061e1c47e44b7896e1b9a3a1c1c1258a10443d691770e8531669c682f2975b3dac7ce8b838e6e3e6a46ad16f1bf122560918d6687ef06448c441a59a062494a6d858b0b12471a0b5cc59079e05aa0cfd34f253208d20b5c0f1175a0fdc46a8c5917d22e0c5ff8bb5246628ac51481c50c0a31c460187ed07f248043d68b9b13024ecc71b8bdd18ea2a3c073823913ea2254051854d034a067c904816a98eb18149864bad87ee2e0cab28bac91ab2fa41fb8b8318ea189c1ed86170fde56f430b87ef1086204451488d489db17a42fb84ec98f721249554c75965e47fc6014c71881a300a637c53d1f81316662c83f7157631bc5da842123962e0a637d17f124a442453c8b2f24662e0a62ccabb07ee31545da83c9175931564f68c02975b0fe45cd4b8387fa30021fbcaff07ee2f2259ec71307aa26362028c8c87ef26341e783f6820f037c25a820f020e53a21fbc98d175a0f5459e8b2f2286575c20c95ab0c0a03dc0918bf32bae2a3c5ff853d18aa10640e2820b0c52173c3d994f70dee0c6c31883f7124a53ac4838b830b6d31565ff8c032a8e18c25e0c0e922b12cf65f48ecb16792eb64c683cf131a2fa45da8bad167b0f5459e4bad975a47446014bad8c0a1eb497583ef0b7e1bdc5ee8a5d297e2ffc37e8bf2954f144c0a0435189621c8c1a894f6931b2bfc5e4898d154e2aea59ed47318012a9e49683c917364d2459746c58a961b1254ec5250a090b7616e82f690a7063c429498d931a2a7455d8aa717912b263d98840954f2fa45da8aff1592082c302917f125223e48b78c01083218fc5538b3c971f037c8f74b3d8416106431f85b50b66168c5148a2b18061ef4415913324262fcc38c8bff186a354c61b8b3d0a4a570438e922d151e2f7403c854d0882127a553c1cb039e16cc2d1917f125245bc49289730f5a1f9c4108aa7167b0f4c5ab4aa78dee28ac51481bf0b8257040ef8a8f00f2020c08894d517ba2fcc55386fd06922ffa564c23f15fe2b244c5c98b01e12b26597917f125245bc0df85c124aa2d5c07b95c103be2a3c03c808317ba15347518170956316cc9174aab89ca0bea54ecaff153a263462a8bc107fe2e3a54ec98d153a2b241ff8aaa931b2fa462c8aff15622634aca8bac83c3210c0f0498d97923b2c4c68c03239e18bc597498da2fe249463f87ad0fea25cc4838617145228ac5ff8b2f0416106431f85a30b5216cc0e781cb1a7a46ec93184a917e62cf44c680f717ba2834221809b241d2ac6aca8ab098b32bfc55d8bb518ab45fc494916f2b862e6a59ec6fd279118be31791e4949f507452785872475293ea0e8b3d21e1217694785d710b91c762e18083149d10f638e843c988b285451e83fd135d310e0289536987b1f743ae4c3b95d62aa45cb8b9d172a52745cd486ba9422aa2358c86b0d622a62617cb9117420ff45754c2d8a564ef2613c69d1025308e20c871526e1307e2f583f4982b17240f8948897a72f541924b898fea0fd2156c2ad0d2651b25c3cb43064d142e21784310a1605025c2c36712412dce2178431028215249484b618b3e56d25a1c715028230f2502c52b14092c7e58f829d0536371258fcdbd054e3a3a58acb151d8e0a9c6e44b15853a0a6c6e84b119b7e3a3414f8e96961b524c7ba4af7a5324daa2c1c6150b052bbe02481ac8f131e243c986cf2a392ba6198813b025e39c23dec71f0f7a53da573cddd0532377a572c1bb0b822812571c53d25c2431256fcef51dee1ca47794add83822d2a56bc5fb0bd6205a569c61710312b462fc85eb05de515a565c05527e2191c13b4a07940e555c1ef8f5894ef0da43ba4a738c26567a507c54d09dd27de30b94d8937f17e42f580e50a86044c276804d02d526162988e4e92872e1c4a149658fde210c40b43f78ff60fda40dc66d1156206c37949498e561ccc7b7428385062b724a1c5cb0f66211c911492383a2107c94d48e38b4e1b7c8b648e18b8623e48b7928708ed23261cb9308903f1ca440f48ab8cda00fc21c48a98e524962453c8a7026604ec6e348a79bc604c4759488d9ed637a409a8e7e910719a415290b89103185c27848718b8e16da3fcc61324511e963d290c68fef1fdc3fc8c3726d121b61288253064d219e009927c8deb039c27844058dea10141fe886690d7065c0c88aba90cf101437a87fb28cd21560f78efc8deb10143fd86f515d51c0e29b94de8deb0fec57946b1832a2bfa265c20528b1101620287ef160911a633c86771c91101620287ef0ff651ea202c7ef17410ee6302936286af46d40fd43398d2e11a217ac0552a6d0b8e0e88111046d0b5e2b39580859b106494d42758772132c6c342499a3a33fc14b8c488333066439687391b1506666d087331b0d05e60fa80b08113123458e408781e2021c19880cd05f5021e1e98087011205e46548213159d05e61ab8089010e05e45678213195e32ac0cc86870cc609d49298854833315846578cab194a1a1c5be9121097a11ac92c417986621cdc7df40d5995636942b58d78810f0334434808906ae035404386f5042605e40cc8d790ac20b0456a856b073a36920ccc4cf0e5a35f20bccad704c62b9a043c357011203342f285f110d213cc0bc8087042632bc60c8cab0e5a066206ac249058603344348089010e1bd41dc8213059a158456a84cf086a) (q (ReplayFast.packedGroup 6 0x37c26dcc133027236e2736c1371cd939ce7498e73026e3b62620c037054a11cc62088829d2704c40948ea69cd73b2474981311cd53b2609481371d914a162988a8aa4ff06ec2e092549a7b180469e51eb877647aa62ec0690b9e55d201cc03918b949f68ca8b30a4f7012c13b52798396552269ac42f086234d21b8c01706e132b6249804d0daa32b49e28c5ea4ef1ac461d4a5389322c5c1e78a5289f357a427c52718fb2204a935c5b5298549960aa933e81d7030c17680ea940b16fc5025263898e1bc24e4c7ef12d1156e235855a84ff09fc45089c8a4b302bc891c0672245494e0259308a49317acaec4765a23a1d928d8c04b235212642ac80ad236252c291dc5c70b9644824b1c5e912c548de2f49284a45b1ac455452298bd64a9a8e2c1c5046d45768e2830d239520de36f8695106e1c92889c4e122b92a9e33d91128cb7196c2188c37154d488e0be81e50365471e2e783d890e3158443851a5816e04a48d241f7899e471a0f3c1f703ce16da3bac38f0ee9485e00e8015015d1fe689387f92241483e31495a8a27b48e411b43eb87d61dcc1bc4c73809631ca06dc05100b213ca06bc0d70006036a036c12500da44f2905c0ad0162173cabb406d80da0492818c8cf2061468634987e12341478e034804702b2478a553c42f154d48262358450a407011c0ab95b68003000414051b180ca46c28d4c499235147e65a68baaa3ef1b6c98588b4a3df07c49d442b780d20adc5d551a98e8e46a28f5c3bd0b6d478eadb80ad090a125c9eb4bab808e05645d540d3816e04b406951c7807e55ec21c51b182a202b28d4c68d0586485a069c46d0992199c06951a58cc6133cabc51a18f9a01ca068c0b7025203428cacc0908222eda41ec4250e2620f28c9c0472709462ea518b06a30b2bcc583840d15e145f65358ab501022a928bbcaf3081e2c1a8b1c4211771457e2078bce92131cdc3318ed091ff12ac37e851b0c4223fc484897b2ad614028acca71019e2caa8abc29b1f8545562a184b128ee46ea87bc34105b2104ca0690f6a2a7460c5cd4bd385b62f4c1955151869e039ca24514988224f32297c3330a5d35660cb8d5891fb1bf447e513fa27e29d40418a88a27f01fc03e8b50a26f087c5e350cda1fa433242ec52110b944560be937e90bb170c3d6885ca20b45bc5b1485d8dfa116442e463f8396081c31f50f788260b648748ca122f50b3610582cc9a2b0d0c68a4ec38a92308a54ec6fd15392e1e1448b86939b1bdc1a08ec28e37197c38d89cca1cf466c8df50cda6260fca862c4b11d1e49c24fdc23913f5266e28c899a8eaf211c3ab478380861e0a6a5c50b1a95430e69091f889a3037c26842e58ffe0b92611c1231845207e331881ea183185c2794a0f81ce283a62ec66718b913e639784f89dab19e476a4c4b8b52312a5bbc51d16ed34862178d2095970e545654883806e220a455c4cf115529de3fe8a768adf182c2b750b98cd24f424eac5c913a9403602995ba8e0f1c3438387110282197a7fed47f2add3f262f2955a98bf190c62f4fbfa8fe498a7dec46b27f11d5e28587569def16bc8c949cd8a16273249bc34f126d370e2df8dc29dab1d4c76a4e4d80f23932454c2532b111a1e34388a89db74c3cabe812f2bc93b1e3c084a49d874ce416c83671a460caa75cc34325b13ac620294329d2f10943fb47099c9a0012064c0c907e5067e0d381c9083e07bc0cf44d18a9e134225bc70905c212da747c6250f8252aa48cc4ab12310d5e0e2823913ea0d5a690c6490cb63482746c42f08622a9a3fbc7f7236139463ca86151092458a727c795109220425b6c8470f6638543ce878b16da2632084c109281538562e387990d861f8a6fcc1410c4a38526e8c5bf240937262a786f4915b0b6445649198a2e24624eac1a713a937161f6933507e536f61b891369b5f1e2c3cc8da09b5b354c6d0cc3729ed36663d9896a956310640918ab10a1936362e3879d2b31362e20c8d7b022e0474a1595989afb44dc61b4d758ac225d430990fd2ac535be0d081a7253127ce3da916d21fa27ca69dc5191a764cf26b1c4470b01358611c95d49a7b14aca6f4d3b96f218c269cc8430fde468a69ac50d028134ce22285809a630944129832485cf185c42182e69a5b1534a7e4d2981ce041425a82df21ed2cfe0898ab1167d140e2dd85170a05349e0a093668c3f187c9584d23821a4d9c7018269217d34865a1843125f2050268fc5f5046d14be2978081273d345e2d185b50fc5244636685cb1221345616c826905e50fbe3d683ee9a1f039c91a4d098d2e43fa683c6171ca1340619f93ec84c7098c16c95ae99fb03840749239253533ee109814299ef082c20c90e699eb048cacb4cf3883e45f2678c20b083218fa677c4590a2e241c8c54ceb8d5611ea456d46f25b10ea630583a9115a15ba66dd0d106e93326212883f269e050457b483f884a25ac09185b5046920f641f883d0b6a552a65ecf431eda0a7c6f14cbb89be139c2fe4cb985e6310c17b4caf803e070c9604ca185e6501417b4c9b880a53d224ac495112d30de3918141186d325e88a8a60977f1ecc5df4c8d879e2ee2642c1972699143e089850e967f044c59f471d8a421c72308c611289531f637b8c71a5d203c2085c10b00ed283620e8a0c85c7074417181111b1a55344af48fd8a36) (ReplayFast.packedGroup 6 0x1ff60c5819322a50d0693680f10dee0d049744673973e2d8c5dc44c397462d8c5de4283817a2dbc144828329522e7a141ccf30bf22dbc13480bd09860a0c1fc86730fd30f345a4467396de0fe450a8a19032245fc49289070c0a2584864859501062f0c6b982e3178e44dc5ba8bc4850702f467985f922fe24a48b788f9124a0f341418b410ce62e646b9944518762e54a4b8083149519ce5b78b910fda280450185250dfa55b438e8b9705c62e52261cc2f059f0fe41ff8bce851352b45d14269817a2aa41fc8aaf03be02f4554826387fe2b02100c3f9155d06ae37e85250441040e5e183fd17c502f607881032ac203c40819593020603c41318245017a1064527947f1a2a2bda05ec263048a06ac8bf8927127a249408183db01e20dec302861d1096339420c863f19ee0b646bd947f0fca3d8c8dd803104d23cfc14482cf040202f44724289917622f45b4845504c2100c33786731019098e08180f104c60d3c20c8cf10222293c31f8cf705b251fc0e787fd0656380c6438b4284c7040c10580f10c521064678958f19e604441a082d9285651fc2d481cf262e0cac5ea828904c643fc071815d195d06ae4c98991020603c426181ab048a21dc56187e915761e742e38d8a90ef564c07847e9898606ac865892512e60914560810307922ab44c9899107b603c43d687e71042437416c8af71af609a40918ab90dfa2afc1a182f28987040c0efd56101e106ae07881030356171c3ce83db21ba0b64a158c1d07d906ae5608abb219624944b98103079203c4ac98aad1326264408180f115861eb43f38821083227320d1c6571791040e07881df07921fa40818ba925c248b2081c7972466130c8c1818b020625045de410393da040c1e98b4682071e5c91984c32306068c0d589ed141246ecab28bb90fda18148bf892706be080c0c58215019a4a2421685c70c2a158449488f9124a25cc10b810315020d044b589831a762ecc62a857b1ae6327ca0585f910ee02ca62ad12705f525aea228e5317661c745d744c3840645fc49386b506be2494302861d12d631542ae959b0ade1fb44f688e5019a10cc2619235176131564b592f717791fa61e481df0f2e55943028abf0fd23f2431585b9220e2aea3f4c92512e64a9c9198ac28b1b4a7c5e241df81e2464c2e087e9079231545e78ba9245a1e742e395f517a2467c20481df07a62d220efc1bf142a28648bf892922de17044a095c10316077c54290c700f2020c2f58bc30aa2163262ad5f507fa393a4b5cc5517691fa68c983c919de2f345e787e90f6625ac5e3922d0f3a171c1e98525175245fc49389030c0a358c7298941178a062c37684ab282616023f4cba922fe24944b9860517a21fa43d689a124da2f1c37b812307a62ea46b18b49281653945424cef8792464c078860507fa302c5dd89ed181e1ecc212896b0c7e2fe42929199180233bc54a94e507a62d72677c3d302220d045dd8a4116ba33bca6f8be2a3334bdc5dd5193955e0ff45604fc98c5646627ded29f175d3a3660583fd1799393e5dd89ed181d34ee28d95de9a5b0acc8f14d21856a4682657cd3526e91ffe69a937684ff0a5c13f40d18066034225bc7ff096d31ce2e58d2c93bb19bc4ee42ab855631ca625c14523252c7e1629202962316bc6254a4f8cba34824f9c601149d1e262d389f28f0f21243c445c38b861e1a571c5631f9129367468a4c91c7159c65742e3883e0b8a43bc5ad11c5206e0eb8fbc8b2f1854727458f8c0234ea215cb1f162106f6267881a820714f48bf893110fe24a48b7892512e61704302861d066601f4571939f028602dc10981db037a163c2cb88e510421be437e8103085621da8ddc12302824a6263dc7ff259d26fe066931892df51740a1410f8962150c08791bb0412081c4df802e91c32384494414986aa2ffa072c6170a9e13448ec85fb12c61fc4072896f2472052463d52e1a3d2250296dc34526d946669ca9198a4a3494490052c981ce153c91452bb8aa20d2495d9450923706340c7891aa5830c2c191875aa5771544af651b98bd646e28cccab723322ad2958c23f1f213c36aeb8a969b5b3c34826856b20cd2a1e2dc8a869b431ecc6d0878d1b594aae2b58f68a20f18c429893ba993f441c64f85e71b1933be2e585610f3a02cc6778bd2a33331d43168a6b0a4a466455c52a98f3a499e2e387e2a45b2ea497b8bc89ac72ea45a48703178534ce3c6926699df06ac2e28d6299b71714699490199de2402614c41519b5305e60b8087185123362dd88cca317062c8c186b0a2170a6470e48f78ad2064c91648f5a71e3a22102c20515e515c647a88f7120e1ad42b885008ba3462c58145718ba215c24c1cbf124022ec2427c9832216213a43ec87d02851c8639093789a8316f40c981da909f14a442741e79a82079a1f1cc0f179e2cd41f18bba97a734c45e9802e971f2e3c27752a7955e4804556529b83fe2c9a0cac1951e494a466a48c29026e315a3b4cde31eda0a94797474996361da45a446418e9219045de4b25964a303a207c40f152d457e59a84111775103e2078a70964b457c59a4749964a1d2257bd34f15ed1d263a48b22a51f486c5405129a2520b3a54dc6fd15354a1e07b8ec89db335bc1174ec98a525512466c6071199103e2078a849d4f378c7b484711ed93a4e7d08f730276))) (q (ReplayFast.packedGroup 6 0x18a45ca8919172e1ab6309897501e21e2444b8eb8823b027cacb811d01ee33d420c87270b9e016c0e286290c0a1fa45d08c01147628fc5fc81970a4e22dc110877f0ef61bdc38086ff222222ec46380f105a20b641a18eb9010a0f3ca0082930d9e1ab419b90248fd351cc04f9597023a03dc67a84190b9e071431490cb190a24945cc85270a0a1bdc3f480f11d7233dc2f983d7280116863c081ab00b6027c2d08f0d17a1168604f85a12bae29f4388c3ff1529168602d809f0c0a2f3c54287e70472256c08883490ca2430c5d491df081214543d68bc30b7e25da0d5c7810356108c2d0870da8ea303a2d0c5a1173e1c1e1ff8c0a8b43027cacb80f719ea31d429e89252a8a2e641ff8bf88847016c16741ab8f02016c04f8605059e082cacb8cf51ac203dc5468a9703562a4a167d467179d09a630a81c523061e549448811085a17ec0f78ed880b7027c2d0870d013e1c1c2e68423038a18a43c082690c2a016c2bd86150ac21b348c18795017a2124167918718651c3604f85a10e0e108c1ed87e90f021c341fc8c2f1406250a386c60507f22e6c2dc87fc8e0f1e0459f8629013e07142118781107e1fa42e483db101a211c4c687b318ee385438687110e0e2db44718dbc901b181454385bf101920fe3c084230fd2326c41f4b638aa2430a59fc3f914012a1e1fc8b9494974a7c5cb49cd8a7a4a124c7c3fd15291f2684083df2075108e3e48422930b149c5fb496b8fba251a3e4c78124661f22211c4230c0a1e043f483f914fa2e7c5d18c6f171920fe3028a87101b0fe43fecba324a22e323f4c3cf013d1f261ed83f9185d1e061ea809e8ce7316417d4423813e33e4211410b805e1e0408545a187f2141e1ea8a00884709a404f81c5047218141ea895b07f22e345cf8ba324021eb420687ed13024ecc71b8b9508462e64253c1132bb9108e692852509564b7c5cb950917350b3e016842d251206d2134c09f07fa0fe41ea8ba0840341ac73282a11fe903960e280e483a31ca482b41a3a8f23bea072c22f1b36129a05ec7b52485027e13485c101ca02f4406809e81cb02f404f80e5048a253c2d040bd8346074404f80e5048a02f410085c122fe0fe4494916f16c62ea41678e5114950b3e0d8933107fe21245dd420183a2027c0728245017a0fe45578201158221248c5950f2b9d08061ff809e83470394122894f03a2027c10081a3059d0746211809f03a206442e080e5017a45fc1fc8927125245bc5b1867315022ea429e850707fe2eec3fa879525122b4c21982731761141e04f81d122fe039421185c1125245bc5b180f1017a0fe45d4824503624cc4ab0884a88470394122894f013e07440c8917f07f224a4542916f260e1fa20e8c09f01ca09145358ac3157e31d449281d112e64a9c6bd80f702463b2455c420181ca027c12281d1929e080204fc0bd013e326c3e4409f817a03941228423171a1f240e88a0d131e1ff407b919d0b661bdc53e8aa922fe24a48b795c1168224944838a01140620fc6648c391732560c283809f17291ff655481bf25e62e6a0e8c7c9017a0744554442381ca09144a787c9017a108c61747c9817a2e8c3e4896b083202f4072824514fa2aa48bf892517461f244b587fd173e24a48b78b8d2b822d0410581bf1402280c9a782310b464bcc5cd8af7068e20ac2f4936f26fe45143e989839be63dd409a8e88905733dc07847fd9af603dc0918ec917311f2605e8aa922fe24940728245129e1f245cf8aa9140230bc42487fd1df620540d847c994fa48746b3928717310a0e868837684c7099c32f40e58f920a0c07282630b8220368bf83f9125245bc5b18ba9239e292a131c0e50506203469c8262901b0a0c07286050d622aec2dc8201239e484c5608abf0efa43e47e447c996de039414185a188460b3a141c0e5017a0a0c10585a110562e622d0c0bd01ca0a0c9098b9f0f6644cc37b91cf17422aa48bf892b12b21f245cb89850d421bb429885a1171a10744938903124a241c302858f101a370c2558b7101ee2e6c5ca84d308ae4d5491785c708664d4c0b1849c8f9302f42d08b8d01ca1ecc14191330dee484c5cf841d2732082c20286290f922cfc5cc47c9955245fc49289070a4a20345cd85610b8e184c2fe84a91a8614045ca84570a9a394c21f87c8901b4bdc55445a196de0a0e05e8aa901ca07466178423101903960e889cd183a0fe48bf892922de17045b18ba91412282c0c88983050602f44248e51176a195c3bb80e50b423ef45d84c1d817a27340e8880d1305273614180bd15520fe45578ec313062b0c05e8aa903a22ab41fc8aaf0f5a0a0c55c8cf1037216d4728918b157615742dc88b721961ddc4929225235e2ad24c1c1d1130627342e0917f125245bc5b18a4b87fe2eea4e6c263130702f40e8898305062aa45d18b8d174217048bf87e70f5a467c492840902220d244b98c7d1041260e4b582010b8245fc1fc8929220a2ea24b5caa917462e344f68b9089871b34a1741d183a233c426141a383220fe430287b703460f349128b49243e2f0a0d1c7770f2a068a261c4c3050633cc2f585fb1092205a261c2cf017a30ba1a0c7d31e290a0e13485c1017a45fc494916f0506130c1a083f916c60ffc5d481df17750d06088917f124a25cc05e8b8d0f5a27b45c8841906822e84406cb8d1282) (q (ReplayFast.packedGroup 6 0x87c4e9423d805209144de8029028210b42178a3113761704986892922de36dc4d388ed136a172c11e849e91db006c016807f231237540dc8df9035d08f629f88ec836f1fd46e24029847a00a40db89b2805310b494481410c4a3334518802913a6282c5158b6d134b2b840a04029946226ec40181410c4a333400d802d0052008cafe805b134a270c4e085b924a233d44d54b6da5da291216cc2d901e12d8e21386411ecd0be617c80f0967f104c5c54a87837e4bba4b5c795182512de4b584b694bb3b8c4048ee091c301fca81853911c126e619889b913e5286624084910b6d1e7e42a8c1288d318543cf846908921a0a506c615281d27ee72e8297203512d606f84b5110127dea99906b21561cec85049f5959e2d041fc8b488e570744829905d0e56417a0e8c1d10e6a1cbc83241d183a241524f9cd0b0e661ce485249b98e621cec84d499b80f2087a4c6c163029a34d49b249778fce266a4a1d0971012424a490c54f0eb5238e3018236841f083c16f8b8891ab17049c1456f8d6a0d7cacd89b90add234e0418478912f14b435588d2907f10fc63948238f3a29ca285c1151a4d042608481410a8e142a085c65d021520469fa919106e5203633681f68ffb17cc2f6932123351fa6013801901da136a3d8c5c914f64e2c98495b88ba7174c8a446518b7a19423c8cdb51b0215ac6594781885e10b424e4769a1fa09bc01783f106de433239ec73d0b6611944af473da1de144c2fc913c8e1b046c09091c2817b172c05e47018c063f0208cc53b02311bfe3fd826f07e51ab62f9919b0d2e483a1b8c37126bd196e9d190708ca3480446a897c8c9319245eb83f9174d19261ff8b92859f1da41678ddd054e3cda2d0c1150282348a2cbc39b2931141e773829d1de512de28384b71fae455a2c6d4eb06560c9434c8bd500e6007c3d84507896e381c14a8e1c896f38d47eb8fce894f1dc49f04423803e0dd21fbcead10123aba17dcfe914350bde1b583c2802b00a400a4263853a377a00ac01d002a009413142cf8ed20a8c1508dea84e74e04490937e84d737c44048dec84d33e6c7a5829d1ed5098ea3f9314846f17040dd922726c1087e2e081bb29de4d82100c7911aa5042e0a08115021506ae1099318823b06ec1fb400985f60bdc135800882330ccc971410f925245bc493835f124a44240ff81930376496cac2959a8217192432d409fa75a1cf2048c4b704c5016e048809f0216016c08c9213148604743fa83d5109239445d18c03032e4bec5f8810f23b24c7c5f2411980b6042c0938119177e283208cc1ab03be016e048805b17a204645e48d3900b6027c1ea82ce8233016c0488bd12466016c5e78c850f022e42085c09f0122042c08c91cf1e190466085809100b648cc5e8410b813e024402d811921b6042a08cca8519f22f42087d59714ba1b34424830f2711042e04f811d147a0ffc28340b3832e4a7a048c0b303be0242059c091103a047420c947e8123016c50a881d023a02cc0878bc925121e548c18433031602445e18e53256a2f12048c05b142a207408e810f1792460c0c592890866027c0d381a1021602cc30289530a72249c494827311f22f140788091179a21241344091896216fc29c8a15143204641008b49012200bc16d820901c2032a048c465012108060408cea821f042c059809f038a016c8658925124e25cc1af810f0f022e440cb812326062f148de81fd0bbe08dc204841f10461eb45d4410f8166432c498887f124e0d7c49289730216049c02d8a15103a047404f81c50c0a2f0c29c81230f022e440cb8d55253e10cc5e2861721be53645e680cd021e08545a481fd0bbe0f3411b8ba902ef102469b410f824e02041998143019a27da085c0b300b6285440e811d013e18145e385270c62249c481810b17924a242199423178a54245e1928b01020f5c5a4410b8c0a02cc02d8bc70a4e18c449386b5124a25cc4838a15103a047404f85b90f022e440cb931b01e21ddc08583cf1752043c5e686cd068621249c492fb1789043e30285270c6224944b9805b142a207408e89a10bbe1f949828ad31789042e5e38bc3079e2ea44db8bcd01cb212440940b380b6285440e811d1432027c0e28605150a043c3c0823913ea0f5c94491830342069c4fd8d6114f635bc01791b50bf202cc5e3846527fe0392059c81d047207144fa83cf1ac217ec5d487ad142a28644fd8409230606848da81a7005e0f5c5a485610b9e05dc0858b6301660c7c182821f0f9608020bbc81d1786165c2df851f043e4c8a087c11d03be027c2e78781023a016c0e2860514322a145e48b910472256c0cb8d61175217ac2fa85fb040e0d5c0da939d02ee129c087858d178505de3d682070bf216e411c8a19178e05dc5e1954d178a4a744928651257625cc2049137104d05de94f93c1178a24948d3890712e626dc5e6411d8f021c342d087810356027c2e78605149e108cacb8cf501ee04746b786ff17f2149c11086310dee2494498890710fe1ab436681770e022fba356c09f19ea2fe42b0959701ee10641058a4f0b9e07143148be312321ab45f746ff884604741ff809f149e565c6b780f719ea173c3028b990a4e18c4110892512621bdc483887f0dfe1b340bb8b970e03033c09e807913e51bfe04f8cf517321584acb80f70832082c52785cf038a) (ReplayFast.packedGroup 6 0x255c2af834f80b6526a19cc24f0c52153c088834f2566333465c80e717161a040b6893709a2263404680a50586269c2b387f92242248430986df0672291249bc1110a9e0d3c073816d197208e495986811716093c3148937242e448405789a70c2601ac67284b3148b26cc438493781ce0d3c1b082db0222153c1a780e7256610fc49b83611716333412788d9863228022afcaf1160e2a6457588d915e513462a7824f003a009406f84d10abe05b43098a4497170144025816c948b0294890496780b6301a459c39b071e43ea2b6c8b30ad901c6038802e91331ed4383c8ed103113d60a48b9f160652a40a48b9f16061c1c0a48b9f160630343fa84f517721eb4602805b166607fc0e08e19082222648b788d72b862afc57b91a317fe16e49a1889289eb2c0c1e78abf180a016c27a9387166513d60a48b03079e1fd402d8b3309ea18543ca85c704e513d655f81bb16064bcc5ff4149960630341078b3309ea30140ff83c9177231fc20892dd02922afa27acc0b1606083c5998c0d12ce260427a92c507fa2e2c5dc4967981a302c3f3820f1666259c5c78bb8841f291458140f1841e03c237ac6f501e11fa63f480f08ed31da40784091812203c2512ca2501e12f065e080f099cb372407846738ce603c2555caab01e1005600a80f098ab31540784ccda59203c2505ca0b01e1332687b80f09973454407849c5938a03c2456c8ad01e132be75c80f099434c5c0784c9f9a0203c2646cd2901e127064e080f0990f343c07845a18b4203c263eccb901e131de65080f098e747f407842dd85ba03c2568cad101e131bea2280f0941f283c0784c59a68e03c249bc93701e126964d280f096d72dac0784c3ba5b203c261cd4ed01e130d69bd80f0986742fc0784c2ba90a03c2613d42b01e1307699c80f097af51340784a4d949a03c24afc95f01e12f4e64380f094ff29fc0784bbf985603c25d3d0e901e1099613280f085db0bb407842ef85de03c2074c0e901e10ba617480f085d70bac07842e185c203c216dc2db01e1038607080f0869f0d3c078434d869a03c21a1c34301e1099e13380f084db09b4078434b869603c206ec0dd01e1038e07180f085bf0b7c0784b938bee205a5c7cb0307fa2e2a073c0e701e1002600480f097172f341b1c36301e12bde5cf8af710862dce60583ff16052bde602884b1606293c3028c0d25a62f343fa8af717fe18545b6c79510312bde2dc8c8b1919293e5818b33148b016c6024a41aae200ba51cc39b073a1602518cac7206128ae43393a88ffb1b8c32f401b80361ff23b4c01b0ed1002600d80089453006c91e470d80361c3239ec01b0e791ab600d86ac8123006c0484a2580365562511c01b15ed282e00d8bd29413006c8aa4a038036483a500c01b22791c6e00d871a93cf006c74b49d38036439a1abc01b06ad270e00d90c4833f006c0cf49c1803633f24dec01b1b191e2600d87889377006c6ba42e380360b8a4dac01b184d1e1e00d87869367006c8b649238036248a166c01b05991fde00d87f68f77006c3dd49ab803650ea3c7c01b0f1d269e00d92389153006c4544861803621824d2c01b1ff9267e00d8ef68b23006c2c8499380363efa49fc01b127d232e00d88ca9313006ca1f46bb80361aea4afc01b1c05073600d81cc8d97006c365426f803609ba488c01b26d51c5e00d871691db006c8cd48e7803630d234ec01b0d39215600d91c28ec7006c3b1479f803646b23c0c01b22811bfe00d90fc8d67006c4af465f8036197a017c01b005d197600d86fe8ac719e4016455f80362e3a26dc1ad0362015caf5443188d61b52217d49517be2fd42908c04885b535ca888a9087cf35148e98c9c874b0bbc88b433d867a0f9c359433f862605a216ac01b017a1a72015c02b085e28f2015c33f14122804516824f0056006412a89af00b627440e082d5086228a40da85b9032e0e9426d8a4323961024216889289b726bc2dc805b19162742218c2d51402093c12a87950f3d0e9602d89d10382093c128825523063bb47738ee514520e0c1d285b911250b564d78a2d00b6274419f8a09140200ac00c825104aa06b48c5823f05aa3bb41d28ee6867f2804516824f0056006412a83cf135e06b402d833e885f28041ff89ae885b1ddc42a433f847e4caa179d44101e10b564d78a01005600640d6899107fe384c51e91831451090e19f80f08283136c078410b85e603c2016c5e926ad00a600d825325f9008e16a93f10ee6206200dc023028200a42a1865d003600b41214029885a042c9448a31137600a401181410c4a10c451c8a25136628ac298805b25be274c49386b5134a2914a838a0b199a35cc4c9951f1445090e2858d34821700a4085884b146228e45128a4513662904376805b13a6486c7d88a0b047b0f3c11f410b8216008a0ecce2f08e24132014cb73004728c44c481d9149e07642178a230a7208f403f80290036008c0558141048637a42a088e6885f05042168910847b00a44c941d98052264c4c481d91366062c2168193032228acaed8a0283b308f421789bd133e01f40ec916f125228c44dd85c10a7a18b2217c23d13ce01f4476423d80520504312801b0ac610bc011823d00f202ac2e586d30f02145451889bb0b8218b4494916f03b606e40df85b70f6e282a11ec23d0abe23b651889bb00b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf2c5ca80811681116e1a3951b124a2e645bb8aea886f0d1c5758b9d00b62c840ff8437173203f422d8b972972226c2c592ca88b72bac5ce805b068e10dc5cc8527024e090422d8b950a963e8a22dcaeb173a016c5908347086e2e648bc86f7024e1814a7c81c1171a3ac45d192d316d62e4221bc347024e2bac5ce805b048210dc5cb85411b1245845ca4437868e049c5758b9d00b6090429984370a8a3e8a21bcaeb068e2e74299871500b62c840ff8605172a254c492910908b610dc22b8595043203dc28984758bce2e4a21bcaeb068e2e7402d8605172a254c49488f90b7e14cc093824110061c9c7d983431f621d647ba86d90d42530423a843710ad116e5ce8aeb00b62c841a3860512a624a447c85bf0e2a13dc0ff812704821c9c5d08c2f21c60b641a18f631f662e8c4e58f75217a1b7446088cf1266230c38290d3066e116ca604349868e4b4c5c88409082649cc5c68b992a0e27c438a85150a7203dc8728b94868f2e74575805b1642326c5d191ff17220d245c684c317420d1c6878aa8868f0d1c53e8b9d15d6016c5908c9b17460d245c6860522fe49fc0dd892901ee45bc1e68b41046e298c03c91dd1729130e5ce8a7d005620542618ecb079e2e6c5ca927714950d2602d8b210056322c90d85b9174220545cd4347973a2bac02d823f164229f41a4802b19362e8c8ff8b9105b2343c5d08849068e31dc4094d0f99362e8c575805b1642486c685c3cf1719341e28c9230827f14e409f950296d70d0c20989c5195e0a2c5b58124970f2e1c37f434790920d1c4094d019086272267ec413265d33e6300956892130a7448444c39092130a466c3cf11992e1e3298b8699ef043496d4cef837e298a664c1472b9930361288c0c8ffb094c3fe44a78766129a62ec3d500552b8e12a876f0cbd270e31289c292030b0c8d848cd856631723c4c36319911e1e2d687888b8714842e14347868e1e1a28ec5f515c5140e28e84350a0604d4097890121e1140e281812b119933b61a18008983f17a460f4c8781d2321a081c10315f133ae14c8e0e970f193c3218347170d333616c810a995b01dc0174c8da27e45f24d5cd131012346a126c5f30be209344d54a8d9cce202473149bb95f20ffc5f1496787fe2c82453c967114e39a409c8eb2914f04ccaa94339914e3dac75d812f1bd1002e19c800b13762a346e54c8784ca1002543cf6b1ede131c7b449378672001454689371b950ce619c8a868e231c445364c7b9bbe378c14a8ddc9823016c5674c0d817e01bc0174ae984de0fd24ddc93715d2002a4d5cd971b2a17f249bcae91b711ff634687fc907f20fc49b89ab13752e3e5db805b15e12e2e548805b14d92dbe33c8cac92171c8c37a489ba212249444d890b253a161ca144b0f8f6636ba585d1c70fc52c2623580ae958b0a4c4a381f107b106ce00f80130ae6173c0d94ab197d22a3c299851d18212a9e00e8075140525de5838b0515f62c044bb8afc951b04cc0968dbe867304c419c4a879ce204ec73649fda49645c454349f382d62ff2284c6250a1127361eb81b093730ebc1d6832690c3218419549b7809247bc0f88cec931b029455943839e6a3dec1c18fa092cf3dac73f812b1d7510b64b88967085925c64b88a910a6a30124b8c5330a622a4a4b3c96712e252fc4c2c9cd17d925c64ad89851525259e6028beb297e256a490c7271241256e4ad8bf50a522a424adc53d0a4a2a3249bc78b1ca52486898852517cd23563898343065521861da832890bb1c4c430472b834200ba37ac7b32571130e1a484c28c57016c575450fa3262a6219ccae91ce204a474a42e3a0ce416439a906084132c045e583fd180d037e10482e300b6037c2a184b11562518206fc2e300b60824a30833901be0444171805b17ea082460487e709ea093c1058419020e575c5b7922f18f6280455e8bb70b461c9402c804b10ba1a3485d8bde81bf037c19c84f505c6016c604850f0412093c1fe83ff17962e7464681ed134e3ecc11c8cf08a1f1bdc37e850f17e90b8e19c82e30dee143c2e84571873606d2171c33909ea2c0417185370a4a2be48c08afc85c708245808603160e0ce427a824f05c62bc43d6926d130238dc31588d525be2be454c8b6715fd0b8e06f833909ea2c0458382090c0615c4850824f05c60f3457c8acf154e1aac84c45718a86153457e8af90c562494494890712e623e44db8af112b60f3454c871d159d082610484b592ce2c121abc66d13f9082630b80df01ce204c4b485f7246e572430491832241037e12780df002e015419c8357096a212c02c928900a2341c27a86f500b610bc1048abd18122f7c5fa8ac50326116437e826516b21c742b88777190d0d5e2e783568deb0ce442580df00b24a2425a8b0100b20144683833909ea2bf437a861704122be42e892df08b22de44b846f58dea2c3c2908b0a8deb14dc2928b08896b037c02c8a0e81bf0ce442580df0a9a185c127862901ce1bd425a89630be212cc4d382d515a5037e06f861701ce48dc3e9881889a3269c117420995fe016c5fe40df89a2037c082820905b65372268c3392242212c39584d08ff3119c522472b8f2a538491d86130d024fdc00f827907ae4dfa268c24f22420ce4425879529c2184c34089bd005e09dc0d083cd09a11b7e39589b90e6e27ca268c84b0f2a) (ReplayFast.packedGroup 6 0x313c1098ad914de01f454f41bd801a302c2b08b7d0b4a166c252854d05720f5c430419d85da21a2077c5a50b361534a0440d5848629ea027c3e5179d0036027839b001900d64048c46806700fc33684cf13d622aa006c04f073a003406a8033006a06740ae8ce0806b0354019800d006a355c0278da504f235fc2148cb1008601440778c47071e02142fa85f30ace0fd46b483e502f606f46478c0d1a360a6c5a441bd849602ec13e805f10b103be06a80331afe003401a80851aae36943368cb1008611ac1278c95191e09f445d911d087610e42638d8f093236741c282ab03ea10da06ac2ef001900ce01983e70be615842f28819037a3542019c00d006a0214028804f049e17cc2f280d504f220646bc866b101200cc077827521aa2514467827d03ee320213aca9506662d720fbc567192a303461881f71a19067612785670b4a166c0ce849e81ab19c40068035010a0144027824f0be6179413c8033103203542b588090db603bc13a8c9518d209f4460885f06ae1bbc2638737194e126465442758ace306454a812f18d2303464c81f785362d72077c5670b4a166c0ce849f02ba10da01ac03501e500ce006804f006a11ac12785f30be215842b385e505da09e4342881901de32540ce8a8f00664a340fb849904ea0f541554275810a16942d38275071b1a7c61242758e4e1d2c6d48901192107de2f985f10aca15842d2859b093a232c3738745156236420cec08f12bd03be2b085a50b36128c24f875300662a3c0ae81bd19b100ce5ab833317fd0036027846b04ea03bc0fb8c170d5e0e34357837b0ac2021c0198c9d1a8a295410988ef11e6221443a8b81033a003413c952700fa2b52357cc65010e355a0fbc0350ac203bc5f481f71afe4ff463241f781de15842cd85a504ea127c01a8be9071a0ba404281f702ce2a3c0678afe871b15842f285f31032318c0dec809180103be027846b071a03bc235804f0b36169413a849f0d5e0f9c1c685e506f617cc40c80d505d2202404281f70db602e40b381bd194a30c4109891f14de22f409484551902100c18583df1ad50e361c680d48d5f0cc4357808718c91abe1f3808701dd09d602780350be615842f288190f221abc491880918022fbc07785f30bca20642b08c01010e0f9c067827502ca2a52491cc63042632aa3c8c56115fe17cc2f2804f10320354235838d10122c121c6cd7f18ca00fc455866d099e021c4f583e705d20212077cc4d0ad63182027c7910dca013c07787910096093c2b38361071a024c406c2db005d1abe658821318c90e362d2859b0f2254e424e838d02c609121c6c6af0f2254e41c6804f01de20346278cd9199610dc670880909991e462cd85a509461abc0278790901b158464e8c5707ce355c1c5821315d91e463eb87dd0ac2319c3c88cb304262bfa3a9c7470d723092077c5610ace523c02780350b4a166c07784a3093e1d4c174808503ee059c12085f50be216a42ab81231dae42520fbc46b189e33646658c930172084c40640ef809e11ac2d2859b009654e415d849d05d209dc0b280850cc203bc1228c4f19b2332c64980b9042607da077c04b057617d417485f1009e093c2b38093005e032c183830f0be6179492988190aca169c2d4830b2376264c4208377078619046518d5f06fe30ba027c04f05de01442d2859b01de128c36993a081df0afc0774861848a336465f873719a50e166bf8da50cda26aa077c5a50b3654e424e8159006a014407680ef010a093c64a846b0bea159ca0282772aa2190c330838d129a27c45598923070a32c46bf8da5191e010c39b827d117636d488e843b10c22e7c0cb8b0290c31d2c4304385a80a0e341c2813d04820e2c64949f1a80a0e3402882770cc226ac1c28727027a0e2c655890118d10e1602894050ac2169c2cd9471079e2bdca7587371aca32ac06a8385173525362f985e51032158464e8d512b460f9c4a6438d8be6179440c85f50ac232a46ce8d77049a0e2c1c649ab9b4a1cdc4808c8e929b355c1c58ba492031b6c2fa85e504fa230442f86ef1356093414e910c806b17c42f2803509e523c602d80eba8d6301a01ac24f0ace16942cd8051144a00d404984a307aa219201ac2ed010a27c42a5854d097a11ac2b085670b4a166c122946501d633646658c931836128c3368035087223c44a68357101233843e78ce681d7091466584bd049e15842b3804b120206bc6698c930cce010c21c88e9119e292c0758c9519b2021413e8c6a949717c42f284f293e317c42f284ea9267183c3068b1291ab2a6c550489b87224fc2382c3af156518ae1d08efd0279130e147869e818f433c06389a6886f332c649856b19c1048623281210a190d7689180a8869316a42d2856719590d1e3a98400827b10dc424835d027a2e5c5d18b9d15d6016c5908ba124362e3430287e706920d1c5c8802b06860b6460e836106d6289414583cf064a2aa422dc0f724fd0d761a38b91080a1c4ca2394f708361ee416c8dc4868f2e74575805b164218149698c9b174504f65ce813d0c562c8209ecaeb08b604f407b8715068e546c49291090c0207fc1ae8b8d258a29e49268ba31722102416c88d486bb3ac45d192d3138a2e4209ec217068e546c498887f0a66049c5758241019e49fc5a5835d027a2aa40dc81c1031601e45c681fb0b9a)) (q (ReplayFast.packedGroup 6 0x41aa52acf271e521ca4790424d849a51ec5824a4b8c9e191c51fc8ed15a528ee3db941a8be348342f88d7094573ec47d587371ee927c632089eba30a016c5c78c09081a2f2a4e7cbf917de301c10e8be293572b0459a8bbb180e31fc607498f954a2c6c5af8b5918fe2d1a4aec2992001253666a8a730f3a27e24a2c3a10055248e0d88e531455244e1ca9490916b47d445a490b862a273a1f3d3ab1a0a1ca41f38f38921317048b949019d7a3b043948ebe897312e401748f3a51223be1e68a7a91b307bc892433f85fa0cfa465c3cb224917562ea87350e5e3fba2eacfe10e523f8a2e9d5070baa174a455c31b11b11cae54c805b157908161028203253508161028acc834f069c39546f18cda133c378887301ad224e33c8a64910b129c956487d8f3e210243acb310a622caa141c415050521ae09e8b9e90d330145498bf7121a2cca430c303159101c687d8a0100e2280a371c6e31e220e1c7e946e386fe0df47804411980e302c29e8b0500b62cd42088bf901fa21842088bf918162c14603805b166a45e437e8c0f0dee505c1e484048823301c582805b166a18142088be312a624a48b786e317760f3c560811d10a70f245d046e3980e2c14302841117c6254c492910900b62cd40ff92c5249a29e4607840912162f3a208cc07181614f4582805b166a07fc09382410c0a104456085cd10a6303c425950718ea3e8c5dd8927126214fc0e483cb06be21fc5f78b5d237a033c371818b287a050a430cadd1775214e2088ac1160a0f545d083f912262f3a208cc07181614f4582805b166a07fc0938a3b147e2b944bc8409124a249c884835f24b603dc07c80fb21d62fbc8de819110a6237420887b321b1104602d8b35181e47fc20141f9980e303c59a81bb160a07fc0fc8343164a10445dd886112f2249488492cb24b62fe407b87151855218629985390a4e2fbc5f18d8917f107e658292f1221224948bf8c06807311c433381f90071216617c804f06c120e64549278901f007c2b3817d280107de7ba8fb11f563d540fb8df2900307341e14791a46e25a23b5d18b10d51d4e4048f8e8e371c6c7ed83811fa11c6e1c4837d20dd1c463888e05070237ea388c37d071238f2371c3330339008e87080228b43093c129810a886f0e843b58378870b10dc1c2436990fa2572143c41b28fe1fec5c287bd0c4e0d8c41582d9183a0fcc1b485f524ea30dc34286e31d461684619832512be0a1c3d9823f0b9e01ca371c7fb1056090210dc711033a1fbc54091cb1522102469c8a8f0b7229b45c5819714e207fc0e0821b11264d143bb8ad3151506760ce871b079229f20cecb8b14e22a4453686050dc62a3c54b898715020674a8383ef152a1bdc40a842c8e370f3c5368b8b14e22a449a48a6a8dc72a4438d8a7d0dc629ac5c58a6d269229c2371ca91219624948848a9714da2e2c53892c50dc51c6e54885b90bfe2a5c1e48a8125d62e2c53846e3879e2a02357ca2925fe00ba31bc8470c6d19c65148d4a8c730eb41d7832e8b37203c40045718e2a048c288450ba2be303a278c29f1f6d131e3cf8838887710ec7fc82971c4510ee15282991c1110de21b9007052e390a21bc2a519d50f9e15282991c2d0e161c28fd8874b15ac5f4438d853e3cb21c2cfbb053e37f21abcc1116b10d267f68fc3053e381a01ac39d00690aae371810a84eb0c640854271931e2a12126c3fb07fe2bca0dec065005d067602d928f14e10526895840281df133c57d404f84860e7a01ac5f30bca19fca5d87d3102d003600682b903390036077839d071e0034027856116fa093c2fa85f30be217940a4854b29fe3394ad282ed010a0fd412688091b1e35a41f28a85027604cc01a8c95191d052600680ef073a0e3c340804f0ac22df412785f50be6159c0de84e505da039c512808507ea56940a4824d9aca361c1f28a85027604cc61f8c951911052631c873902922a4c09d8d7d169a00d20dec0ef073a06f402786af10123544077839d037a1abc0278809010e318a077c1bd001a0164340804f100615845be84bd0be215942f28a7b0f4e219415f80ef04e253fcad28275049a1df46d28c65188e367409a8737152509362fa85e5173e2bac1268737124509d64f98afe83ef018448441bd801a01642b085670ae1067600680590ac22df4340824f0bea159c1d281f705d221a4246819d06120c1c61294dd123906762fa819d061e53741a4419d8b4a169c1c641998d1247da027c04f001a15845be86810be60e74a5d87d312d1013e00680590ac22df42fa85f3037a122c432838f15a606740fb808507ea06640278d3e833315840068b7d037a0164340886507360e3c2fa85f315a606741fa827501ce122c127856503321a345a1800d00b221942458681049e15942b38c0b07aa1c6c4ad8245199d066661281990d72302a13ac00d033a021424581f70ac24f0c02c824f0ace09d4285816c84eb09d464e8c572522084c5374275810e013c62d41bd801a1a042b08b7d049e17cc2b28ad3037a12340fb82751686533213ac00d0ac22df42f98ad3037a12340fb8c0b04ea35346c187391b2909d6006848d181607dc13a87370e76361a13acd490e6a35420fbc56116fa17c42f282ef09e106f600686810ac22df42f885a50bca166c13884a529fe15340de8a7b27ee0f541228c931836) (q (ReplayFast.packedGroup 6 0x3dd47b186630db622d41548f5481db0d0c4b587590e1e1c9c015870b136a259463b836100a209dc323866115da27041ed8d170dee326c09e88f10d8a03b416682f702f20f6217bc361079e104c11f8325037a07da076c34312d61d64387802b0e1626d44b28c7706c2014413b864715da270468b80ed0f6e104c17b40ed8e4e0d0c4b5875900561c3c38589b512ca31dc1b0805104ee19843b08aed07b61b14478864713821c5437b8c9b027a0f6458587a901da10640bcc17912b51b1683490290d8a41b2478d03d215242b4362c93510122ce20bcc29d054e408470e838b03e23c2a076c3d915da0834012801f06860d8409e832507e603dc0a581250fca03b48a188f10d8a05e457e819d1376284456d894d181d270618f8c1d08470ebc2118290916b1a2414e88b492d70d0c01586cf0d6e31f4426894b85b2252a4b2c2d915d9256e2248b1a929b0204546494b936a2bb24a2d01b08e2402a40bd1191e291fe618a810a8fe30e241c38f2a8f473fdc1c58f068f1f106416c8b8710551c8657d805b17d5194e0e3913888d3411c71384712085103e7568ee10252398a1a7c2e3212e1cdc84e42d591da25a213fcbdf00b62be211dc05b17e906be105841907e506960e1802e827f118c39040ab9a0201b60d781a5027e02ac17c80e901c2039c0858617097a200c16a8ad322f617cc2f687f1068613d41a7827f1446103c11d918315ee1f2c5bb806d08d20f3c0e685b71a122b7c31c876b1dfa2baa234c37313b908ee16a80ab0742103c17c80e7027e09fc07481a5069e288c3298ad30fe217b42f981af01c22bdc3e583d5079201b41ae837913e208ec0c2800f198d103e08582f901ce04fc16a827f01d206943298ad30bda17cc0d794e70f96482c20783d5079232344f88de6881f09fc0d280ab05aa04fc2078efd140e2e42207c2f901d20b5456985ed0be6042ca73865301ce0d0c0d7827f015604fc27a81a5069e288c3e5920b15ee1f743f8917b01c20dcc1d783cf039a270c64686831bc2139420789f484ff02ac16a81a5027e0be4073827f048111265678b5f07de2d1a1a7c255128909fe56987f122f6039c1228c5d138243ec1e783d506e508ee11d864104fe3e2a16ac7d3035d074e0e98eff06fe3f420e9c3871e1d06be4e481a5027e02ac17c80e7097a200c0e981af08d20f3c4f541af9e2e3f7481781af2111074e1228448834b042c12181a513920be408580ab027e074c1a184f50c2e205c3f9881315ae03a407080e7097a200c185830d060a11a45bf87a308c609143fc87d70f1e0d3c52a41d3834a204c30b88170fe617b42f98ad701560be407480e101ce042c25e880303a60d0c121830b060a156423487a304560b543fccd1900551e8e117957f039e269c910948313c911a612084499ec63bec79f81af1f61074e0d289c901560be4073810b097a074c4ad834309e9074e401903b1fca427c0d78f1a834b074c0d2813f01560be4073810b0f2e0e84569841f07aa1fc41228b6b06f1074e30b813f034a25949f441a58daa04fc05582f901ce074c30b8965048213d42248a7d17222c845d181a51739074e09f80ab05f2039c5308469048a00ac3e983cf03a63bf2234ca61089300ac99587d3075a074e5258372836b252c20141af992e295a09fc9570fa62942055c2f912d602ac0158a2501d206d43ca846915a502ae36a879707aa2b4c3f784f50fe6255c055896b02160cc417c80e901ce033412281af0f46112421f84e503a628949418255150a0f4c07b813e83a718a401081cf0ff2274a055c96b05f203a407384bd100609040558a25129a2b4c4ab8a4b0bda1fcc3f7846907aa06bc3d1844913a6119c52281d327c22772234c7f30bda06d44fc85c908d2071c3fc88ec929b0be44b580e90f2e1e540da46538486042a055c2f912d602ac32984e518ba1e8e074894d035d02ae01082f901ce25ac07481f10f4606bc72980aa8dab0d0c085465382160d0c12886530c96095401082f901ce0904070810b146a2a14092830b0486539c187947f140e278c36a83e6950b28b4542853712b614f48758a88950b00ac1bd82511f3a3d7479a8ebb1bd22a147a5427f9bce3d1c7ad8f3304fe3ada542c03729a525ae680896a94c32bac02d8b9c827f32348f88bcb150a016c09f8af492d705fc0c08b89003e0be4073810b097a200c1218a61048227741e7922112d62ac45bbc7d722c925ae0bf81811712281c1e48b9112d606c2558c34309ea0c3418283e7079227d24eec4270c823d6c7998f8b13ba3dda530cab116d52776530837d13b92dae93c830b269d1e8e3d181ae90fb4f0cace93b080031a245b488b1000245d2363cd2107920ed41d78c1d15d91aee36386bb10f92d2620e8a008c1311ac3044b2582b24f3c2004591883651fc2c84b139796514c5e2440f8e120e1420783df0a762f0a1a7c24103ea0d3c57589f5070e0d2257bc7df24e12bb61268c2e87c7211c42483e295bb0f4c09e4ad9980e2a5429c8be295ab0d0c2004ab183de0912550c34326592a7e29a8533180913fe5bc8c2c837b011c05f81bc89f313e446f427d89fe09f254dc2bf24f52a5e18d831904692a2e39c8f7494cb299485590a90e5a418a4fec5ff0b7227f206fc23f01be09123b1c5ab0ec529be80484cf20291d8e34b876294cb42c483487290e6e) (ReplayFast.packedGroup 6 0x3a343f780e715a6283c7008777086615b44f94101980a13d4865943517fe34e460540ff93ca301408185bf09ea08ec30e8a35160628cc51b8b332a1a24944949109120e45bc4f184211772070453c9255179a1c8c5fb845901fe350c08085d7095a16643d487af0f5648444218c0b13d60f546d08abf0cc2246c50d442189ea108458191cb18160f244f5c3ff10d5278e5818c05020616fc27a823b16665434492910913c62ee427a8417282e1fbc74649e5980a040c2df84f504762ccc37b8b03180a5434492910913c62ee427a86f7082e2f3458194170fde0ff460549e3960607fc27a8a79249a2f3420486f4905320a44be49dd8216055c17c49d9868650524eac3430eb6274e18d83609393094412789c5928e0b2c08449c1859e04221c6d3ab054a0e32036c96900da0bac4b149bfa90604220adc5cb02b526ee38786b70eb500362b0800d2241263e65b838919c525e64bc8f3d07163b924bcc389070e3be213fc84904fd257e583805b18112556051810285eb04241ec82f51e7e0df41c38f851df606041d78aef29050bd61ec810905ea3bec1c5837f1f6a3e143eb9253075e3eac6f9829f1ea90bd61ec87b703620e7c17a92668c5b1284081446588ca25522cac0a70205162e28f95e0843307fc302939b0432162c2ca93010c5921de2e2809b24c1206e38987fb2866106c16c8877103637124adc53b11e312c495b810290ef1ef420d841711591e2616c87fb0836307467b83f3030e19744af878890370d3413c810a8aa723ec8f9423ba466154c1ed823b0b870f54576423b90362e3c6cc823b2466083c2a983db0e5606fc22d872b0206170c084481ba466154c1ed83c915d91e26132958a847708ec57e4749810204222a9c8770aa518de0f684008aa72f2c02d887715e5116e1e98aec8893090c084442f87960422216c3d302110d5e1eb810884ff55940764103944210bc5d7827f06ae040a13fc42f175e09fc5948af902062cf45f2842d088f0f54076442f879e040a216d21b10922f8a081cab515f209fc5948103085a2f0c5ef91e523fe10248e58be4885b2ad45ef85c104fe2ca457c8605085a2f949758baf07924d245ca442da3a2040e55a810317c62be413f8b2907fe2e542168be524360d8c5d7442d95f22f7c13f8b2917c60ffc5ca91e50812288490a86f51b422f8437b872317b646cc5448ea318e62f4c4df8bd886af10b4884827f15f22ca4962835717c910b64928be117be09fc57c8b290c0a432c63a863117ba2a2421794970ac20f5430989d5085a31bc5f1442d972a2be490d83fb17ca2f0c2028a0886af09fc57c8b2903824b0c20491cb17c60f54a34433d848610020edc3cd02110476355853b2981042608e8aa5159e0d5c58d81ff16b227940848b3d16b6076c4929109067a472c204842129490cf65ae8acf023a256a0edd0cb19f231d450e8b5716a629d45b38b508213047455281db079e2d7c08e8aa5159e0d5c58d81ff16b227945a3844918f2486c64585d30dee4b745ae85bf16ae2054944918316a22d6c223843f0342042449041db86ae2c6c5ac8acf16be047455289e5079e2d1c224921b0ba64bb437b8b5d137610b208ecacf16b20d5c58d91e5081204745a981db067a472c3d98b5d10764f6a19ecb1b24fe03dc8f281d703fe263c3a4833d07922d0219ec5c103220ffc9828b5d0f1229d208ec1db03ae2b3c1ab8b1b16b2181419e8b5b22fe479493f8929081203dc8b790eb16a214dc22d91cb131e0f245a08191023a54f410f89c114e9116e0ed833d16b62d645678357163649fc07b90eb16a214dc25881d7047e116c2a18a751036212c1a888f088b7475c4ec433d83b60d5c58d8acf16b24a5493f41db96b22d540ed852516b64f641ab8b1b159e18140ff852714ea116c1ab81d7047e32e20edcb5906ae2c6c567860503fe2d542938a7503ae08fc0dd8ae512f210244928929221245bc92d80f7067a2d442a9834303b62d4c10e86f70c6e31e44e2874883b7153c99481da8aa72d5419e8b51159e0d5c58d8b5912f224a48b7892706be18140ff852714ea075c11f81bb16b6154c5a981db13824f9cacd818b03222d5cace8b40938301e41ab8b1b159e2d644bc89252212496c07b81d7047e0334751816883b71704302928b1a82076c2198b57031633522a9c979124a442492d80f7124e0d7c30281ff16aa149c53a84bd1392154c0668ea302dd0cf61ab8b1b159e2d644bc89252212496c07b892922de249c1af860503fe149c53a81d7047e06ec2e0833d16b627042a68b531d462724066945e939307fc9f3959b2632062c5ab918316b927061ab81d7047e29d458d8acf16b225e4492910924b603dc0dd8ea314ea18148a58170867b11ac39383430aa21b347cd833d1ed5149e0dd852726a24b2a4ddc81516ad256e4ad8aa492d70b6417c495b87fe0f545a0494b85b235cc20985f70bf20fca478d3dd159d22d67b992ab1dd51fc6a928e331012386c14e8e5a8f47011c025840083bb10940ee88408e171dcc3b6862a8d8b0f4c64d44c395fa14a4581446788ce130a17bc0ed10922bb2166c0ed10920d0c16640ed92d603b2166c965021503b607683430056042c3ac870f0e16252a0bcc7f10f4503b61a1802b12d61d64387870b136a03b41eb82670e4e0d0c4b2802b15da1e3c11f8fab1f62)))) (q (q (ReplayFast.packedGroup 6 0x304c44d897880432014026802101620d741a580ae86bb090c33940b18af602c2010c805009a124401085e50c2a51f43f4806306b900862488063100a0134010913b28fa1e8440c85f307a60d763e5835d0af73a8c057447f8baa0a648078729202100868df847f0af615842488063100a01343f48021011e2774129897080431fcc026802113091fa605282c50ce5008601087e9058a491a4c3d115293126164d9835c92e30b6c42a4805809a1a047dc8b7d0b2e2a6a0cdc04303351ea66f1888d026e39e2239ce2108da11cc70f446fa06a40cc2378e2289431284081880512e21ea4715497188da11cc7144805894225c40814227900a38c2111c223044d25c68298e2d08de412a4a5d57f0e55239e19f89c4895b12b46f34471a13211c48454853a152398c2389090844f089411386b28e3316a468f45cd8b9a1f747f245cd852e1f7480945338d560422285c24f04a602aa25fc3010606439225acafb0a662c0222ec5290a6a2f9a208c103292e14b45f541f9894211720b5c1f9033a2c1425a8b3503fe301c0b58c0f147a10445fc84bf177626ac2858c8b25ba174c2df8c010a32173408144bf960a301c25a8b35079212fc5d04411960a07e40ce816b181e301c25a8b350c0a4b4c5e781150822040ca0586f707de252c5dd4411960a05ac6078c07096a2cd42df8c8b1776214c58284b5166a05ac6078c070b7e322c25f8bba83f305ac6078c07096a2cd4093841103f22b041e78bbb0a16174c9398ad90a662fe46c48bee8b9b2d9c5f7416b960a05ac5d084b5166a301c9a48ac10e32173459e84110f133a8c0ce471982d6106c57645cd960a301c0b58ba1096a2cd438c8bbb26922b0447385cd080a18143138a3d167a2b2460584110dee1c8c0ce8bf90a4a086431880f7124a442453c8789179d239e5828c070e322eec25a8b350c0a040c2df9205124a442453c8bcf03fe493420481c124aa03dc0b58ba126922b043138a3d167a173c208819d1d461e2660e82d90f1216323dec07902d11c665828c0702d62e8425a8b35097f4d241e78ac082d712fc58284b5166a07040b58c07147a0f5456091e50812102c5e786f50f7a368438c88e712824bcc0c58cdb180105ae0818971097e12f45828c070c0a16fc9028925221212d459a8a3d038229e45e78da107aa25d456092f302d525c65828c07020618142df9205124a442425a8b3503fe0f245dd8a79249a2f3c20486f50dee1c8c4e74945924a25ccad3492187023f1a48dc84d02151ff64328758881b173408143ab9796302420683aa8ed31a140854753a8fe1da230cd3111be511967ba8fa30e763eaa057c40101ce042c061926502b202bc07f861908ca1c2e7ce8f9f0e5a3daa30cc0af01fe100407381590216030c93284651f3a3cd47b587371f360c547a5829505920422232c10b0802030c073926502b202bc07f83e308ca3dbc39d87dd1f49119639a87390fba3db21f1cfa315163ec2057c3e307aa100407381590216030c93280e30b421b3c3669565015e019c0358c3d003e1adc36180c300c60aac3fe88a71366239c522856514ee18649d2846504221c2c25d43e38802039c0ac810b0186499407185a10ec21d6c15588a705b21c3c18c88e70792211c4f883e30ea63e2a453c9a7152d20fe72b846f2119201e4ca81028bff17fc9274805a0be11c482741d983b241723d7cdd31da611c476e47ab928a38723d4d04908e2414a3d2c07f01061c5e0ce83450211128e25181028a3724845f5851b17e919863958aa28a97152c0814657905a212a030c66300c23b422cbc39d0b2d18be43583331681188e6f28de123e237ac6f88ded0db61cdc0da42578176095a30fc16f114e0672308c7b30c81175e564884a82d305a42eb433f867e0c4c2ebcedb033916660e284c08adf0f54166456d934e13021d9c3b3074113162a88102898349e452044bf87922eea203c389080d12b675b81291cf911762388102884302141ef8d6c87d30fa40814095812a040a138c45d0205086e20c8c1c833b06741388a6d1522086c5358b8b0c5e29c2138ca6d04e229b45488987043629ac5c58a710842062c0c98191151e29f48f284090b8e368461387a4884329b454a842107fe0d8c53e442194da086c5358a9112822a0210dc3cf04360f5453e428792e226145f541b5870219ac40481b50ddd08ee07f8a9284030c6c187958a83c30954129947f140e26a207fc4f501fe210c07f820f02032ccc27a87ef2346472c0808bfe81ff293c0f080ff07aa2afa080cb0309ea30140ff840925ba458a07fc23b09ea04045ff8c0b16060ffc43582010ff607fc0dd81d70c46085c07f8bed0c1a1e74602823f202e479493f8925124e24a420480f722de2b2414388051012335c30f88e517ee12a46b883d30206298c084428787fe21ac07f8bed0c1a28d427a8cdf1f5e201c308861f097e13042628bf71f423e5c74383d30e2e057c8068b250d022702080cb0303fe188c60580ff17da16f40808c05124e195c402856e84773a3458141e196e621aa07fc4bd160603fc0f089f281ff08ec07f84f50c4e28d441f41e184762c0c1078b3301fe153460284f50b72078460583ff10d6039c1e48bb903823a8c92a828728b507866028b0309ea08ec3fd8ad30c2e1ddc45b819703c221aa11dcb0301fe153460284bd09ea) (ReplayFast.packedGroup 6 0x123e24781028137026c0814485890a040a240c481020511f623e810289131b4408144878d9a040a052c0a50205120e360810288ff1ae40814445888a040a220c441020511c635e810288c3121c081445f8936040a22ec6c90205104624181028763124c08143958932040a1b7c48902050dae24b810286931244081408f811e040a049c0930205027604e810284fb1714081427388c2040a10ec45f020508662e5810283ab142c4e140098b4200220d5c46329f50406080884309e9046e2388e54820f0d244fd82a5221503fe7d88f751ec609f4762409182d60ffc5768b9d020e21aa037d42d0e9e0b3a00ac60506d6041c0d5816b04e607fc07f84f500de046c37b87150e1e0e541b78219095614642c7821d03aa25fc31880f7020649b449285c50aa2290c8848907148e02445b887e505b2102422b83f3002a328443b820d131a1b34763436f98e601ba08dc06f020e06ac13980ff03fe05ac1b5860502360e541b7840923ca272c0488a43158644244928631278214640818b6704310dbe1b581ab02d609cc08380ff02360e5403784f50686181463982190a3253c40ff84ab0a324af407b8c70819317dc2fc80c8823701bc08381ab04e603fc27a834303fe05ac1b586052966045408185bf2a1a24948848091081231c2048c9cb249a2ef2037c107035609cc07f84f503fe05ac1b58605033a01bc20489cb24e62ef41ca924d0e2a442449286312a36254c28a88f117e101be0ce8107035609cc07f84f506860dac1d886f701220b646578361065601bc9f74091833a0ec437b947f09ea0d0c16c8c1d195e4df4195811b00de18942b085c7137a0b349c58a29030a0dbc07a809128010ec6a3f84f5068605ac48683950e2a0ffc2e3886b05b21e74613832b0e1a431a1cacbfb24362eca07fc41b242a03fc37a86f70e4621a2139c107166648540838b3306860dac0b681ab02d62cdc2e382d904e619842e09341233e2c84204879d183a309c8638395021509ce0d5816b07aa259a0d5c1071a7209fc27a4107820e02be30a80ae820f06ac08381ff0b8e0dac302816b04e60f543ce83b1177a2ab44e58409184e431c0c58ffe876307fc8b58ac323ca1024613889f218d09ce0b581ab020e07fc1b583ff034d08665f8921b1761069e5c6916b1745041e2e387fb083634e43d9947f159205ac58786f707620ffc41d816b08361fec3138605173217742928219033a03dc0838411172d041ea3f85610c26041c8808273034e194c6504411a632033461c43b1883651fc58785c71b4225d420d87fb05b22f5c00a868505f2431c61a90b683570dac0b689d1082205ac22e87b3076220ec5908b2d1b4225d41ea834b0cc206ac4a0445d882205ac393838310962c841ea879d047e11467da88091f61104694491830f2a10cc0c58957069621d40128cf9124e49a40668c3322b10ec669c838286d7104ca3f841102d60d8c16c8c1d26fa0dac2e383cf047e4dfc58783b1271645149b782cd2b1630cc4258243033a37cc1ff810900fa2aa21d8c3630b8e104c16c937d183a0dac1e7937f047e1edc5df85610762264c1459123079a1f4ca9289be87630d8c16c8413183a0dac1e785c726fa4dfc3cc823f177e15841d8841328fe1bfc14687b7079a1efc08482770fa64964a414411882630741b58363079e460c2e3879509b50ede2d2940287070ffc0b5437587f229821aec6d302050d2e3908b2a850f09fc0b5416d971e2c8a050c0a1033904de61c819c8263293c27a8843180a302c301823b0f662c0c746812d8ff6177441d8bf6818b03146e0812d1b99031609881371cdd02f67668e9d02523902058c3030e79009612780590d0200345be91271f7200943ca87070b2e1e542e280b1130e02f2058c5ed103102be3ca90e0811302247b8400b8016029e0b6819c81473d941c08f72811337bc09a8e84804b2df41aa80590d023ee41eb87b08043013401080250d022df48938fb906aa029c3d84025809a0094370867d230644ea012cdd9004207ac010804d004a0d5422780a7014619cc24880930112018c9d88a190686042403182870f6e50040fa8b7a804b00ac01093b1009a01e48bd80c5004a02c40518093014e0674339933f005e042417c856703860d2c40c85e314323ee4051807905b2191c0ce834305fe0c0425f82870f6e4714057837304820e0a1a5c7ef06860c0c17e84bf09ea1174057847f1fbe0e2484b40b1804202c458e40c58042123404480b18c2a3052012c34b009a19cc01282431e09009601081f10902013401280210afe44ec32380c510d602c477e40c5833a009403c82db05f24e3c062850d08ba02bc37180b186ee0dd41d687f5134902be5758b9717324b345308b2080434ec40268805004202bc89d947d089e022432186450cfa06c4058834b0fd255421a5c2db13b902c6058834b24ca0584200434b805602947518401028a25e409e886b07b21b7c0e687b7108617c439240b1833a4cfc1228979027a2bac14380b0815f0084057834b06ba03743ca86150ac200ac0268813103217b489683d9092212043db91eb076e28ec400435d900a0d2c7518400869702bc010924710ce460a057c805009a02bc1ae40b1a3f62e5a057c615004220149d8804d014a0d2c22891e718aa2c943238a0d21c205543f780af09ea10445d640af827a)) (q (ReplayFast.packedGroup 6 0x2f2c02d8b270c0a022c10f87a505ed0ee6045819117222f2c02d8b2709fa181411bc079046d0bde5e5805b164e181404585c103ae266c17b40fb8116062c0c8959d172103e60458bcb15e6016c59381bb077200465e58af30116016c593927f00220404262849701fa2f1a008c51517962bcc045805b164e49fc07b917f124e240c30285c114261c3439e810f0bca03f407d80f9178e09c424c8513178a12a41d380cf031a063c008473d8e1a022c5e58af300b62c9c8f284090c0a124c2488bc5178e472c0b583ff26322e4427e821313351c360458bcb15e6016c59391e513e206ec4b083c917211b8e27a8123231d1b4e026844e8da304542cc46078222181c21292408d9b01a4056408b9796022c55745e58dee1c8c4868bc6874f2bcc102930481170f3c0458ba915e6016c59381c107aa2e442f28bd12436322c1d3816b0b7e2f1430892ed13e5184621f92888bcb18140458b3d080a1ecc08085dd18ea2f1c49287232212209456445bda24616dc05684808b3309c424885108a3f326c08044fd81162abc2de8bcb0b822f243ce84fd178e2bcc8bf805b124e08fc3c48115120605a40b882f7019a039c28a854903162f140809183223605ac21984d78dda135a27ec08b155e2f2c2e08a150b8e1e7428f8bc5253a249c48184fd17a234e40b5859908661514376885d020116663ce85c70b02062c2cc808b155e2f2c4a08af289fb2f2c0458aaf0b82147c5e2879d0b8e179421995eb0b0205ac0c584fd02020d0c17b8af28bcb2f2c0458aaf0b82147c5e2929d125223e449285190bca1844ab687e50fce46fc0b546118dee1bf40808789090e13143ad45e588b2179228fc08b155e2f2c2e08823086610fc28f84590bca23e449492188bcb11dc041842c8b7b2bcc3c4808b155e064c2de82f7955e2f2c02d82f7164e08fc06685e524fd16661e48ba888f713143164383898a040217bc05b21e62c9a045caf31796016c5938383079e2f2c02d8b270c0a022c28a8631124a4424961840913e2472c2e1408b9796016c593860505ee022c3c480a7019a039c5e2847b178e2c4c318892522120f3c96189f1081216648e58101263205aa23dc5cf08f6249488492c308120f3c4f8872323ae17dc5644599967a09fc4f883c715d911ee6168cf904e20404243810288f31c54080438383821b3217bc08b0f122f2c07b811502222c9c17b83cf175207045798b4b0a2a2c4c073817285ef044459380f703de2f2c1e783d517522bb40e0918315e649542dc8bc882a309c49524097822205c2045c3d5014204242e6808b0d560bdc080408b80f217341c18515179616fc3688bc5185a24a447c85cf0116025c50a816302a2166459391f32a5a11e423d8bc708ae10d43128af3179228142b081eb079e18442db46d18706028408485cd00f2153c2a18bcb02022f1c50e86ab0aa51b361e78ba88d7b039c44043838da2028408485cd00f22bcc1c1814d02aa2f2c36685bf11f654321c1c6d107aa2e445798bcb070602840f884bd0d7a27cc8db87b126560f3c9fa46bd832e1af457643838c2e0e0a368cbcb178a0f545c885cd15e602cc5e486d125122bb2368c02115d91b362df86cd178e12c492b850d240e0402366c605251610cc27746c98cfa114a360c1c50c0d1af607386b9916e15343bb8433246919ce41984268cbb2cf40804607884a044411a45ff8686040226ac21d0939004626c84d50cda10a400845f184e214422f2c0f702d1178e0538173022208fa2f0c21904e2040a27ac123248908ee72480251825083e89180a88203083c08041319a662622096c2710a19040611d84f50f6604046058c05166604b45e685e1177204c42658abe8bc32ccc60281011816180c1e78abf0b8206ec9b0892922de0f348ed8b5a825b30140808c0b0c0613d40968b328263040460584f5026222745e683fb07aa21aa093c1272b6502b609380ac8ab7049c2ad449f824e127a054c1270151155e0938556824b049c0924245824e1782120c12704810676093824482e705cc0ce416f82de06720b8c1710339124e249819c892312440ce409b81360672262c4c503390296052819c811f023c0ce45cd92aa0672073c0e70339153e2a7819c8a87150c0ce45498a9206720a5c14b0339054e0a9819c82bb05740ce416782ce06720a3c1470339057e0af819c82c305840ce415182a206720b1c163033905960b2819c82af055c0ce415982b2067204cc0990339045608a819c822304440ce408d811a06721a2c345033905160a2819c821b04340ce411382260672082c1050339037606e819c81c7038c0ce415582aa0672045c08b033908e611c819c812f025c0ce414d829a06720a7c14f0339172e2e68e4c8b8b0bfc43045ab8b5634222cdc253114d15fe6e7862c871b01e41c6457b84a622aa2acc343103510de1058b4887670ecc21b455185fa0cfa2a6c5b90bfd000614c800085ab142c16a45478eda166a2a2c6011a0d140e3038502818f094c063453fa8fe1972087c5bd021d005602d801489b70e4446c44bf802e20e2252c601126511ae33d9040815b11ac056449f88d61562229c46b08a5113e235844e82071294081449d893a040a24dc49f0205126629f8102892f1514081448b8916040a246c48d020510fe21f81028887110c08144938a9a040a248c5470205) (q (ReplayFast.packedGroup 6 0x39f47c58f8d1d6e00ec109880912a221cc8ad418986c21b9416c83bb076a0d84008828507ba3e3c7c58381101204f40b5839b031108de0a4812b014608dc12bc55106c108de149805105da549431182a71f4a3ea47be81b51ebd052612b80a3025605243728237052629ec1438fa51efa3e5440483810c5e21ac39c8ba104d20564740923506b10a1e14e8f451e9e0e0439b886a84af028c09581490dca08dc1cd86850a0e095c14e8f4f10121cdc131c287020106d61f286db0369095e7d28f7d04ae0bb47af83e5055e24d212bcfa5101219ac0258e8102d600ec1098b4510b63e542b48fb9004a114c40c848d12c504ae051829303360524372812b046f3d4c14e8fa883370e3c1d7819b2a2504ae1c780a3052604ac1b08237075e0b641b842378eee0a4c1c78a7b0292012c11b8fa51d023e5440484cf02d648d412b8ef30b060e9212bc1811c1508de14e8e771e923d3c40484cd0ad215ac489850682570a4c1c780a300a209dc321812b033605260a482a704c5066e3238643084505267a6829b1bd504ae051829302561c14283838b0c5e21ac0ac82690e721cec7d2412b83e24492051c2931eda330465f812b197a3d0c14c8f2f0dca3dcc33280a3071e29ec54d86471ede20240a48f5703c61b6c1ed82d1118222f442f84550de61bbc2018a870d560e2c242836b1dd628ec9f0414994f63da47b982d905da2b2c1bb8e791dd622d40ba84cf04260e2c0cd40a3825632f47b68f4305323cbc3728f731ede202405181491eca0b6400883dd02d63d9c18c89c703e709fc08041499eae4d640a441e3871e00441b883df075a3d9a0bdc549020104ae65f8cc1052605ec09583af071e003c53d83d9119a173c75384a282573d940f1801102560f741da8f6683c7078c7758f6506fe05ec1ed8c1d05b20c7c7ab8f710dba3dbc4e3886b036a0e747b9417b83c63db416782371dd63cbc1c3804100d232fc660829315662f543278f7102f607cc1bc8017030a4c9c07a41f39e5e0f6c16c8f57288645a4628417b9dd63cbc1c380411eca05ec09583db183a0c4418e8f5704ae3aca095cf650526004409583dd06223d9a0f1c251197e330414981f3059e01a40f8804909522acc1ec8391264e03d440781e3144646ec6bd8311025512a614981f3046f0ebc1da8f65046e0bda0f9c1f3075e0ed47b28f67046f307411b41f3a7ee190c1cd8a7b001e2acc1ec8ea703e6128a0a4cf6f126a20240a443b9895213e41dc8011082629fc18f831d09fa042c034825100962ba42f983610a2334b4286c6df051d13f60b482cf00a254944e38623054e3df47d38fa91f4a1b740da44a989f20ee4008841314fe2c5c1508c1b1a410ef64f7826a85430a8427c8413169e004c53f831f077a32d469043bd8d26307c128867b13de438461286c6877313e41ed812b051a0f941de412b825613e453f801126b20ee48f882a707ca3d7c0428d208773004458b94a7162e0c7c008836107ca02147b08d2d0e620a3e3ad8100825713e418f801126b23d647c0831d1d6a0ef405d83b90952237c14786931bca39ec45f8f7d0256218c398816f2a4e04044db8eec89f3281c26ac3ed002112a66628cc3077237940348b1717aa3df47c084f91a5a3dea1dcccc519860ee21decf65198a330c1da8ab31bca04241dcc2a71a423df2142c31300220ee47be828506223dda1dcc3b9062a0ef47c043b9877204221deceb51eca0ef473d812b02de294c20043bd9eca0bb415b8f311efe3dec337872d0db204cc19d80e7118a4ec448b92631ef10ee67b28de502d20a841768f30850b102450382fd07ba3d943508409140e0c541898f810e6204041dc8285051a0a2c08482a705463794798804b0dca2c445268f831efe1d6c40489b702d606268bd818887730f747b28409140e0c547c0873102020c4c1ed82510772042415382a31bca3cc40258ab312221a6c32083a7108a05aa1dccf65062a3e043988293066e231c5b482b3055237944418f30874f0f6c1fe8af1230a102c42095a115990bde7c48f3305463d9a12cc3bd075e0ed41dd95ef198e09648f585f519860fc411b42598bde331411bc3dd0021063e1ef8de105d20bf418183e6831b09c4248849a82a31bf45ba411d890e0402087c47109a903e639383330d56047424f94c90e8103ce187836081171edc2db40119796022c0eb8af30c0a016c593823f040a49fc07b801101e603e4080834302a22f1c293823681f303cc0088bcb15e6022c02d8b2724fe03dc0eb823f22fe1704393818d1f4603e408780fd17922f1c13885110a1a1794258884b178a460c0c583a6831b03cc0088bcb15e6022c02d8b2724fe03dc2988525178a2f1c07dc4b1025903e60088bcb15e6022c02d8b2724fe03dc0eb823f0c0a0962079c01101162f2c579805b164e49fc07b917f126221fc0eb823f0c0a285c50982f7031a06440c9818f17222f2407980fb178a03e412cc789046f08dc0b840f98a6e075c8cb94210a5e0914450825904f23cd2079caf301160bdc0c7818d00222f2c02d8b2724fe075c11f8a17142604041a180f3232e14e4a1082451ed6230c149833681e72bcc080834301160bdc0c880111796016c593927f01ee075c11f816f01ce2f142958f6b0676231c4618b69119e4c747ae80f31f3a24bc79a401195e6004407c83b905ef) (ReplayFast.packedGroup 6 0x20c42fe84f9030e0954017809184e6448c081400386863e740808f9b0e523e7c0778053227608d412d8fa3006200cc79a8f5d07be004400188031012212c7d091350f3a0244575423580663cd41c483871f421b8477840038806237446d8b69119e000ca2140ef806200cc79a8f5d0cfa3e844048389061a3e1c1ef840311ba236c5b488cf080e000e001955481871aac2244033818600c47ae8ccf19a20bbc73f8f9d01de0aec02582351f3619eca9c82850e4e0a1c7c9803308621a3434789990fb6448c0568788850f2dbc43e4285846a3e6c06181010ea23e8a11ac0c301de0aec0848f9d05de39fc0188f5d046a3e4c01986ab06b5096e1868f8681df030c7ce82ef1cfe08d47c984ef03f211ac778821301dd08d606182b900623d747ce86db05de39fc02c868114f64fdc1c78ef112da3dea0fccf9b1bd207e47c940c381fe3e7415f80311eba1b6c06180ff04ca09e411b8de906460c847c38f4b07be0b4445d88b1127221947cd40c381fe099413c88650a1900c6018825b046a04041a1861f054203fc18d80c284b7096c18183431f3a3e7c08089990e521f747cd425b80623cd473f80871ed6187c15080ff0402096c7cf88a3118a0cdc398943684b742e4a1b423580620ba47b582a11f3a03fc161828481870b0c286403184b63dac0438f9d05da3cd4167803113be228c46280c3063608d414342cf84b63dac17680ff010e030c129891b05b20c6c189831711523e7c11a850d1e963e1c3458101110e1aec59d42b386f60e241be83871f423dec77888cb0731096e18080c385d6030c1298ccf19a208dc12d804706f60bb479a838906fa0e1c7d08f7b1de20604253802f2ace15cc891425b9d76021c11b80ff05da3cd47ce825b11422b1c1598f4b27d650da150c88d02e50a1e0438336850b1ce45c141e388ca07263b08100836b122408040ff8212021e149808501fe021c0e48079050a078c150829b1e823d2c09d817301c6310ca928f4f071e3d4c39c81b51e89078e04281c9050a0a4c043828703c6004463e8f6f073a0e3c7b98c1f101243840b541e3810e3d5c0e4828505260f6c0f19358850f072407f829b1e9e03fc04281c9050a11ac77380871e820a4c63e836106f60e741c7900d1ea63d147a4866b101215ac1f287670f0a44bc52d41c9810a1f740e442358e1625247b887391f59072614380850fc208d4042808702160a1c1498ce703910abe0e48394850f03fc04282870526021c63e81ed077a2ddc0b541458526021c07f80850e4e0abc0a28de1050e0adc6218ded073a0e3c6f881b51bc90516149808701fe0214167874506c205146258328828b0214043829318fa042c3d183610b421d1407f8063064e0ca45a68145037a325405681c31b460f1c22f84610b6e22cc33942cf81fe2c3404295390e4e021c7b18fb10dca0e3c7da81b51f090abe1498087010a1d1c3a7836123f237ca043c0ff010a021c14382ed02d20abc6f18ded056e0c6c6f7872d02021d3c6f942b79b76378c0b981391bd10abe043808501fe0a1c1768169055e3d0c73b813502e63d3c18d8f510e5a04043a78f54855f0a6c150cf1301090a5e3d48172850f31ec142c285052e0a6c797428581fe57147a1425981861672043c08701fe2c343ee8084810f0214a9c829305da11ac04387e1039208d61ca84870fba0f8c08041c9aa72018c02587cd07aa04ae8918b08810f32fc0438c4e81ff021403780ff162e0f24a9c40ff80de0a4c04281c902d20bb407f80110256066c1dc82a11bc1072607f8011010a1a4c149832106261764a3640ff80de0a4c11a808502d208dc03782ed025607243a793910e4e03fa0e4c2930cf603341ed8693020210c4199849101ce2ddc0b583fd15fa2bec98c820882570214037867b0d260a4c6608cbf025609647598169046e0bb4621900d1ede3d5c1bd8f690db602ec33681c9123e230445e885f08aa0a1420186ef07b64d6439383c1086208640394285810a20247ba87cf1ee507260e4826986c6004212cc06f052608d6189831d033613e2095c06f010a1a4c1498b172a720d8c00881c905da0c440048f6706ca04aa0e4cf5726b20f7c1df8f668293011c0e481cd01520372037c06f010a1a4c1498b1104b20c4c1888f67046a05241d78315052222b400f83c116c60fac420425980de32fc660808504b20ebc6904259810a01bc65f8cc109f20ed4690406f810a01bc12c8269046e2c5c1d783b509f109a6042806f05261a4c18e946d075e13e212cc08500de562c15b826880df1004149808506261a4c1428259156601ba12cc28506260964037c06f046d09661458315010a0adc023808505261d743e783af0c5607c4584845f08c20962142c315010a040414282b70e161ce43998fac850b0214134c7dd285908de19c8170810b0a4c051803b046e571c085831105ee02140a4810a846f0a7414a8f36831306040f8839115dd052616c812b80220f74142408580760b3c149870506220ebc327869b0d320bdc18982d906f200449a783a70c8205ac3f7884080770524095803b138e0c7c18a84f88077052409580a3052608dc01d82ed09f20c7c1da8a7f07720214288403b846e04040a4812b01460a4c1b080690096093c01d8189101900ee1b086e515660c5418982d90622190c008828527ee0f747778f891f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x1240b580fb1662075c3c4811104120ffc67882d9083229840e7832506560f4c5ea404b809203ec598808d01321e2408881a302aa072c5c781bb0f12012cac582d90411072e07d8b310092075c4968208837701240b580fb1662075c1d183fd002233c420c81cf0396282a0d1c0990f12023407f4099811a012407d8b3103ae067404c8109033a021c5b58a2d0602312c8dd804b05f1023602480fb1662075c121808d0f4606745168a2308320f4c32440999af60822046c0fb166228b40888099011a068c0aa80dd0ad9068e07d8b31009228b40d182230376280420c8208837705ac16d8c9f28d5068e5168d7b24f200bc32482db193d012607d8b31246603ec59881df0022257c1ba804900f20aec0c581a2809301240dd8109010e03ec59881df00220dd44af82cf03ae1e5c17b87210406009413d42038c1e09fc08080fb1662077c00887ed04064a245fe855d112e23fc10c818d17e909ee07d8b3103ae012416781bb0212021c0ef801106ea1e5c17b87210c1e10cc18e958b05b60b0c16781d7009203ec59881bb0212021c0ef801106ea1e5c17b87210c1e10cc18e85e312be044451681bf24020ea44be8bfd22de235c30a8cef075626f423e827b039e01da18ec0fb1662077c008837512be080c06683c9171e06fc90083a912f62ff41af949f23050bde06f80e7246a2aac2f142cf8092075c0ce8087021206ee07d8b3103be00441e98374809303ec59881df0022075c3c48243033a042403e80491be60fe453081bb0316210c4af82bb85760b0e1e48bb6857720a490041bb8f12075c0ce8243021201f40248dd50347064c8c18bfc809303ec59881df002206ec07d8b3103ae1e240ce8b6b048628b402491bb0152007426885eb0bf64f8a024c0fb1662075c3c4819d048604240ef80110096011c02481a30576359c5c788432306257c3288bfc85770d0c08087890602048c0558557056f146c01841bb87f22e720c8c08700fa1e2207dc1d7042e08fc0dd8109010e0d0c0c880fb0f12040428a853b153e14a4187823b97d623c45fa41bb87a6075c10b823f173a0fe41ff801102d606ec7098bfd0c2a171c3ca8957270208ea0ddc40923960f348ca40fb86620d0c08087890486042415b81910a2a14ec29a852917d603ec5fa419185760cc41a181010f12090c08482b703fe06ec00882d905862e740c893071112222c884835f25e246f42048beb174e2b4405541bb85761e24121810900fa0cc41a18101056e213c5fa81bb15c230220ddc1bb1a063f2c43c88890b1225ba161c7890486042403e833106c62edc8ae959518122fac92f8879273d0aee3c48243021201f4198834302020adc0b5820907fe0b645ce8b3f176e486c60487b329ee20ec37b8bf50a52506215bd17f126221fc302853d00fa33ec10f42b383ea067214bc1ef0339031672f87351cb102f606280bc850f0f4c015428187ae067212bc53917e904d610e8102811314ec08d40398ad200e2030c261010e0a040448257050e0acc09a8f6f1e861c9c4c1874f00c23db209ac0870212099413c8727026a3a0c73b87fd0e9e0a5a159c101050e022404381090582271a150c88f02490a5e0308e80850f274c0b4428594ca1d64080408982d2562c18981692b16021c18d8089050a3d0c79782811306451c043863d0fa63dca142c1692b16021c18d8089050204d473a8e7713061b5c45788a30c7a1f4c74342819be637b41b08de304c205a4140831b0e9e02243968100850337b46f18261010e37ac39b81010e96022436c87370cc6215c3e9826a84c300c415b8297027605ca123cf3b1f4e0a647a842358e2a19c20f1c1030c5a0b2c13e8b7c81771a34218406d817601b404383e30212040424481e283f302940b9406d80621e24036816b03f2082458083ff0686227416c8b9d0202302459f8529176e2fd490d95d1166107e63c480310a7a17fa09cc6bd0bee25a2036c27f020214f4294853517ea2fac2588d0111020bbc036413381f609c496840bb806202ec080853b0a6e14842968bf517d6039c077c789022a05ba05dc343010e1d843678108816b2bec28b8afc80bb04ec09981391be623d47624045822605c201bc67708a100c67d18003800622844678037010e00c40198f5d0fba2dec1848f9f060e237c75d400380663cd40018f93008a101c4d14037806e11247b54037806e00cc01883312b1603fc79a80031f26091c45088cf158e19d40228f5d056602d405580e901763e7c4259481106a0f7c07782d1229a017431d8ebb06420a047a540bb80663cd40018f930062091c45088cf03f23d7205ac0bb00663cd40018f930062091c45088cf1eba02d47cf81f99462237c85e8f4b1d760c747c340b5806600c4198958b01fe3cd41598003016a167402387dd03f102d601980310662562c79a8f5d016a02fc8a78ebb07be18d47c3831f1e9502ee0198f3500063e4c32c8246806f00cc01886d4800700c401980370156000c7ce816b10123e8c3e78fa0806f000c01880331e6a4ec411a8de9006e042c7ce866f04c2228446780311eba247c49a80bb07be3aec1858f8684b7014c9404003806200cc08580330062000c17c40ef80623d747c3853f07be0042001cf9b0686040406180310066333c66880531f3a1ca47cf8fa3000602ac07084e909c2212c10c882d106a) (ReplayFast.packedGroup 6 0x6140db879101ce09fc24f8e8f0d3906de0d387f50036446400b867d0f2a114a0d3c96903471f4c00d418d831a006a0cbc49f0f1106363ea87d10f2a1e4c2e78a512232007c00b84530f22039c093819d0c31006e40987df0056292c4ab8377030a185c56985ed06e60b5c8bd82e70036124c24c854b02021edc2db841108fa08742d583cf246a28fc0ce868305de271a00dc6170046431c0158a4b12ae0ddc0c28017003e2b4c2f6837305ae45ec409818d0e0e0754229801b0f8203d491a85b701ce1a5c24f8755032e0bb44dc4197938a049c1e580ac831b005c00f88130fba0054575818d04ce1a04084923501ce02b404081931cb60e2c6ed41938d5607ca0c6c01515d603543418aab0686090c299810081ab3c0c78f83871fd5027606a836080a301442ce405b813a016a0bbc2eb05de02aa0b6c789080104f666680108233038c31b40fb96fa113c071840081f3106c00840eb883614fa067c789022205ba059c01103be05aa057cb6b038a4afc511802f23760c14049827300ed016e049802e804f190c3238cec8033009c00c859d0281012e16c801080930c0417c4015809202bc1e7805b009605ac00a8b8d190a2eda02dc04907aa016c0598a6080b70e8c02d804b02d6012400a860b01662e7459085b903fe0704a9f81a724aa102420586270f66101407b801110762e642ee840d183a0b641eb87890b1902ce025816b002a321402580ea811b25941b0405b802a0234025816b07fe432c493890300b6033c0808537015e03e405983fd18b2004207cc0cd01ce2e5c21a84d6819f012c0b583ff015e04f202dc08d009202cc02d8241010e0d5a059c015219624ac4ac893110fe24a447c805b0b760d0c3c481010a7a090412180310212156c08c80f701f10236024804b02d60ffc1ea8b9c8097012c05980af173a474404640b38166474402540b38096557400a90cb00220fe4492910900b602bc5908a791719012e02580af87aa012204cc5e7252d012e02480150c16012c0cb80ae809709fc0808049002a012c07d809918120fe400881df1662090409b83cf17d62edc92f83ef121e1bdc37e8d590da22fd204cc0fb009609fc08080490b9e005402d90cb0a9a090449284330132004409b83cf019e14c405985cd07ae05b4204818d02ee03dc0c98471043a128a0c9c18d05b21e240c98329052201d424d815d06c1064e3c487250c8a0aac13b80e318b105de02d8997166e2a74596416d85b21e245df8c1d036e16343278655022a1c9445640fb8092005430580ae8097012400a860b009602be5308b9d16422e8c2dc92eb1a15012e13f8101009200540578c0900960fe4036801103be0f3c5288b31176e2fac8d5874307de22e437e8d5909222fd2057c049002a016c86588b7124a1ddc4b9809900220f3c4ab80cf015e07f42ef81ff174e2cdc0bb816c819f00542dc860b06962fc49758bb0815f00542dc804907ae4c140848789010d012e025827f0202012400a860b18120fe400881df0fea0b641e78b31176e07fc8d5925f07de22e444886f70dfa08545fa80cd10b22b4c5f58743022a35642cc404b84fe04040248015079e0fe400881df05b23ba4125804b145e30245db8b3124fa0fbc3d681c103fe1bdc37d86f918a2435c45d87eb22221dfc77c87cf15bd012e1fc801105b23ba40248015116e15343bd877f08520f5c3ee81091de61a8c49d8ef480930054305856900922af4330872b0b72432c0ff823f124e0d7c0578ac325a6322c0088aad06c606c455488f7009622dc9f38efb156e1ddc06783cd0fba25e43c4803b021102be05780490cc2005455e90cb124a442407d801114f2557455640fba3a202be024850f009202bc56187b3157a19840b583ff155226446d094f710761bdc55c917905b21a143c4810a815f012400a8abd0b7219840b583ff1552182c9698c8b00220d8c5564015809202bc55e8abb002a143c0578049157a198455d8015002247fc69c8ac2815f03ec5fe83d5173a0fe400883ff015e05aa0c8c1df002105160a28108826f039c09b40fb80b603ec008801513e62cbc0c98c03034605ac13f81010a62174c0c841a3802a064c601805b165e486c0c84193802a27cc02d8b2f167a106c8e887b302021bd40b5883b0dee2fcc48693190f12033462c40fb80b603ec4f98b2f23fe300c59e810119f224948848a7903230f3c5da40fb87fa05ac69c835501330f6c302805b07f20a249698b208097432c493835f0c0a065c642821502d6033435c404983ae012402d823f00960424043834302020cc48bf893110fe24a48b781910f1214f40a18213260d012e024917f124e0d7c0eb805b047e090c025816b07fe0ff4008801507a62c845cd81ff01f5012e121804922fe249c1af81d700b608fc302804b002208141fc819323d20854066809916420f140b689ed1a722cda0c9c243009245fc493835f03ae016c11f83d316422e6c07dc1932b36033404cc60524fe087c07b87bc809701240eb805b047e012c0808015048645fc493835f124a25cc2e0860500b6075c62c898b019a06c48e8876b21e63bac10a8ef5166e07f42ef872d24de2e9a046c3f90021012e13f816b07fe2b72024c04901f62cc40eb804b011a067404c8109010e01f41a18df31096574c1044099809203ec598816b07fe0f4c530408d8396)) (q (ReplayFast.packedGroup 6 0x9ac051c07d03fd024609b810304f2018c02c8681001a093c12280a9091a0ec41a4809101460bbc174922907e60c34a8589b2814709e409b8245076201e40818145020220ac1e881090666028a0a2c82b07a2051219bd52527ee440218fc23f00d9040e18f81030926039c4b141038d02093c37f831f043a09e40318059001a0ce419b847f12c60bbc286869502b6024408183d501510cde02c8681069648ec19b434b8d02093c37f831f08e10d0629e852917e90cde3fa87fb109609e419b4339863e1a043fa87fb04f201641b7848b0a96212c19bc5fb0bd2093c3c39470863f1a0402c831f08a50c967198e2e863f09e49fb959c863b171442542f78eaa0402173c2e70c59092e01f824a85cf11cc23740b58db20b3a00ac01501690b8e00a8a8285af00545b241e1802a078216ac01509690b4e00a84c2859f005437842c3802a0b4a15dc01511a90a2600a8aea84ff00544bb427b802a157a13bc0150ba1099600a91a481a3005406840d3802a034a12bc01522ed095600a8b44849700548ad421f802a26ba06cc01501b1035e00a80d68437005457e4215802a2c02109c01515e1083600a8afa8407005457f41ff802a2a620fbc015160d077e00a89b083ab00544d641d3802a2b320e0c1c109a9072e425821921d90226044862c8383070432d41bb84aa094ca3f8011037607061ef83dd205506ee12a825328fe196c00841b7843600420d9c937014d069e18d800a832f07c449141938fba05e209cc64301d209dc09c810b0046259209cc0e702721f7400a87b501ce03a409c819305d60424011816b15d6190c13b81010c9e065c10e8219021e040c21f87a7163e57bc9d38efd034e0f3c049837301d6212a0d3c64f0c86008c01583d91312212a0cbc6ab0a7602046c290931fbe360c0028809070e02b484b8f190366448a09cc1930212008c0b586430202193c3da819702721e9c3f181a3043104e60d1843f0271068e355853b2131065e238853b0fae531a0c9c343137504fe16281a28273087410c849c81b7148c12b402384fe006e00d81010046036c09f87d3027206160ce806c80070674001413f87ae008a06dc01b01321af41eb8015033a00c429e8b008047006c09f818501b6005409f818502122bac00d81010c2e039c199819315a6008c0168a7b01560bac3ee82e3071224820c9c13f0fa6061600d802b12d2204c3f98963005a1e543c9869d01d24e7430481b102b626cc0e181ba827f0054575801b0056460c09f896910261fcc4b1802d0f26501434e80e101d2056c4d98f15034e114c0dd413f8036036c00a8aeb027e039c00a8aeb003600ac3e98a4b12ae2b4c1b9802d079e29ec0ce8978827f006c3e98ad31dfa29ec01640db910202763e980988037027406d813f04fe006c1768a7b0309006e0c9801b01b61e543c981b10fa625a416a85f30bda1ed40cb95bf093e08720cbc4632b7d064e073816c8037036c00d801506822baa0c6c19d265504fe0c6801501b61e4c00d87951a0204fc575809d14a20b5435f83d703620f348c281d304860c64142418d8fa6036a09fc0db013a0bb433f8265027e124c3ca8453030b1f4c3c8413f81b61b9404e82ed0c2e04fc27984b301b60ba401580f1031a10340c2869c831b02741768617027e13cc258827f093d04fe132809d05da036c33f82e9031a04fc8c18452831b036c2bc89cc81cb10342e4845281b7027406d80e505da29ec91a40e5802a006c40980db15d6039424981090a960404199818d032e1a84308821915a617b42f9802b0c2e3bf42008aab036203a43419223079e1c1c07a8ac4831b005407288130c2208645758ad3013a006c17582e9246a3bf4221847d0f960632072c0db0212204c04e801b0326039408081b701ce48d453d816c836f00540848aeb01020ccc0cb82e91dfa1c440d1c1f10489065e3ee819681b7005404e801b15d6036c30881a3139a3bf20d1c49305da0ba491a813f87ae1234078c19d00c1036e00a895705ce036c0738345246a1004643868108a60f5c479855e81b70054575801b01b63bf41218aab2512273206dc6170132036c133809d05da48d4229802b14961c1c56987f3102a04fa04ec617005602ac078809d14962b4c3f981b704ce068c13f802b0e0e04fe24f88990d9604fa0dbc0150c2e02ac04e809901b603c400d953714f6430407382ef15d604240c98197066607ca0cbd061070240fa04ec0f10156185c04e940514f631dc27987910eaa12c40cb409d95ee02ac33f809d01e2099422987d3002a3404132867f005629444b482d507ae1e4435f87b501c20bbc1e68285230a1ab421392b0813b171c05587952bd6139404e41a381ce0d141b04185843a120c25140f18432152c055801b0c2e00ac0c287f512ae29440788b890bf2083406d802f261209cc04a824306c2139425182f318d9063691195ee830b0054008854b0932124c00d818505ce2b4c04c87f3031a0f5c1e6855e831b005430b80ab01b60404084827714f60ccc32190c10e4a0bbc2e88cdd204d061624987d30156185c40984750cfe036c16a930909061b941eb82b9055206740fb401b8036068c5289119030a25a43f986171022063401581b70f6e26d40ddc21d2bdd06de0c68218834f00ac0c281cd278d06360c6801b0056069c2f987f50fe61fbc2a393f52232) (q (ReplayFast.packedGroup 6 0x164245848d004a0d1416580c302160c543e9828481870f4c02c848d004a122c1a282cb00ea0a2406189790512304c063c3d72249030e19f958a80eb00940584059804a016403a80b182ba059c200407580b2009412080c30162113c229822509ca192c03a82f8816302c402c8241033a009402980c709ba2aac17c82d906860bfc18082430202127c0848d9903561aac0408ed51c860f3c4f840c3804a030c029844b15aa156a061c0c3018f09642ad40c3844a0164120802509ca0be4129807586860c0403a40b18566016203ac49f05fe02c202cc13f004a016403a810b05f2057c272859c80eb0164012805305f1016616c80750186040400b8567003e009402c82fd06020c0c3c482430ab6127c08480ad09ba2dfc31281ab07ce16cc2d8889280b3005c0128aab0802089487a8058818701d40128343059a12fc2b780a7085901d6012807500a6013406183470686239a061c075009a014c008810101861e242ad849f09ba113412182ff060204240d584ad010210c40c740c3809a014c0128aab02d2156c08a833480eb094c09f80ff004a00bc0618aab0276100407d920921ea29640ac85c70c8e19f44e290c7051601d418a85e706f2144c315833481870d0c06380c309ba156c3c440c7827e0d0c129802f0422269c54b87890ab6127c08f94b0818703fc01280c7051205e406a80c305ed05e640b8178827f009409f82f081ab031c14480d50cf243d43e794e108a5031e03180c707420f24a6883eb06f217f432384e3241103563e980d4827f0ae401283390ab503fe09f80ff004a0bec19cc4e505b60be217dc13f01fe009415c855b05e303740b642b9804a096406e8ad484b30d0c112413f80ae138c2ba844e81ff182407f90e102d6096415c82250ab60d343aa8109010204fc54642b981fe00943c48ccc84b303fc01284e512d503fe02b802501fe089412c84e509ba0be4129824305fa0c0418183430212040424f86ab0c4a1abca5b81ab076e2dfc0be80ad0b62224c9d542598686156a112c025155604ea07fc0570c12009411284e502be40340ac844f24121684323889b04b24f5407f425990aa304c1444225804a05b20f1c25703a504ee200810b00a60962082d59715d9031e3ce86c880b305644e28315138d00ce18a89c4804b00cc0828a7b05e2031c15c80f1044a1f4c0198a7b05820aa415c80590d02056c06382f1004a05ac082850d0dee04ec07380dd2412078c2f0813504e60bec42588350ea62bb217dc84704fd04ee0ce80031d2609ac404813b1edd03c607885e2818f1a04082803306720894012816b051229ec12782b90fa60bec063878f15d9031e1788225020a00cc0128059049e212c576820b226a107416f82ed018e2804078815285f714542198349020207fc10a81d3042627f4301863105f6080c493818b0716240c49e94e10bb608321a4c84703fe08540e9821318fe07da19cc03311dd0bc6019868115350b864fb8100844b00cc082822505c2039c53d8345004a0232170c03314f604141128345004a05ac02c86810866482417082f109121d82178c16b0202085491f820c85c314542628491020207fc10a820d043617049c186ed120a1512112ca7b033a01b415c82bf01e229649c841dd9b2635743998db2839f090431482230bf9041601983d714f50096011802480e3125c080403387aa002c5be868100b2009413c824f0f3a042410681ff042a12942e08033014e01c400883c9171e0e3c2cb85e90bd64abc082925103ed041661b81dc80e309e408480a7028a01c2019c78903fe00940b5819d05aa01f401993cf04d5037e60f8010819f033c08880dd24f205c4047802e801b003400840a7847e021a038c363001b10643c48cf1022218fc0e78a0a801748ec02c827900161a04170400b87aa0ce411f80df0016039c13c80590d020034127849327ee0e3c0ad87b300e2029c174922929ba269c1a440a7849e003402c83d500160ce4340827927ee0e3c0ad80df0f6601c411f83c91166124c0738063014e023c1aa834a80e308fc1788225020a01c21aac22b14150ce6005878906710d2e02c800d0b6e04ac240434980c60164340800d049e4fdc459815b2b3a00bc2db845304e50ce613c80fe866f0e7c1cb90fa801709e400580ff045b0f540ce400b87aa0674174827907aa08b40058063066e0164340815b001a093c12280a9091a448c4b1806d0f6a26cc3d9950b0f8628fc3a6884a866f0044084838f014647c2116c2ef0671069e82e813790124182081c30b06c1032e17681a6812354943ba400b84f2040c09b80911b46002c17782e9066e179c2f5937d10560c2c12080cb04590cde13c80911b46018c081800d23c208b409b882b0481002e0488da304f2002c11680e105be0d82116c68100b20394127802f038e08b402d82e1866e114a116d3f703f5002e02c80911b461a0407281370206018c006824f0482082c889836105c20b7c017800b09c650e2005c063049e002c4d9912280170d24116800a8693082c1c783f08123024409b8279067304240a2c19d010d02460488137020609e402c8681021220ac1e8814508a602048df816b0f3a09aa0a2c2e9020604dc13c809105de0424415814507da0c34a85830500b2093c574830b24d60fd4914868104e6122c34f893e828b0f441cb895702d6) (ReplayFast.packedGroup 6 0x16405f805306020c2c3c4802101d601040088421007a00740098243004a189c0848241033a1c2411480e50f6616f2020d135048100f601080bf00a60c0418583430202016433c80bd0dea0042010c0bf0686000442580530602090c012801d00b202ac01080a2800302fc02983010616007402c80251fca404c8509081038240ec85e88bb16d2000484c87d72146101c020803d1f463c6c26d8ea881d70164018407d9fca404c14c909880a702fc1a181010f12016403e8059017e1e2402982b30061014e02c8053003a02fc1218025014503261208030814700142e5810880fb14ec294853d0be22fd2034d123018602a2029c059017e0d0c08080530f11007605f830700b20d0c0808789003a014e29d85f105a5007605f82fd060a094400983430202090c3c4805900a6007415880690d9a10341d88481017a00445df83ed04de0fcc2f9807d1566052412f407d963e03d200ec0bf05fa0c141a181010486016400e8011017a19e4349843100b202fc182825100fa028c3c08ac8817b41fc1ef9037206a1ca481c40a380b2014c00980bf0686094418282fd003a00443e4884b02ee3ee44768b6d227501f610c8236803b016400280bf00a60bf4182801304860fb403e801d088205dc07082e502d6028c48e83670271028e05f830505fa0fb4128834300b21bfc57185d7298d007605f830700b2014c002807d0be20bf4182937d177e094400987890192007489d856104fa08dc37f86e70145007605f830700b2014c002807d0be20bf4182937d00260d0c0808789066219f4870859d02d6007407580fe80fb02fc12187490f11014e05f82fd004a0be2009c059017e1e24078824300a60bf40268307060a02f4009834302020424086800500fa02047398e6b0be20f7c00883ed026a2d3c1e78417057504d610c8135075e0a42078c04d017e0d0c08082430f120164012810901e2043629d85350a7a110c5f540f18b96001205fc05900521432030c75f020100a6012802900b2057c03080bf01e212dc02c815f0052018405f8025123616844d9810b05b6056c14983b127861584086865f0d6e05e40959123034a317a0bcc1010fba0772086c6130ac2193c3c58431059a018c8e4812a81e3009448d85a11366042c16d815b0526016434983110626197c2b280f100d20ec49e1802f161206843c5910081e306cc07381450456288c5538223238902fe030805902be00a41498025123644ec904856108e2121c05f8251136604043ee8b1103ba224a05fd3b10052009425b406180520164012804d03d212da02bc32d06520b6c16c81cd084d00a602c815f017e21b40bc80290fba1fda014c05902be04240bc80290fae096c02b802507a6064c144402982f21f5c0c7810900b202fc193886d065a05e416482db04c2018413a848f0b9200a402980f0805346ec0148671047e0a5c086406180ae46ec0148671021a07bc030843f052f036c01841ef83de0f4213ac2db004a44040308053080101868dd8029021a09042ce806084c3009448d805902be063c05f832710da0cb461d810902f20b2416d801704ea4a0400f8613218e46dc2cf863f047e4754130812501cd09d600f8855030205f4144871b13e21eec1e142598ebe0b8205fc0bf0832063c012810904b227145bb845a84b7114c1ae4115804a100205fc18f00b200940848259017e042c18b81b30456039a05fc02504b2271402c80bf062e096c0d940bf938a057cac5832900a602fc904859d0912051c08a82b70201096602c82c90a1908de34981348457090411b4225851208461fd816a83d3014c026958b062606ca0c7c18f0211079608b82db0655063e15a817980b214320b4c3d30511057e33c850c82530c3413a411f86121fe2037c947070a0c0c1ef806e81ff083410d873f03ed03567c48f8d0d0e3e2a060c0d50801028e029859d018212ea04ec94f002101de54683f70252297203ac62b07661dc41bb405981fe0164224406f887637dc2788fc480b301dc02c848b091a009403a806f048203ea03bc05909161234012807501f6009403780590916123403a8947020e1d5404e8c2108fa01dc18687190f9607a40ce409d8602048c2ab84e505f101de02c848b091a009403a894700de041c3aa8c2108fa0dbc03b82ff084a08ac42587cb015616dc1db855680ef0164245848d004a01d44a3806f020e1d5423e832f21a2094c16d809d0aae110c01789a700ed02762898d99013a212a03ac29300de016423e836f004a094407f8343060e0c2417e8305023e01d4051819d027f18a48e281c52b2e17e42fd85b70a260f042ab81c10156175a051c47d0466288c2fc84430a26155a03ac0ff004a01641b7848d091601bc1a18101060a0bf4184830700ea090427c813f02d2057c0518dea82bf1a9c0af41698482028c6ee415f854a37546e38def1bc201041c38b18827f07ec8e089790185047e07f8059091a01bc03a811f1bea090409dc307060a1c6208fc06f00b2122c2468025033a334c60d82a5196903fe112806e81870f54144407580de0a5c0378059004a0894246848b00ae03ec23e836f05fa0c1427c818100ea0e440d64075910a0f3c1cc83d503ca0a24a9a898f0b6d01be0378059091a122c03a80250186042407dd3ab071a2b9a037c7890186042403a802500dd035617e82f88187)))) (q (q (ReplayFast.packedGroup 6 0x4de6bd8010826b09bc0084131a6fa0042092c415002104566ff8100821f2e9c008410d8fea0042082c7fb0021040e424810081ff211c08040fd8e960402079c713020103c6367810081cf082c00840e58e1e040206cc6b7020102e63ae8100811b1b0c080408587e60042035c7271095019e209801080cb1064008403b80ca006c01b803b028a139c02c816b00ce15042a5808100d61a9435485cf167a111c0ef821b042a07dc30193c10fce0f3c3e983d5018624944938e370426392416689730d6a1eb410182ed2402578c3be8e2506fe3984257893a80d7020428a80b080cf006c0808333028a0a4c02c84bd0b9e019c03587d329e638d483183cf20a2128c475800f200501ae033801b006e05142e78101066605ac2d080e909be139c0708059064a01dc1ea8081109610142518627133e16941398cbb005e073c0bf81fa80cf006c01b81450b9e0404199816b0b4203a427380e100ce020424c845d082211c4035807710961e044cf95a5009101de834880920d901ae3e787c51aba356c50182a104824e42033c3250f9e38d201dc03b02d6019600d814507aa008a01ecc53010d00ee01b85a101c2016400d84bd100600ec08582d9007a152c1ca836b090a04040a2833300b6159c0e1806520c641447e786a7049a4b1a01ec03b02160b64149801b048a200c2e1403b8526200c01d803701d2006c176803d048a1b34056832900ce01ac8d480770e96111a03bc10106661aac6a6905d20c6353c09b85cf0f8616da01ec03705da200c2d080e901c2006c2a5836b090a04040a2833300b6159c0e1803d00cb212c024c6271a5500f60e18567052641a46ae88090b6e41b4a0288c90f6e1ecc19b8da3084e070201dc0370b4203a426f84e701c2006c0de861b1896325403281c3015a2eac2a5849906d6121408081250b6e081c01e81cb106e299201bc0850c9600dc01383430046023201bc03700760c6c079403b80b200ec0728037246e2b2418b81028077021401d8267067900ee02c879102d6040401b80850c8a190c084803b0cf61a1433f828927be1aac24c8b6104321f8c25187b3032e1c9452a838b220500ee0248400806f00dc01d82f9080201648dc801b033a090417f91c4806f00ec20083430202021401d82f90802016491b80370d0601dc17f83030bae276a03bc7a1004500de33b8ad302d60c7401b403b80760214342802302d6099c084867f003601dc2a5819d010202343aa81f5151901de042868500ee0ba40118059246e006c05c824080ef006c0428685004609b433f864b033a09040fa836102d601dc576884b05be10da05cc1af15d900ee0428267021219ec02c84bd00760ba405c84990a8204043558e811f2a3d7c06c8fa481730214325826d00b246e413381090cf600ec17494dd09a21a141a18023237248dc00d80b915d9036601f82c2817304041f9830d0436240407e81d2813f05ac49593b90411021602c809f01ce016425e8085068603c41858301061e02e491b85d681733e647448f911ec600fc1ef80b901b103c6042824302120d0c08080e701e2212c07f8499096206ac35584311f5503fe042834301e2212c0738059097a041407f8f991d123b141ed82d9007e02dc7b180d9a2520362082c343109635ec6b389f11f220c3413b8fb281e3039c02c80f1084a46e411940f1810a0d0c073824301e2042407f841b0b220bcc16c87fb28fe1bd41f98c3706123684568876f06da0a244bc87dd07b207c407d40ff82d6006c0088aed0412180c0e9821b040a149c93981ff08160f1c10940f582d6311410487810c06074c2ee821a81e30424080801b093212c40d5835101021aac2188deb0b860912042c0e7010e021408440e780b2006c0ce824101ce48dc41585c300b248dc8e640eb92be1c045c740e780b2006c12080eb01e21e440b5819d0a2a039c07a810501ee08544af82770436180c11040f580b21e4400d8241033a33d457640f193ce10940dd40eb80360674120805901ca039c01190db15d9039e116801a81cb212c04fca5f004501a610d81f71342084a02bc06306f60f4c3e587df00d100f62d385ad1975006e01e854f00ae006c073805914bd015e3c4809f00ad02c610d82150aa64efa04fc0e7068a0216200836104f2259202bc109013e015c042409f816200f402c815d02ce05042a78543092614540729237013e25940b581010d0a09e408482d90022082410d93bd0c062494494910911f21c740ff823903a64b4c53c81f70262084a04fc03d00b2057404f40e5807a05740b38360816302c401e40d382ba100205dd06320a23a6c1328e3480af039c3c48401007a153c069816b00ae124c33d82c10175034e01e805901ce027e2a792350f2e006a02bc0e70f120b740a0803d00b2150c2a78493246e10041b0867b05b60b6402b879f282e21042638409084a1f3c53988030412084c10281d325ba080a02bc67b10061e2435085151096027c1048aed1012202c03182790232086c13b90b5086226cc2c58db10faa1a4c34880f72642280c02b409f9006040410493bf04ee027a05fc1f5047d02ae053823f03f20422051c02509dd014e20c820b1a62280201ec0e70f12008608a84ee803b3b3c8438ea12102034c83c40138432043a000c0bf068604043c48059000214ec29a85290a7a08ea000c0010fba) (q (ReplayFast.packedGroup 6 0x3c00d862d04da036a016c00f003600a400f803b0392000c024802d01c203a42d080c9134e0c8c0948025249208bc0fa8029001e006c2508005025e15fa016c00f003603243148029003e00ec0e480030b4203a42e78a230a3a00b49248223004a1f2c3298040805b007c01d800f0036032401481c9000601cc016804901c203a425e91c50af60c841e781f9208a41ec816907d200a198c14e8198805b039c025800f010a042c012802c80e703cc024403b8016003c00d8073007601ac03c80c90006020419983568103007c00790450102094c1768049003e03a401483150082288a040d02302f101e6005803b00d6012400d8723068100ee00f800f00f200ec82d4079801e00a401d90990e6e427a039c00b0092014c011816b042a00ec2128065083e03aa029c83500d5012600f800f00521432020c1f51389007e2ff82eb05de03a4014800f0036090c084805306820324039819d00f2007c48a830900f9007e20681c50052002c007801b00d6010421280bd08420c2418780490e124714240801e80f3006c1a0800b02d61aac04080b080e7003c00d80e90486042402983410061014e121800f003612c409080430a7602b45244043801e04ca014c7dd0052003c0c2801a805300a40218109001605ac00d87d7023a1f74029894c8053010c084800f00360ccc03983cf0fba00ec6c9905b1b2239540148d210b9501ce00d800f03ea085429e803080a707c41ea87d7018654e40c94043801e006c1eb819d0fba01b201dc01b006f14f410a4023801e008c00d4029801e0af40514023848201b200fc00f2491002e007800b02ee13bc05182f906060002005c6170046003c00d8bc1003e14340148813103217cc016800b023e015c4e240298f2e008a00fc023003e1a343cb86170a16003c40c8563147d007e00780230c2e00a427587970131003e00f8109007617fc007801f006e03a400d8043015a01e41988109019a1454355827d296e1bdc1b487408087003c01b817705de0bac054801f09be139c07480e1003609d424c840d012612140218251060a01cc01782410ace070c27c8187039633a46964043890a024c1ca807902d60cc408480cd0a2a010c02981e102864a8427c81eb005e02bc43c887b030e24ac0e593b913ae2fd4a628b3080a7024c53340438662010c120814300ca21ec04f404382520cc40a1824710f6275c04f80f900d5003e01b817705de0bac054801f0212137c27380e901c2016400d804304ea12642068053001e104406a80f529060904032822d044903d6124840d0376520c12087cd14050356182869303820ebc14881c700e60904674888519ce1252039c305060e0c2409d813e801f041c2518305001e0ebc0e0405380d60e4c3ee87d3081a128c139821d0b4a1ecc0848c5d0d060f3c3c081cf00e603ea021c16b021202042ff86ab04fa010c0358d990482014a054c037003e042402c801b097a00ec17780d5033a02a479f8fb11f3219bc963837b05e902a606a8219006e006c0ce801f021200ec17782eb02ee17fc074805900d60e4c3d987dd01ea0ac405492a1224503d608480fb09460c241838305001e18e427c40d5806e007c084803b02ee05ac2ff801b0d560204122819d1be6014e6f587cf04d5010e04094f30fae2a3200fc3d7003e062c07a816b0a2a08540ff86030c621704494916f1b6e0f34109401f80360a0410f83d7024e007c00d80f502d608540ff81d300fe238a00fc0d5024e007c0218243003600dc07a801f09320d74082806b0f66189c10c829309be139c0748059097a3da44e38cbf13d20adc0248f2f0bfa1a5c139826700a604d2082c331133a085410d890d03a5010e01b80f502d60a4c02c84bd1f623e6477d86e90dd627a402184391e7e23a413c82ed119e08941688f6281ab0f5c00d8037024e007c07a829301d2038402c84bd0b4606e42d485af0b6616d414381cd031a12641ae82a10946448c0178183197603541628a2a81ab05ac03582b7105e04141d380d4831b05ac28a82150c064c940ff4127848600dc07480e10b42269c07a83d7037a0f4c112401f87ae00dc1e9828904ea03a400d819d04ba049c00f8867057e06344bc83cd22cd097601b801b033a0f4c13a80f500b212f412e82ed0582186407e822503fe01fc6f08deb1bde37b449a910f103d097600d819d07a60a2413a80f502d60a4c25e821503fe01fc12e88e1087a377207ac3d30045027e1ed809e80a70f6c07a401180a6004215bc7270cad0106020801083c70f6c0f1410195ba040203ac10107b601d209fc727027d0ad68e88010856747b408042978e4e156a13ec727093d09ee3938334846b08d408042778e4e155a0e5c7270395009e013810084eb152c080426f88f60402136c9d9020109964ea810081db03b40804261859a040212fc0110ab20402102c3db0409096e550810084af15c4080424d99fa004211dcced020108de1ed827a846730a4008422b90560042104c3db041108a6ae88010844320ec008420b8d8a0402103d2c1020107ee393827683f30f6c4f841ef907a04020f4c3db04ad077667a8010837b33c400841afab2e00420d2cb43020106864688100832f04046118010831f1d5c080417fa9ee00420bcd1350021059eab2810082bf48bc008415b987600420a4c01121c6040209cc5d90021) (ReplayFast.packedGroup 6 0x167433b801700e9003e00580f328220524159816b0bfe00241208f75041201749dc821325ae074a006c6f70001002600580090022083410982150c3a180400681d70036086c00784ab0076074c01e81f70f5a044409b894b004607e43f681fd12f616149ad403d801a002401d86c103a500ee00d8215001e0034008865d005f085c00f401b801605ec0068215041a00242ff80870062042429580a1036a09c41f4400d842a004410985ff03fe00340e980a718fe042410581f6801b002c10a81ff0b8200340088213041a002400d851502f60e0c0a59397043624942558459120e25cc28086f70046181c0fb4023a40204da00dc00b042a07fc2e0800d043e083400485ff003600bc10d8113004649e40238234805f30b449488f9124a241c295802d254603dc37b81710aaa143200dc215001200bc006821f0012044c011812d24f2011c04784b8801b006c00880090bfe00f40b9816f01ee147c00680ef043500360058215041a00b405285cd013600ec11b800c807b002c10a801b0022084c106800902f60e0c10d8c2d005a249407b897304c6147c0fb918d240204dc0e9401b803609e408485ff0012021a01dc5cd015500be0078030805b13fc48c401b8bfe1002008c5ff0022006c1e781d303e605ac10a81ff014e5154084820b03d1006e005820d0012085400d8c2d124a241c0168895043500b6005820d2abe2462011c0090bfe05ec022401b801217fc1c18097043e026c0674011801202742ff83cf014e076a007c00b00590026004800f04d2003c1bd8009020200440f680c3001a08fa008c00f06f6002402585ff2b16051c07180dd0022006a010c58f0dee0a3a00ac2a70211002601080150012008a016c20d0a32086a011c0230bfe00b414785ff00f100b601185ff01a5008e2ff8025001209bc0108647005e05740a9803b01fa003c13c8109005a10ac01181d9044e1b64167904b1c520a7c7fd402d801e0e3c017800902a60574016803b01fa17fc1b08311001e09e408481ed05b60094137824f008607e4234803d0082370472380b51c7d010e14581cd0d6608f2020c26f0bfe11a41538e9f210a02d483b403d807a0a9c83983dd210500f671d83dd1c89008e13c81ed0bfe10ac58a839d27ee0e3c011803d1a5e0a6c72b403d9c2e0a9c80a4023804a17fc011803d01a20a9c4378a6f20123c243b29018807b38343f88e111c3609546eb4023804a17fc697829b004500ee2ff8361004a09bc3d7828510a60c5405d800f0f5609e46979541021100be2ff81c9004a0024016826f0bfe143437b80cb05ce0f7c081816b0412180c2df9205128a07da016c0ff04b5008e72d8e391c96376c3f88254804317fc004800f0042272401181a50ed21a140194023804600242ff80211392003c286815d047600b40b3816a805b003c00485ff0a1a0574200827902120d8416d864d1392009c0bd8515023200044d98467005e002c0ba85ff06c209bc10681d503be085410d860d0b7e18cc22c84ab124a249c4949109120e240c47c93cb005a00ec2158311051a43441098a7903a500ee26780b708ee017c068807b06a500b613785ff03b2134c26c833b10a2092a011c02102a6051c1324021801e17fc06c802102ba168404681a50fba02e2010c1410475006e061823e802b003c3c6801b02ce05ac08e87dd001617fc05c94c708f2005200dc00f02ce05ac0788109023a1a8428a817b01620f5404181fe801f0084007823f036e08ac3b9801a8043003c0048021004608e4130802504de0074014c3cf003d008e43585ff03e603c4108804b18f90086079825f0f7205fa00fc1f703a608542e98212803b002c106852b0429006e08881b700ca08ca007c1f3042221aa004c01b02aa05342ff814102c6002400787dd0f6e10041b087a30a1a2a6c18c831505b6191c4008283017d006e1e48008801f0f2407640098bfe05541b0800901da17fc0aa814107aa0b6c0b1831f001e026c047811d044615ec030400f8016058c00480ed0bfe05540a08027109a0f5418f81f31366003c02581f9029a006c078810904121cac5c78d3d0419006e00580ed0bfe018495483190da60072004c7dd0f9607d42ff815502c6006c16d84010f46143415f80e507b2002404885fb0af608fa00dc5ff06c1003e079818e801700a401180290042002c007801b003e014c064895b0059007e005802100d61ecc01d801f001e0004276884080771c8c016c0290042003c00d8341019100a6010801f0052002c007801b0c5200b401d80250002080401e824306060c2418681090e3201ac3d98d9902f21c7c1a0806f0006079c018403d803e00ec0008025040200b40108029001e006c0a0810b03660b6c18a8319009a166c3ff83410082000a010c01f001e17fc010403b801e007c277402d801e007c051801f001e00b400084ee805b00a4007801b005a17fc12183090212068c03e8043068100b600f800f0041007e00f803b0b4201cc016801b009211e406d803d028a042404a8a250ace003c01481c901d2015c15f8260807b00b400d803b009211e406d800f0052007c03985a101d21654084803d0102081c0fa8a228103007c01d85a101c200b400d804908f2036c039805b0b2a042401e81c3012603a40fa84c080e700a400f804900e6009403cc033021501ce016803b0052))) (q (ReplayFast.packedGroup 6 0x80c0048005042a00841eb83cd223607fc109818b0039004600580150211002e005816b001200dc002802b00220f241bd839b14720f54109820303fe00cc0df8013042a29a401382a72455009e01b87891b59004e853908d1e3a1de43c1401185120a4c005816b001200dc0028011214e0e041c590731e3a060402a93f7035a191c1e793e0802300140b5802b044a0a24149800b0022080c88d93f70c8e012c0094011802e0a241498009006e15a43be90b30f96004473082a7053e419c80e82e903360c1426a40119b4e369414493a71e4a1ac42e681eb001e16dc242909c801705ac0048037000a009c084800b0ad20044144877d1fe2429c15283871cc24e9c79240118012009c08483d5079207fc1098023002100ce00b8d10805708643ef801727bd004610a800b004e04240b58009006e008496f8927120600ac10d80330022278450f8491007900ce0b583d503fe0f24109800b0012008496f892512e6249c481802b043601a4265920103a636640fb402d8dee1662015c009004205ac306803709561364066816c801700240028203223608540c58021001606a41e481ff042600760df89088017080c00280090b8e39242f4821500420a24112801d001608ac06440278012001400a8203042a0f5c1e683d3223607fc10982250316289c00e401582d6002401b80050ad200542b483d707a606c40ff8195051100763c4813c8037003c1a2401584060f4c3be828880270dec00282250406171c88d8e490262037c1d693e08017080c2e38581001606240f8819d1825001600a839d07a61f4c3eb800502d6042400e89e0800b006c00a879b0f3a1e341ce83c907a61f4c3eb87c707aa018c3ec8005004e011c095820f02ae05642d0825900260aac32f40278802009c0b0816500d9009e08483d5001207fc109802394d2085200dc015073a0f4c3e987d707aa33fc00d81091b3e33fc15182991ab6347415880c08037367c62482a50211005600d80150fa605ac144802305de009a011c02b02d600543eb87d300461e241878009006e103a011c7890002008a015c7d300361b940b58289004f002401b8ff3070e3c9a011c00b00b9006e144801504861f4c3eb8015009e05ac0848009006e3fcc4f0837d031241d200ac7d70fa60054200816b051200748348ff321520e1c1be82a31e4e41d40638108802b1f5c3e986e5003605ac1448025003a42448348f271cc642a400a829305520f5c80f86b10d1200e200ec0370011006e01a86e50fa61f5c142802b0f8e1f6401d8055073e0f5c00d9517035a06c40be85770ec6142403584a28037128400d862d005a00bc41f401b823618b2003c02d004e001c00e801b209a009428a80510d4200ca00ec01d000e00b400d8027209a009428a8051001e01bc7e6400780360bac17483030046009c28a86a1211e3aac02b800f0cd200fc16b82e31dbe001c0a78c4100bd00fe1c383891e4600ec857401b88da199c0118027007e01c417582e91d563a2c1848e91053227a400d871680e3003c013802d0cce11b401f8e9905da3f3428a80510d4210cc316806f814a042418a895c807f003c264803f0872447c06b40698f660882005c00b00ca01641388806800701a4001400b80160a5c001406b8006002c13d40658006002c13b406182a2000a02fc0c500050176044800280b70d3c00140578baa000a029ccf9000501460e88002809b1c0c001404983f6000a022cd3b0005010e47e800280833494001403da47e000a01dc00b0dc100de3768002805f1ce4001402d8e76000a013c7350005008e3978002804314c4001401b8a6a000a00bc6ab000500460358002801f00dc001400980160832002c00b25cd000e005820d001e07dc00b8213000a08543008fc1001e002400b8005005e074c00186f70bfe01940f2804b002100663f687e70165000e0f9800b001e000c13f4017879e00242ff814503b500361e781fe800707cc0b5800b001e07dc00b8009001a067410682150c02000c969889503a5000e00b8005000601c4004800d03fe01fc0ce8215013a238c0e9401780160024006819d000a000c038820d042a30b44928973001e07dc109801f240208a2006c00b000a000c038820d042a30b44928973001e07dc00681dd24020f3c109400d8bfe001400780090482021c217801e800b002c16a8008800700240068003043609c412b80c880070024064800b041a002400189811c6e546c10a4003801e001449280170dee000a00bc00b09ee07dc106827f2ada1fb40c8400580160854106951b0011000e005820d042a000c2ff800f03ee00141099201035e0194025815b01ee042c1568020800b249c2ff841f03ca00140258138800b002c483820d042a18042558003001a17fc00781f70c42087c00487ed000a03dca1485870b2613ec1f0935a800b107c92290d103fa016c4728005190604bc6a3400d801600241068215019230b4492890712e6006410d84ab1a86003400b4019801e07dc23c8197024648049b8841f0425005e005820d042a30b44928973001203242ff8003001e07dc10f802d002e03dc10181af2402084c0cf92450bd615f200bc5032b21000e004819d000601b2008c00b021601441b0400f81fe002c00485ff0032052400781150342279c0f784250b6a17ec20281170462009c342825b1992) (q (ReplayFast.packedGroup 5 0xc0fb8843000607dc3f7925d00020014001923303ed0016002800100060ad40fb4005842a074c109800908164b5402940038012207400287ed042a180400181d303c6081445240038012001410a80070436002c138862500421804000821f000607fc40e81c5001a084c0fc87ad26b616e410186150f2a4a2443884451131003600181ff038a001410a80070436002c138840d0c4a13d42fa808a8017002400282150c02374449289732402084c001800c800f002430084ab00810016004800303fe08540298925000a00640ee8006800b002410a8021000607fc40e80288007002400281d7033a085411f80210b824e5c4928929120e25cc47c800b0026003c0848003024a1fb4022821b19e61b8c2fc849125260042001c009000a075c0ce823f042a00842e09397124a25cc00589070026003c0848601103a2e3c3d6804d003220840168002801f002410a80210c022074149800f0dee012428983450bee3a945c78fc10455003e0078125171e1eb400c88208027002407b81130086086a007c81d2b4e076c0fc400b8012085401085c1272e24a447c892512e6241c0eb8005047e06742d9845700c2086c089827100220424009800f0812057c1e6800a8027002410a80210b824e5c49488f908ae24944838061043609c4008810903ae001411f819d022616cc30086f7037a0d149288ea5171d004600b88d2801f209cad387ad024a2e3a005c1d7103a0f4c11b4005801200140e9821f03ae207410a8601004217049cb92d30062007c49280672212002c008816b021e003c0fe80f72861004600480210b824e5c01b87e70792538c144400f80ce0434087804b0bd617e40d5881913fe1a72005c009103a0854010801f0092086c032850501ee012c3c480a7049a0422002c009042a00842e09397124a25cc00c8005000f011410d4005912a08a49008b8e800300140b58001000e0a24004803700161f7400040078012000400382c702120f541e481ff0426008c3c44007800205ac00287dd000e01da005c00b2165001e3ee8dab0012085401b803d2166001c144800b87120e2c7f9846b1e4d001e3ee8da90fc21f341e983c902123f5480f829505363fcc1578e628003001c000800b02d6001402c8943003600140b58007001601644a180250002069c0178fe7001e429a003c001001605ac002802500b2090c085800700b620247f0800f871205a2000c00b004a04240b5800500b20004286800f034e002408f8037202a0a547f3400f80160164000850d004a042c084800712150006005816b0f1200940848009001e00dc02c80011fc2424c08f8299201d002e00581090022) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37475 : (runProg 6 (evenMask 217) (s37475,get4 s37475 0) p37475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h32 h64 h78 h87 h92 h96 h112 h118 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3153,(R Z7508 u118 118),(R u1 Z3 1)⟩,⟨(R u45 Z627 45),(R (R Z4430 u32 32) u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R u30 (R Z1540 u22 22) 30) u32 32),(R (R Z5777 u32 32) u96 96),(R (R u30 (R Z1540 u22 22) 30) u32 32),(R (R u30 (R Z1540 u22 22) 30) u32 32)⟩,⟨(R u45 Z2331 45),Z6788,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z160,Z3412,(R Z7807 u64 64),Z160⟩,⟨(R Z959 u23 23),(R (R Z4839 u32 32) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1867,Z6142,Z1867,Z1867⟩,⟨(R u113 Z2558 113),(R Z6927 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z318,Z3671,Z318,Z318⟩,⟨(R u87 Z1177 87),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2017,Z6350,Z2017,Z2017⟩,⟨Z2804,Z7196,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z440 65),Z3885,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1314 30),(R (R (R Z5471 u22 22) u32 32) u96 96),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2205,(R Z6650 u64 64),Z2205,Z2205⟩,⟨(R Z2968 u60 60),(R Z7350 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3232 u64 64),(R Z7566 u64 64),(R u65 Z26 65)⟩,⟨Z750,(R (R Z4554 u32 32) u96 96),Z750,Z750⟩,⟨(R u87 Z1616 87),Z5972,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6812,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z184,Z3488,(R Z7841 u64 64),Z184⟩,⟨Z1001,(R Z4920 u78 78),Z1001,Z1001⟩,⟨Z1886,Z6190,Z1886,Z1886⟩,⟨Z2628,(R Z7015 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z345 87),Z3741,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1193 87),(R (R Z5237 u32 32) u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2055,Z6406,Z2055,Z2055⟩,⟨(R u87 Z2832 87),(R Z7286 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z489,(R (R Z4132 u22 22) u78 78),Z489,Z489⟩,⟨(R Z1358 u94 94),(R (R Z5615 u32 32) u96 96),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2229 107),(R Z6690 u118 118),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2990,(R Z7386 u16 16),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3263,Z7640,(R u1 Z43 1)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R (R Z4584 u32 32) u96 96),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1769,(R Z6016 u118 118),Z1769,Z1769⟩,⟨(R u49 Z2505 49),Z6857,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3525,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1030 92),(R (R Z5019 u32 32) u96 96),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1949,(R Z6248 u16 16),Z1949,Z1949⟩,⟨Z2664,(R Z7065 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R Z378 u16 16),Z3795,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1230 87),(R (R Z5342 u32 32) u96 96),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2078,Z6452,Z2078,Z2078⟩,⟨(R Z2865 u64 64),(R Z7307 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4184 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1401,Z5696,Z1401,Z1401⟩,⟨(R u43 Z2249 43),Z6723,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3045 107),Z7408,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3339,Z7680,(R u1 Z91 1)⟩,⟨(R Z908 u22 22),(R Z4708 u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u107 Z1819 107),Z6074,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2522,(R Z6879 u118 118),Z2522,Z2522⟩⟩,⟨⟨Z283,Z3603,Z283,Z283⟩,⟨Z1077,(R (R (R (R Z5092 u22 22) u32 32) u78 78) u96 96),Z1077,Z1077⟩,⟨Z1976,(R Z6286 u16 16),Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R (R Z7169 u64 64) u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z396,Z3840,Z396,Z396⟩,⟨Z1279,Z5388,Z1279,Z1279⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6506,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2892 u118 118),(R Z7329 u16 16),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4252,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u30 Z1469 30),(R (R Z5757 u32 32) u96 96),(R u30 Z1469 30),(R u30 Z1469 30)⟩,⟨(R u45 Z2312 45),(R Z6766 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R Z7475 u118 118),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u30 Z3176 30),Z7547,(R u1 Z9 1)⟩,⟨(R u109 Z659 109),(R (R Z4474 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,(R (R (R Z5782 u32 32) u96 96) u112 112),Z1572,Z1572⟩,⟨(R u45 Z2335 45),Z6793,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z165,Z3432,(R (R Z7814 u64 64) u118 118),Z165⟩,⟨(R u87 Z969 87),(R (R Z4859 u32 32) u96 96),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1874,(R Z6154 u118 118),Z1874,Z1874⟩,⟨(R u49 Z2579 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z330,Z3682,Z330,Z330⟩,⟨(R u87 Z1181 87),(R Z5158 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2028,Z6370,Z2028,Z2028⟩,⟨Z2816,Z7210,Z2816,Z2816⟩⟩,⟨⟨Z455,(R (R Z4012 u32 32) u96 96),Z455,Z455⟩,⟨(R u30 Z1325 30),(R Z5487 u22 22),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u43 Z2213 43),(R Z6660 u118 118),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z2973 124),(R Z7372 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3237,(R Z7577 u64 64),(R u65 Z30 65)⟩,⟨Z755,(R (R Z4566 u32 32) u96 96),Z755,Z755⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5982,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6822,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z188,Z3495,(R (R Z7845 u64 64) u118 118),Z188⟩,⟨(R u92 Z1017 92),(R (R Z4981 u32 32) u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1890,Z6214,Z1890,Z1890⟩,⟨Z2644,(R Z7026 u64 64),Z2644,Z2644⟩⟩,⟨⟨Z354,Z3760,Z354,Z354⟩,⟨(R u87 Z1197 87),(R (R Z5268 u32 32) u96 96),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2059,Z6426,Z2059,Z2059⟩,⟨Z2841,(R Z7291 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z501,(R Z4146 u78 78),Z501,Z501⟩,⟨(R Z1384 u28 28),(R (R Z5653 u32 32) u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2234 107),(R (R Z6698 u64 64) u118 118),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2999,(R Z7390 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3301 124),Z7667,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4596,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1774,(R Z6026 u64 64),Z1774,Z1774⟩,⟨(R u113 Z2509 113),Z6863,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3550,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1035 92),Z5045,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1956,(R Z6264 u16 16),Z1956,Z1956⟩,⟨(R u124 Z2668 124),Z7101,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z382,Z3813,Z382,Z382⟩,⟨(R u87 Z1237 87),(R (R Z5363 u32 32) u96 96),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2085,Z6470,Z2085,Z2085⟩,⟨Z2873,(R Z7313 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z548 107),Z4206,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z5711 u32 32) u96 96),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u107 Z2272 107),Z6734,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3083 124),Z7428,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3357,(R (R Z7684 u64 64) u118 118),(R u65 Z117 65)⟩,⟨Z926,Z4732,Z926,Z926⟩,⟨Z1833,Z6102,Z1833,Z1833⟩,⟨(R u49 Z2526 49),(R Z6885 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z292,Z3632,Z292,Z292⟩,⟨Z1122,(R (R Z5101 u22 22) u78 78),Z1122,Z1122⟩,⟨Z1987,(R (R Z6292 u16 16) u64 64),Z1987,Z1987⟩,⟨Z2736,(R Z7175 u16 16),Z2736,Z2736⟩⟩,⟨⟨Z400,Z3848,Z400,Z400⟩,⟨Z1287,(R Z5435 u22 22),Z1287,Z1287⟩,⟨Z2155,Z6526,Z2155,Z2155⟩,⟨Z2916,(R Z7336 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u92 Z597 92),Z4280,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u30 Z1475 30),(R (R Z5762 u32 32) u96 96),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u109 Z2316 109),(R Z6773 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3115 45),Z7480,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3205 u118 118),Z7554,(R u1 Z18 1)⟩,⟨(R Z665 u78 78),Z4508,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1591,(R Z5838 u112 112),Z1591,Z1591⟩,⟨(R u45 Z2339 45),Z6799,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z175,Z3451,(R (R Z7829 u64 64) u118 118),Z175⟩,⟨Z986,(R (R (R Z4863 u32 32) u96 96) u112 112),Z986,Z986⟩,⟨Z1878,(R Z6166 u64 64),Z1878,Z1878⟩,⟨(R u113 Z2604 113),(R Z6955 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3708,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1185 87),(R Z5181 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2047,Z6384,Z2047,Z2047⟩,⟨Z2821,Z7242,Z2821,Z2821⟩⟩,⟨⟨Z471,(R (R Z4082 u32 32) u96 96),Z471,Z471⟩,⟨(R u92 Z1336 92),(R (R Z5598 u32 32) u96 96),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2219 43),(R Z6670 u64 64),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2982,(R (R Z7376 u16 16) u64 64),Z2982,Z2982⟩⟩⟩,⟨⟨⟨Z35,Z3242,Z7612,Z35⟩,⟨Z773,(R (R (R Z4572 u32 32) u96 96) u112 112),Z773,Z773⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6002,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6826,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z192,Z3501,(R (R Z7850 u64 64) u118 118),Z192⟩,⟨Z1021,Z5006,Z1021,Z1021⟩,⟨(R u109 Z1918 109),Z6226,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2652 u60 60),(R Z7037 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z360,Z3764,Z360,Z360⟩,⟨Z1201,(R (R (R Z5272 u32 32) u96 96) u112 112),Z1201,Z1201⟩,⟨Z2063,(R Z6434 u118 118),Z2063,Z2063⟩,⟨Z2847,(R Z7296 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4151 u32 32) u78 78) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1389 92),(R (R Z5664 u32 32) u96 96),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2238 107),(R Z6706 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R (R Z7394 u16 16) u64 64) u118 118),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3320,(R Z7672 u64 64),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4624,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1780,(R Z6040 u16 16),Z1780,Z1780⟩,⟨(R u113 Z2513 113),Z6871,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3557,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5079 u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1963,(R Z6272 u16 16),Z1963,Z1963⟩,⟨Z2673,Z7152,Z2673,Z2673⟩⟩,⟨⟨Z386,Z3818,Z386,Z386⟩,⟨Z1246,(R (R Z5373 u32 32) u96 96),Z1246,Z1246⟩,⟨Z2094,(R Z6478 u118 118),Z2094,Z2094⟩,⟨Z2884,(R Z7317 u16 16),Z2884,Z2884⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4214 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1453 92),(R (R Z5716 u32 32) u96 96),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u45 Z2299 45),Z6743,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3090 124),Z7436,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3376,(R Z7711 u64 64),(R u65 Z127 65)⟩,⟨Z930,(R (R Z4774 u32 32) u96 96),Z930,Z930⟩,⟨Z1853,Z6114,Z1853,Z1853⟩,⟨(R u49 Z2530 49),Z6895,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3639,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1142 u94 94),(R (R (R Z5128 u32 32) u78 78) u96 96),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z1993 u118 118),Z6306,(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨(R Z2757 u22 22),(R Z7182 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z404,Z3868,Z404,Z404⟩,⟨Z1301,(R (R (R Z5454 u22 22) u32 32) u96 96),Z1301,Z1301⟩,⟨Z2178,(R Z6616 u118 118),Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R Z7340 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u92 Z605 92),(R (R (R Z4330 u22 22) u32 32) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1515 u94 94),(R (R Z5767 u32 32) u96 96),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2322 109),(R Z6777 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3137 109),(R Z7484 u118 118),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3209 u94 94) u118 118),Z7559,(R u65 Z22 65)⟩,⟨(R Z746 u16 16),(R (R Z4516 u32 32) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1612 87),Z5962,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6803,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨Z179,Z3463,(R Z7836 u64 64),Z179⟩,⟨Z993,(R (R (R Z4911 u32 32) u78 78) u96 96),Z993,Z993⟩,⟨Z1882,Z6178,Z1882,Z1882⟩,⟨(R u113 Z2614 113),(R Z6978 u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z3722,Z341,Z341⟩,⟨(R u87 Z1189 87),Z5197,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2051,Z6392,Z2051,Z2051⟩,⟨(R u87 Z2828 87),Z7278,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z480,Z4108,Z480,Z480⟩,⟨Z1343,(R (R Z5610 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u43 Z2225 43),Z6678,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2986 124),(R (R Z7382 u16 16) u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3258,Z7620,(R u1 Z39 1)⟩,⟨Z808,(R (R Z4576 u32 32) u96 96),Z808,Z808⟩,⟨Z1754,Z6008,Z1754,Z1754⟩,⟨(R u49 Z2492 49),Z6834,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3519,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1026 92),(R (R Z5014 u32 32) u96 96),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u109 Z1931 109),(R Z6238 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2660,(R Z7061 u16 16),Z2660,Z2660⟩⟩,⟨⟨Z369,Z3773,Z369,Z369⟩,⟨(R (R Z1224 u22 22) u23 23),Z5297,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2067,Z6442,Z2067,Z2067⟩,⟨Z2856,(R (R Z7303 u16 16) u118 118),Z2856,Z2856⟩⟩,⟨⟨Z512,(R Z4168 u78 78),Z512,Z512⟩,⟨(R u92 Z1393 92),(R (R Z5668 u32 32) u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2243 43),Z6713,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3037 107),Z7399,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3325,Z7676,(R u65 Z71 65)⟩,⟨(R Z904 u22 22),(R Z4676 u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u43 Z1789 43),Z6056,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),Z6875,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3579,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u87 Z1070 87),(R Z5086 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1967,(R (R Z6278 u16 16) u118 118),Z1967,Z1967⟩,⟨(R u49 Z2682 49),Z7160,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z392,Z3829,Z392,Z392⟩,⟨Z1258,(R (R (R Z5377 u32 32) u96 96) u112 112),Z1258,Z1258⟩,⟨(R Z2100 u112 112),Z6488,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R Z2888 u118 118),(R Z7321 u16 16),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4232,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R u92 Z1460 92) u96 96),(R (R Z5753 u32 32) u96 96),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u45 Z2308 45),Z6758,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7463,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩,⟨⟨⟨Z141,Z3392,(R Z7802 u64 64),Z141⟩,⟨Z934,(R (R (R Z4803 u22 22) u32 32) u96 96),Z934,Z934⟩,⟨Z1862,Z6124,Z1862,Z1862⟩,⟨(R u113 Z2551 113),(R Z6920 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z302,Z3654,Z302,Z302⟩,⟨(R (R Z1146 u94 94) u118 118),(R (R (R Z5148 u32 32) u78 78) u96 96),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z2006,Z6332,Z2006,Z2006⟩,⟨Z2789,(R Z7186 u16 16),Z2789,Z2789⟩⟩,⟨⟨(R u1 Z411 1),Z3881,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1306,(R (R (R Z5466 u22 22) u32 32) u96 96),Z1306,Z1306⟩,⟨Z2201,(R Z6638 u118 118),Z2201,Z2201⟩,⟨Z2952,(R Z7346 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R u92 Z610 92),(R Z4339 u22 22),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u30 Z1525 30),(R (R Z5772 u32 32) u96 96),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u109 Z2326 109),Z6781,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3145 109),Z7496,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3158,(R Z7511 u64 64),(R u1 Z4 1)⟩,⟨(R u45 Z628 45),(R (R Z4432 u32 32) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u32 32),(R (R Z5778 u32 32) u96 96),(R (R u30 (R Z1541 u22 22) 30) u32 32),(R (R u30 (R Z1541 u22 22) 30) u32 32)⟩,⟨(R u45 Z2332 45),Z6790,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z161,Z3415,(R Z7808 u118 118),Z161⟩,⟨(R Z962 u23 23),Z4848,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1869,Z6145,Z1869,Z1869⟩,⟨(R Z2574 u118 118),(R (R Z6928 u16 16) u118 118),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R Z326 u23 23),Z3672,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1178 87),(R (R (R Z5153 u32 32) u78 78) u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2018,Z6352,Z2018,Z2018⟩,⟨(R Z2809 u23 23),Z7197,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z443 65),Z3886,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1316,(R (R (R Z5472 u22 22) u32 32) u96 96),Z1316,Z1316⟩,⟨Z2206,Z6654,Z2206,Z2206⟩,⟨(R Z2970 u60 60),(R Z7351 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3234 u64 64),Z7572,(R u65 Z27 65)⟩,⟨Z751,(R (R Z4556 u32 32) u96 96),Z751,Z751⟩,⟨Z1617,Z5974,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6813,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z185,Z3489,(R Z7842 u64 64),Z185⟩,⟨Z1002,(R (R Z4927 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1887,Z6202,Z1887,Z1887⟩,⟨Z2635,Z7016,Z2635,Z2635⟩⟩,⟨⟨(R u87 Z346 87),Z3756,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1194 87),(R (R Z5248 u32 32) u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2056,Z6418,Z2056,Z2056⟩,⟨(R u87 Z2833 87),(R Z7287 u118 118),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z495,(R Z4140 u78 78),Z495,Z495⟩,⟨Z1360,(R (R Z5616 u32 32) u96 96),Z1360,Z1360⟩,⟨(R u107 Z2230 107),(R Z6692 u118 118),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2991,(R (R Z7387 u16 16) u64 64),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3291 124),Z7660,(R u1 Z44 1)⟩,⟨(R (R Z828 u96 96) u112 112),(R (R Z4586 u32 32) u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1770,Z6018,Z1770,Z1770⟩,⟨(R u113 Z2506 113),Z6858,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3545,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1031,(R (R Z5020 u32 32) u96 96),Z1031,Z1031⟩,⟨Z1950,(R Z6250 u16 16),Z1950,Z1950⟩,⟨(R u124 Z2665 124),(R Z7066 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z379 u16 16),Z3800,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1231 87),Z5346,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2079,Z6464,Z2079,Z2079⟩,⟨(R Z2866 u64 64),(R Z7308 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4188 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1412,(R (R Z5708 u32 32) u96 96),Z1412,Z1412⟩,⟨(R u43 Z2251 43),Z6725,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3079 124),(R Z7410 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3341,(R Z7681 u64 64),(R u1 Z100 1)⟩,⟨Z920,Z4713,Z920,Z920⟩,⟨(R u107 Z1827 107),(R Z6086 u118 118),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2523 49),(R (R Z6880 u64 64) u118 118),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z285,Z3604,Z285,Z285⟩,⟨(R u87 Z1082 87),(R (R Z5094 u22 22) u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1980,(R Z6288 u16 16),Z1980,Z1980⟩,⟨(R u113 Z2720 113),(R Z7172 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z397,Z3842,Z397,Z397⟩,⟨Z1281,Z5401,Z1281,Z1281⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6514,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2893,(R (R Z7331 u16 16) u64 64),Z2893,Z2893⟩⟩,⟨⟨Z593,Z4270,Z593,Z593⟩,⟨(R u30 Z1470 30),(R (R Z5759 u32 32) u96 96),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u109 Z2313 109),(R Z6767 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3099 124),Z7476,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u30 Z3178 30),(R Z7551 u64 64),(R u1 Z11 1)⟩,⟨(R u109 Z660 109),(R (R Z4476 u32 32) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1584,(R (R Z5784 u32 32) u96 96),Z1584,Z1584⟩,⟨(R u45 Z2336 45),Z6794,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z172,Z3433,(R Z7822 u64 64),Z172⟩,⟨(R u87 Z979 87),(R (R Z4860 u32 32) u96 96),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1875,(R Z6156 u118 118),Z1875,Z1875⟩,⟨(R u49 Z2588 49),(R Z6942 u118 118),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z331,Z3684,Z331,Z331⟩,⟨(R u87 Z1182 87),(R (R Z5160 u78 78) u112 112),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2043,Z6372,Z2043,Z2043⟩,⟨(R u87 Z2817 87),(R Z7214 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z459,(R Z4052 u78 78),Z459,Z459⟩,⟨(R u30 Z1326 30),(R Z5504 u22 22),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2214 43),Z6662,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2975 124),(R (R Z7373 u16 16) u118 118),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3238,(R Z7587 u64 64),(R u65 Z31 65)⟩,⟨Z756,(R (R Z4568 u32 32) u96 96),Z756,Z756⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5984,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2456 u64 64),Z6823,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z189,Z3496,(R Z7847 u64 64),Z189⟩,⟨Z1018,Z4985,Z1018,Z1018⟩,⟨(R u45 Z1892 45),(R Z6218 u118 118),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2647,(R Z7031 u118 118),Z2647,Z2647⟩⟩,⟨⟨Z356,Z3761,Z356,Z356⟩,⟨(R u87 Z1198 87),(R (R Z5269 u32 32) u96 96),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2060,Z6428,Z2060,Z2060⟩,⟨Z2843,(R Z7292 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z505,(R Z4148 u78 78),Z505,Z505⟩,⟨(R Z1385 u28 28),Z5656,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2235 107),(R (R Z6700 u64 64) u118 118),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3015 43),(R (R Z7391 u16 16) u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3314 u96 96) u112 112),Z7668,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4600,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1775,Z6032,Z1775,Z1775⟩,⟨(R u113 Z2510 113),Z6864,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z244,Z3551,Z244,Z244⟩,⟨Z1038,(R (R Z5058 u22 22) u78 78),Z1038,Z1038⟩,⟨Z1959,(R Z6266 u16 16),Z1959,Z1959⟩,⟨(R u124 Z2669 124),Z7112,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z383,Z3814,Z383,Z383⟩,⟨Z1239,Z5366,Z1239,Z1239⟩,⟨Z2087,Z6472,Z2087,Z2087⟩,⟨Z2874,(R Z7314 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u107 Z551 107),Z4207,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1447 92),(R (R (R Z5712 u32 32) u96 96) u112 112),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6736,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7429,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3372,(R Z7686 u64 64),(R u65 Z118 65)⟩,⟨Z927,(R (R Z4741 u32 32) u96 96),Z927,Z927⟩,⟨Z1837,(R Z6106 u16 16),Z1837,Z1837⟩,⟨(R u49 Z2527 49),Z6888,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3633,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1124,(R (R (R Z5117 u32 32) u78 78) u96 96),Z1124,Z1124⟩,⟨(R Z1990 u118 118),Z6294,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2745,(R Z7176 u16 16),Z2745,Z2745⟩⟩,⟨⟨Z401,Z3854,Z401,Z401⟩,⟨Z1292,(R Z5439 u22 22),Z1292,Z1292⟩,⟨Z2175,Z6602,Z2175,Z2175⟩,⟨(R u113 Z2921 113),(R Z7337 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u92 Z599 92),Z4292,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1510,(R (R (R Z5763 u32 32) u96 96) u112 112),Z1510,Z1510⟩,⟨(R u109 Z2317 109),(R Z6774 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3117 45),Z7481,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3206 u94 94) u118 118),(R Z7556 u64 64),(R u65 Z19 65)⟩,⟨(R u30 Z688 30),(R (R Z4513 u32 32) u96 96),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u87 Z1609 87),Z5862,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2360 109),Z6800,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z176,Z3452,(R Z7833 u118 118),Z176⟩,⟨Z989,(R (R Z4864 u32 32) u96 96),Z989,Z989⟩,⟨Z1879,(R Z6170 u16 16),Z1879,Z1879⟩,⟨(R u113 Z2605 113),Z6965,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z335,Z3710,Z335,Z335⟩,⟨(R u87 Z1186 87),(R (R Z5185 u78 78) u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2048,(R Z6386 u118 118),Z2048,Z2048⟩,⟨(R u87 Z2822 87),Z7246,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z472,(R (R Z4084 u32 32) u96 96),Z472,Z472⟩,⟨(R u92 Z1337 92),(R Z5603 u112 112),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2222 43),(R Z6672 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2983 124),(R Z7377 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3244,Z7613,(R u1 Z36 1)⟩,⟨Z774,(R (R Z4573 u32 32) u96 96),Z774,Z774⟩,⟨Z1731,Z6005,Z1731,Z1731⟩,⟨(R (R Z2460 u16 16) u64 64),Z6827,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z193,Z3503,(R (R Z7851 u64 64) u118 118),Z193⟩,⟨(R u92 Z1023 92),Z5010,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u109 Z1924 109),(R Z6230 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2653 u60 60),(R Z7056 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z363,Z3765,Z363,Z363⟩,⟨Z1220,(R (R Z5273 u32 32) u96 96),Z1220,Z1220⟩,⟨Z2064,(R Z6436 u118 118),Z2064,Z2064⟩,⟨Z2850,(R Z7299 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z509,(R (R (R Z4152 u32 32) u78 78) u96 96),Z509,Z509⟩,⟨(R u92 Z1390 92),(R (R Z5665 u32 32) u96 96),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2239 107),(R Z6708 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7396 u16 16) u64 64),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3321,Z7673,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4628,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1781,Z6048,Z1781,Z1781⟩,⟨(R u113 Z2514 113),Z6872,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z269,Z3559,Z269,Z269⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5080 u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1964,(R Z6274 u16 16),Z1964,Z1964⟩,⟨(R u124 Z2674 124),(R Z7157 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z388,Z3823,Z388,Z388⟩,⟨(R Z1253 u96 96),(R (R Z5374 u32 32) u96 96),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R Z2096 u112 112),(R Z6480 u118 118),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2885,(R Z7318 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4216 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u124 (R u92 Z1454 92) 124),(R Z5733 u112 112),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u45 Z2300 45),(R Z6747 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7438,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3378,(R Z7723 u118 118),(R u65 Z128 65)⟩,⟨Z931,Z4788,Z931,Z931⟩,⟨Z1856,Z6116,Z1856,Z1856⟩,⟨(R u49 Z2531 49),Z6898,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3641,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1143 u94 94) u118 118),(R (R (R Z5138 u32 32) u78 78) u96 96),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨(R Z1994 u118 118),Z6318,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R Z2759 u22 22),(R Z7183 u16 16),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z405,Z3874,Z405,Z405⟩,⟨Z1302,(R Z5456 u22 22),Z1302,Z1302⟩,⟨Z2197,Z6620,Z2197,Z2197⟩,⟨(R u113 Z2937 113),(R Z7341 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u92 Z607 92),(R (R (R Z4332 u22 22) u32 32) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1516 u94 94),(R (R Z5768 u32 32) u96 96),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2323 109),(R (R Z6778 u16 16) u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3139 109),(R (R Z7485 u64 64) u118 118),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3210 u94 94) u118 118),(R Z7560 u64 64),(R u65 Z23 65)⟩,⟨(R Z747 u16 16),Z4524,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1613 87),(R Z5966 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2382,Z6804,Z2382,Z2382⟩⟩,⟨⟨Z180,Z3464,(R Z7837 u118 118),Z180⟩,⟨Z995,(R Z4914 u78 78),Z995,Z995⟩,⟨Z1883,Z6182,Z1883,Z1883⟩,⟨(R u113 Z2616 113),(R Z6981 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3733,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1190 87),(R (R Z5198 u32 32) u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2052,Z6394,Z2052,Z2052⟩,⟨(R u87 Z2829 87),(R Z7282 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z484,Z4120,Z484,Z484⟩,⟨(R u92 Z1347 92),(R (R Z5611 u32 32) u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2226 107),Z6680,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2987 124),(R Z7383 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3260,(R Z7622 u64 64),(R u1 Z40 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z4581 u32 32) u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1755,Z6010,Z1755,Z1755⟩,⟨(R u49 Z2495 49),(R Z6835 u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3521,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1027,(R (R Z5015 u32 32) u96 96),Z1027,Z1027⟩,⟨Z1939,(R Z6242 u16 16),Z1939,Z1939⟩,⟨Z2661,(R Z7062 u16 16),Z2661,Z2661⟩⟩,⟨⟨Z372,Z3774,Z372,Z372⟩,⟨(R (R (R Z1225 u22 22) u23 23) u32 32),Z5301,(R (R (R Z1225 u22 22) u23 23) u32 32),(R (R (R Z1225 u22 22) u23 23) u32 32)⟩,⟨Z2068,(R Z6446 u64 64),Z2068,Z2068⟩,⟨Z2859,(R Z7304 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4172 u78 78) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1394 92),(R (R Z5670 u32 32) u96 96),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2244 43),(R Z6715 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3041 107),Z7403,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z87,Z3326,(R Z7677 u64 64),Z87⟩,⟨(R Z905 u22 22),Z4680,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u43 Z1792 43),Z6058,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2518 113),Z6876,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3598,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u87 Z1071 87),(R Z5087 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1969,(R (R Z6280 u16 16) u118 118),Z1969,Z1969⟩,⟨(R u49 Z2688 49),(R Z7162 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z393,Z3830,Z393,Z393⟩,⟨Z1261,(R (R Z5378 u32 32) u96 96),Z1261,Z1261⟩,⟨(R Z2101 u112 112),(R Z6490 u64 64),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R Z2889 u118 118),(R Z7324 u16 16),(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R Z587 u16 16),Z4240,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1466,(R (R Z5754 u32 32) u96 96),Z1466,Z1466⟩,⟨(R u45 Z2309 45),Z6759,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3095 124),Z7466,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨Z157,Z3395,Z7803,Z157⟩,⟨Z936,(R Z4805 u22 22),Z936,Z936⟩,⟨Z1863,Z6126,Z1863,Z1863⟩,⟨(R u113 Z2552 113),(R Z6921 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z305,Z3656,Z305,Z305⟩,⟨(R (R Z1147 u94 94) u118 118),(R (R (R Z5149 u32 32) u78 78) u96 96),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z2008,(R Z6334 u118 118),Z2008,Z2008⟩,⟨Z2792,(R (R Z7187 u16 16) u64 64),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,(R (R (R Z5467 u22 22) u32 32) u96 96),Z1307,Z1307⟩,⟨Z2202,(R Z6640 u118 118),Z2202,Z2202⟩,⟨Z2956,(R Z7347 u16 16),Z2956,Z2956⟩⟩,⟨⟨Z613,(R Z4348 u22 22),Z613,Z613⟩,⟨(R u30 Z1526 30),(R (R Z5773 u32 32) u96 96),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u109 Z2327 109),Z6782,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3147 109),Z7505,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u30 Z3165 30),Z7540,(R u1 Z7 1)⟩,⟨(R u45 Z634 45),Z4456,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 (R Z1544 u22 22) 30),(R (R (R Z5779 u32 32) u96 96) u112 112),(R u30 (R Z1544 u22 22) 30),(R u30 (R Z1544 u22 22) 30)⟩,⟨(R u45 Z2333 45),Z6791,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z162,Z3417,Z7809,Z162⟩,⟨(R u87 Z967 87),(R (R Z4849 u32 32) u96 96),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1870,Z6150,Z1870,Z1870⟩,⟨Z2575,(R Z6929 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z328,Z3675,Z328,Z328⟩,⟨(R u87 Z1179 87),(R (R (R Z5155 u32 32) u78 78) u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2020,Z6356,Z2020,Z2020⟩,⟨(R Z2810 u23 23),Z7200,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3979 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1317,(R Z5475 u22 22),Z1317,Z1317⟩,⟨(R u43 Z2210 43),Z6656,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2971,(R (R Z7352 u16 16) u64 64),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3235 u64 64),Z7573,(R u65 Z28 65)⟩,⟨Z752,(R (R Z4560 u32 32) u96 96),Z752,Z752⟩,⟨(R u87 Z1618 87),Z5976,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6816,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z186,Z3491,(R Z7843 u118 118),Z186⟩,⟨Z1005,(R (R Z4942 u32 32) u96 96),Z1005,Z1005⟩,⟨Z1888,Z6206,Z1888,Z1888⟩,⟨Z2638,Z7022,Z2638,Z2638⟩⟩,⟨⟨Z348,Z3758,Z348,Z348⟩,⟨(R u87 Z1195 87),Z5251,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2057,Z6420,Z2057,Z2057⟩,⟨Z2834,(R Z7288 u118 118),Z2834,Z2834⟩⟩,⟨⟨Z499,(R Z4142 u78 78),Z499,Z499⟩,⟨Z1371,Z5641,Z1371,Z1371⟩,⟨(R u107 Z2232 107),(R Z6694 u118 118),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2992,(R (R Z7388 u16 16) u118 118),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3292,Z7661,(R u1 Z45 1)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R (R Z4588 u32 32) u96 96),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1771,Z6020,Z1771,Z1771⟩,⟨(R u113 Z2507 113),(R Z6859 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3546,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1032 92),(R Z5024 u112 112),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1953,(R Z6252 u16 16),Z1953,Z1953⟩,⟨Z2666,(R (R Z7067 u16 16) u64 64),Z2666,Z2666⟩⟩,⟨⟨Z380,Z3810,Z380,Z380⟩,⟨(R u87 Z1233 87),Z5352,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2081,Z6466,Z2081,Z2081⟩,⟨Z2871,(R Z7309 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z545 107),(R Z4196 u22 22),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1441 92),(R (R Z5709 u32 32) u96 96),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 Z2270 107),Z6726,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3080 124),Z7418,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3351,(R Z7682 u118 118),(R u65 Z115 65)⟩,⟨Z921,Z4715,Z921,Z921⟩,⟨(R u107 Z1828 107),Z6094,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2524 49),(R Z6882 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z286,Z3613,Z286,Z286⟩,⟨(R u87 Z1083 87),(R (R Z5096 u22 22) u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1982,(R (R Z6289 u16 16) u64 64),Z1982,Z1982⟩,⟨(R u113 Z2726 113),(R Z7173 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z398,Z3845,Z398,Z398⟩,⟨Z1284,Z5417,Z1284,Z1284⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6518 u118 118),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2898 49),(R Z7332 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4274 u32 32) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u30 Z1471 30),(R (R Z5760 u32 32) u96 96),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2314 109),(R Z6768 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,(R Z7478 u64 64),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3179 u64 64),Z7552,(R u1 Z12 1)⟩,⟨(R u109 Z663 109),Z4480,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1585,(R (R Z5785 u32 32) u96 96),Z1585,Z1585⟩,⟨(R u45 Z2337 45),Z6795,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z173,Z3434,(R Z7823 u118 118),Z173⟩,⟨(R u87 Z980 87),(R (R Z4861 u32 32) u96 96),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1876,Z6160,Z1876,Z1876⟩,⟨(R u113 Z2602 113),Z6947,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3688,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1183 87),(R Z5170 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2044,Z6374,Z2044,Z2044⟩,⟨Z2818,(R Z7234 u118 118),Z2818,Z2818⟩⟩,⟨⟨Z460,(R Z4064 u22 22),Z460,Z460⟩,⟨Z1327,(R (R Z5588 u32 32) u96 96),Z1327,Z1327⟩,⟨(R u43 Z2216 43),Z6664,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z2976 124),(R Z7374 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3239,Z7606,(R u65 Z32 65)⟩,⟨Z758,(R (R (R Z4570 u32 32) u96 96) u112 112),Z758,Z758⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5986,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2457 u16 16),Z6824,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z190,Z3498,(R Z7848 u64 64),Z190⟩,⟨Z1019,(R (R Z4992 u32 32) u96 96),Z1019,Z1019⟩,⟨(R u45 Z1904 45),(R Z6220 u118 118),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2650 u60 60),(R (R Z7033 u64 64) u118 118),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z357,Z3762,Z357,Z357⟩,⟨(R u87 Z1199 87),(R (R Z5270 u32 32) u96 96),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2061,Z6430,Z2061,Z2061⟩,⟨Z2844,(R Z7293 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4149 u32 32) u78 78) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1387 92),Z5657,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2236 107),Z6702,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3018 43),(R (R Z7392 u16 16) u118 118),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,(R Z7669 u118 118),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4608,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1776,Z6034,Z1776,Z1776⟩,⟨(R u113 Z2511 113),Z6869,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3553,Z247,Z247⟩,⟨Z1042,(R (R (R Z5063 u32 32) u78 78) u96 96),Z1042,Z1042⟩,⟨Z1961,(R Z6268 u16 16),Z1961,Z1961⟩,⟨(R u124 Z2671 124),Z7146,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z384,Z3816,Z384,Z384⟩,⟨Z1240,Z5371,Z1240,Z1240⟩,⟨Z2088,Z6474,Z2088,Z2088⟩,⟨Z2875,(R Z7315 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u107 Z554 107),Z4208,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u124 (R u92 Z1448 92) 124),(R (R Z5713 u32 32) u96 96),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u107 Z2277 107),Z6740,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z7430 u118 118),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3373,(R Z7687 u64 64),(R u65 Z125 65)⟩,⟨Z928,(R (R (R Z4758 u32 32) u78 78) u96 96),Z928,Z928⟩,⟨Z1849,(R Z6108 u16 16),Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z6889,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3635,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1127,(R Z5121 u78 78),Z1127,Z1127⟩,⟨Z1991,Z6296,Z1991,Z1991⟩,⟨Z2748,(R Z7177 u16 16),Z2748,Z2748⟩⟩,⟨⟨Z402,Z3861,Z402,Z402⟩,⟨Z1293,(R Z5441 u22 22),Z1293,Z1293⟩,⟨Z2176,Z6606,Z2176,Z2176⟩,⟨(R u113 Z2924 113),(R Z7338 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z602,Z4307,Z602,Z602⟩,⟨(R Z1513 u94 94),(R (R Z5764 u32 32) u96 96),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2320 109),(R (R Z6775 u16 16) u118 118),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3121 45),(R Z7482 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3207 u94 94),(R Z7557 u118 118),(R u65 Z20 65)⟩,⟨(R Z693 u16 16),(R (R Z4514 u32 32) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1610,Z5906,Z1610,Z1610⟩,⟨(R u109 Z2361 109),Z6801,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z177,Z3460,Z7834,Z177⟩,⟨Z990,(R (R Z4866 u32 32) u96 96),Z990,Z990⟩,⟨Z1880,(R Z6172 u16 16),Z1880,Z1880⟩,⟨(R u113 Z2612 113),Z6976,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3716,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1187 87),(R Z5188 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2049,(R Z6388 u118 118),Z2049,Z2049⟩,⟨(R u87 Z2823 87),(R Z7247 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z475,Z4088,Z475,Z475⟩,⟨Z1341,(R (R Z5608 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u43 Z2223 43),(R Z6674 u118 118),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2984 124),(R Z7378 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3246,Z7618,(R u1 Z37 1)⟩,⟨Z775,(R (R Z4574 u32 32) u96 96),Z775,Z775⟩,⟨Z1742,Z6006,Z1742,Z1742⟩,⟨(R u49 Z2490 49),(R Z6828 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z194,Z3506,(R Z7852 u64 64),Z194⟩,⟨(R u92 Z1024 92),(R (R Z5012 u32 32) u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u109 Z1925 109),(R Z6234 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2654 u60 60),(R Z7057 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z365,Z3767,Z365,Z365⟩,⟨(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R Z5275 u32 32) u96 96),(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R Z1222 u22 22) u23 23) u32 32)⟩,⟨Z2065,Z6438,Z2065,Z2065⟩,⟨Z2852,(R Z7301 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R Z510 u78 78),(R Z4156 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1391 92),(R (R Z5666 u32 32) u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2240 107),(R Z6710 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7397 u16 16) u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3322,(R Z7674 u118 118),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4636,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1782,Z6050,Z1782,Z1782⟩,⟨(R u113 Z2515 113),(R Z6873 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3572,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1067 u22 22),(R Z5082 u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1965,(R Z6276 u16 16),Z1965,Z1965⟩,⟨Z2677,Z7158,Z2677,Z2677⟩⟩,⟨⟨Z390,Z3825,Z390,Z390⟩,⟨Z1254,(R (R Z5375 u32 32) u96 96),Z1254,Z1254⟩,⟨(R Z2097 u112 112),Z6484,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2886,(R (R Z7319 u16 16) u64 64),Z2886,Z2886⟩⟩,⟨⟨Z559,Z4220,Z559,Z559⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5737,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2301 45),(R Z6748 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3092 124),Z7442,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3380,(R (R Z7729 u64 64) u118 118),(R u65 Z130 65)⟩,⟨Z932,(R (R Z4789 u32 32) u96 96),Z932,Z932⟩,⟨Z1858,Z6118,Z1858,Z1858⟩,⟨(R u49 Z2532 49),(R Z6917 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3652,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1144 u118 118),(R Z5139 u78 78),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z1995 u118 118),Z6322,(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨(R Z2760 u22 22),(R (R Z7184 u16 16) u118 118),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z406,Z3875,Z406,Z406⟩,⟨Z1304,(R (R (R Z5464 u22 22) u32 32) u96 96),Z1304,Z1304⟩,⟨Z2199,Z6630,Z2199,Z2199⟩,⟨Z2942,(R (R Z7342 u16 16) u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u92 Z608 92),(R Z4337 u22 22),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R Z1517 u94 94),(R (R (R Z5769 u32 32) u96 96) u112 112),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2324 109),Z6779,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3141 109),(R Z7487 u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3211,(R Z7562 u118 118),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),Z4540,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1614,(R Z5968 u16 16),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6805 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z182,Z3465,(R Z7838 u118 118),Z182⟩,⟨Z996,(R Z4915 u78 78),Z996,Z996⟩,⟨Z1884,Z6186,Z1884,Z1884⟩,⟨(R u113 Z2617 113),Z7010,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3735,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1191 87),(R (R (R Z5212 u22 22) u32 32) u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2053,(R Z6398 u64 64),Z2053,Z2053⟩,⟨Z2830,(R Z7283 u118 118),Z2830,Z2830⟩⟩,⟨⟨Z485,(R Z4124 u78 78),Z485,Z485⟩,⟨(R u92 Z1348 92),(R (R (R Z5612 u32 32) u96 96) u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2227 107),Z6682,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2988 124),(R (R Z7384 u16 16) u118 118),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3261,(R Z7626 u64 64),(R u1 Z41 1)⟩,⟨(R (R Z825 u78 78) u112 112),(R (R Z4582 u32 32) u96 96),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1756,Z6012,Z1756,Z1756⟩,⟨(R u49 Z2496 49),Z6837,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3522,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1028,(R (R (R Z5016 u32 32) u96 96) u112 112),Z1028,Z1028⟩,⟨Z1943,(R Z6244 u16 16),Z1943,Z1943⟩,⟨(R u124 Z2662 124),(R Z7063 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z375 u16 16),Z3793,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1226 u23 23) u32 32),(R (R (R Z5317 u22 22) u32 32) u96 96),(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨Z2069,(R Z6448 u64 64),Z2069,Z2069⟩,⟨(R Z2861 u64 64),(R Z7305 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4176 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 Z1395 92),(R (R Z5671 u32 32) u96 96),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2246 43),Z6717,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3042 107),Z7405,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z88,Z3327,(R Z7678 u118 118),Z88⟩,⟨(R Z906 u22 22),Z4692,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u107 Z1815 107),Z6070,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2520 113),(R Z6877 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z276,Z3601,Z276,Z276⟩,⟨(R u87 Z1072 87),(R (R Z5089 u22 22) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1970,(R Z6284 u16 16),Z1970,Z1970⟩,⟨(R u49 Z2694 49),(R Z7166 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z394,Z3831,Z394,Z394⟩,⟨Z1275,(R (R Z5380 u32 32) u96 96),Z1275,Z1275⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6492 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2890 u118 118),(R Z7326 u16 16),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4246,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u30 Z1467 30),(R (R Z5755 u32 32) u96 96),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2310 45),(R Z6764 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 (R u92 Z3096 92) 124),(R Z7467 u64 64),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨Z158,Z3397,(R Z7804 u118 118),Z158⟩,⟨(R Z957 u23 23),(R (R Z4828 u32 32) u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1864,Z6138,Z1864,Z1864⟩,⟨(R u113 Z2556 113),(R Z6924 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z309,Z3660,Z309,Z309⟩,⟨(R u87 Z1175 87),(R (R (R Z5150 u32 32) u78 78) u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2009,Z6338,Z2009,Z2009⟩,⟨Z2795,Z7191,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1312 30),(R (R (R (R Z5468 u22 22) u32 32) u96 96) u112 112),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2203,Z6642,Z2203,Z2203⟩,⟨Z2965,(R Z7348 u16 16),Z2965,Z2965⟩⟩,⟨⟨Z618,(R Z4355 u22 22),Z618,Z618⟩,⟨(R u30 Z1529 30),(R (R (R Z5774 u32 32) u96 96) u112 112),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u109 Z2328 109),Z6785,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3150 109),Z7506,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u30 Z3167 30),Z7541,(R u1 Z8 1)⟩,⟨(R u109 Z657 109),Z4468,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R u30 (R Z1545 u22 22) 30) u32 32),(R (R (R Z5781 u32 32) u96 96) u112 112),(R (R u30 (R Z1545 u22 22) 30) u32 32),(R (R u30 (R Z1545 u22 22) 30) u32 32)⟩,⟨(R u45 Z2334 45),(R Z6792 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z164,Z3418,(R Z7811 u64 64),Z164⟩,⟨(R u87 Z968 87),Z4858,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1873,Z6152,Z1873,Z1873⟩,⟨(R u49 Z2576 49),(R Z6930 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3680,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1180 87),(R (R (R Z5156 u32 32) u78 78) u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2021,Z6358,Z2021,Z2021⟩,⟨Z2815,(R Z7201 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4010 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1324 30),(R Z5484 u22 22),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2212 43),(R Z6658 u118 118),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2972 u60 60),(R Z7371 u16 16),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3236 u64 64),Z7575,(R u65 Z29 65)⟩,⟨Z753,(R (R Z4564 u32 32) u96 96),Z753,Z753⟩,⟨(R Z1621 u96 96),Z5978,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6821,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z187,Z3493,(R Z7844 u118 118),Z187⟩,⟨Z1008,(R (R (R Z4956 u22 22) u32 32) u96 96),Z1008,Z1008⟩,⟨Z1889,Z6210,Z1889,Z1889⟩,⟨Z2641,Z7024,Z2641,Z2641⟩⟩,⟨⟨Z353,Z3759,Z353,Z353⟩,⟨(R u87 Z1196 87),(R (R Z5258 u32 32) u96 96),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2058,Z6422,Z2058,Z2058⟩,⟨Z2840,(R (R Z7289 u64 64) u118 118),Z2840,Z2840⟩⟩,⟨⟨Z500,(R Z4144 u78 78),Z500,Z500⟩,⟨(R Z1383 u28 28),(R Z5645 u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2233 107),(R Z6696 u118 118),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2997,(R Z7389 u16 16),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3295 124),Z7662,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4592,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1772,Z6022,Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z6860,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3547,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1033 92),Z5032,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1955,(R Z6262 u16 16),Z1955,Z1955⟩,⟨Z2667,Z7090,Z2667,Z2667⟩⟩,⟨⟨Z381,Z3811,Z381,Z381⟩,⟨(R u87 Z1234 87),(R (R Z5353 u32 32) u96 96),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2082,Z6469,Z2082,Z2082⟩,⟨Z2872,(R Z7312 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z547 107),Z4204,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1442 92),(R (R Z5710 u32 32) u96 96),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6732 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7423,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3355,(R Z7683 u118 118),(R u65 Z116 65)⟩,⟨Z922,Z4716,Z922,Z922⟩,⟨(R u107 Z1830 107),(R Z6098 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2525 49),(R Z6883 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z289,Z3620,Z289,Z289⟩,⟨Z1093,(R (R Z5098 u22 22) u78 78),Z1093,Z1093⟩,⟨Z1984,(R (R Z6290 u16 16) u64 64),Z1984,Z1984⟩,⟨(R Z2731 u118 118),(R Z7174 u16 16),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z399,Z3847,Z399,Z399⟩,⟨Z1286,(R (R (R Z5433 u22 22) u32 32) u96 96),Z1286,Z1286⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6524,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7335 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z596,(R (R Z4276 u32 32) u96 96),Z596,Z596⟩,⟨(R u30 Z1474 30),(R (R Z5761 u32 32) u96 96),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u109 Z2315 109),(R Z6771 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3108 45),(R Z7479 u118 118),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3185,(R Z7553 u118 118),(R u1 Z16 1)⟩,⟨(R u109 Z664 109),Z4492,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1588,(R (R Z5788 u32 32) u96 96),Z1588,Z1588⟩,⟨(R u45 Z2338 45),Z6798,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z174,Z3439,(R Z7827 u118 118),Z174⟩,⟨(R u87 Z981 87),(R (R Z4862 u32 32) u96 96),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1877,Z6162,Z1877,Z1877⟩,⟨(R u113 Z2603 113),Z6954,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z333,Z3707,Z333,Z333⟩,⟨(R u87 Z1184 87),(R (R Z5173 u78 78) u112 112),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2046,Z6382,Z2046,Z2046⟩,⟨(R u87 Z2820 87),Z7240,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z470,Z4076,Z470,Z470⟩,⟨(R u92 Z1335 92),Z5592,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2218 43),Z6666,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2979,(R Z7375 u16 16),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3241,(R Z7611 u64 64),(R u65 Z34 65)⟩,⟨Z772,(R (R (R Z4571 u32 32) u96 96) u112 112),Z772,Z772⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5998,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6825 u118 118),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z191,Z3500,(R Z7849 u118 118),Z191⟩,⟨(R u92 Z1020 92),(R (R Z5002 u32 32) u96 96),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1913,Z6222,Z1913,Z1913⟩,⟨Z2651,(R Z7036 u64 64),Z2651,Z2651⟩⟩,⟨⟨Z359,Z3763,Z359,Z359⟩,⟨(R u87 Z1200 87),(R (R Z5271 u32 32) u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2062,Z6432,Z2062,Z2062⟩,⟨Z2846,(R Z7295 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4150 u32 32) u78 78) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1388 92),(R (R Z5663 u32 32) u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2237 107),(R Z6705 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3019 43),(R (R Z7393 u16 16) u118 118),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,Z7670,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4616,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1779,(R Z6038 u16 16),Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R Z6870 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z262,Z3555,Z262,Z262⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R (R Z5078 u32 32) u78 78) u96 96),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1962,(R Z6270 u16 16),Z1962,Z1962⟩,⟨(R u124 Z2672 124),(R Z7151 u64 64),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z385,Z3817,Z385,Z385⟩,⟨Z1243,Z5372,Z1243,Z1243⟩,⟨Z2091,Z6476,Z2091,Z2091⟩,⟨Z2883,(R (R Z7316 u16 16) u118 118),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z556 107),Z4212,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z5715 u32 32) u96 96),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6742,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3089 124),(R Z7433 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3375,Z7710,(R u65 Z126 65)⟩,⟨Z929,(R Z4766 u78 78),Z929,Z929⟩,⟨Z1850,Z6110,Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z6893,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z296,Z3637,Z296,Z296⟩,⟨Z1133,(R Z5127 u78 78),Z1133,Z1133⟩,⟨(R Z1992 u118 118),Z6298,(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨(R Z2756 u22 22),(R Z7180 u16 16),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z403,Z3866,Z403,Z403⟩,⟨Z1299,(R (R (R Z5444 u22 22) u32 32) u96 96),Z1299,Z1299⟩,⟨Z2177,Z6610,Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R (R Z7339 u16 16) u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4324 u22 22),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R Z1514 u94 94),(R (R Z5766 u32 32) u96 96),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2321 109),(R Z6776 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3134 109),(R Z7483 u118 118),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3208 u94 94) u118 118),Z7558,(R u65 Z21 65)⟩,⟨Z724,(R (R Z4515 u32 32) u96 96),Z724,Z724⟩,⟨Z1611,Z5954,Z1611,Z1611⟩,⟨(R u109 Z2363 109),(R Z6802 u118 118),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z178,Z3462,Z7835,Z178⟩,⟨Z992,(R (R Z4867 u32 32) u96 96),Z992,Z992⟩,⟨Z1881,Z6174,Z1881,Z1881⟩,⟨(R u113 Z2613 113),Z6977,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3719,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1188 87),Z5196,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2050,Z6390,Z2050,Z2050⟩,⟨Z2827,(R Z7271 u64 64),Z2827,Z2827⟩⟩,⟨⟨Z478,Z4092,Z478,Z478⟩,⟨Z1342,(R (R Z5609 u32 32) u96 96),Z1342,Z1342⟩,⟨(R u43 Z2224 43),(R Z6676 u118 118),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2985 124),(R Z7381 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3248,(R Z7619 u118 118),(R u1 Z38 1)⟩,⟨Z776,(R (R Z4575 u32 32) u96 96),Z776,Z776⟩,⟨Z1743,Z6007,Z1743,Z1743⟩,⟨(R u49 Z2491 49),Z6833,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3517,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1025,(R (R Z5013 u32 32) u96 96),Z1025,Z1025⟩,⟨(R u109 Z1930 109),(R Z6236 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2659 124),(R Z7060 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z366,Z3769,Z366,Z366⟩,⟨(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R Z5276 u32 32) u96 96),(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R (R Z1223 u22 22) u23 23) u32 32)⟩,⟨Z2066,Z6440,Z2066,Z2066⟩,⟨Z2853,(R Z7302 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R Z511 u78 78),(R Z4166 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1392 92),(R (R (R Z5667 u32 32) u96 96) u112 112),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2241 107),(R Z6712 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7398,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3324,Z7675,(R u65 Z70 65)⟩,⟨Z883,Z4648,Z883,Z883⟩,⟨Z1784,Z6054,Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R Z6874 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3575,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1068 u23 23),(R Z5084 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1966,(R (R Z6277 u16 16) u118 118),Z1966,Z1966⟩,⟨Z2681,(R Z7159 u118 118),Z2681,Z2681⟩⟩,⟨⟨Z391,Z3826,Z391,Z391⟩,⟨Z1255,(R (R Z5376 u32 32) u96 96),Z1255,Z1255⟩,⟨(R Z2099 u112 112),Z6486,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R Z2887 u118 118),(R Z7320 u16 16),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z565,Z4224,Z565,Z565⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z5745 u112 112),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u45 Z2306 45),Z6750,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7443 u64 64),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨Z139,Z3390,Z7798,Z139⟩,⟨Z933,Z4791,Z933,Z933⟩,⟨Z1859,Z6120,Z1859,Z1859⟩,⟨(R u113 Z2550 113),(R Z6918 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3653,Z300,Z300⟩,⟨(R (R Z1145 u94 94) u118 118),(R Z5146 u78 78),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1996,Z6330,Z1996,Z1996⟩,⟨Z2787,(R Z7185 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),Z3880,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1305,(R (R (R Z5465 u22 22) u32 32) u96 96),Z1305,Z1305⟩,⟨Z2200,Z6634,Z2200,Z2200⟩,⟨Z2946,(R Z7345 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z609,(R Z4338 u22 22),Z609,Z609⟩,⟨Z1518,(R (R Z5770 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u109 Z2325 109),Z6780,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3143 109),(R Z7488 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3229,(R (R Z7563 u64 64) u118 118),(R u65 Z25 65)⟩,⟨(R Z749 u16 16),Z4548,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1615 87),Z5970,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6811,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z183,Z3467,(R (R Z7839 u64 64) u118 118),Z183⟩,⟨Z999,(R Z4919 u78 78),Z999,Z999⟩,⟨Z1885,Z6188,Z1885,Z1885⟩,⟨Z2626,Z7011,Z2626,Z2626⟩⟩,⟨⟨Z344,Z3737,Z344,Z344⟩,⟨(R u87 Z1192 87),(R Z5214 u22 22),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2054,Z6402,Z2054,Z2054⟩,⟨(R u87 Z2831 87),Z7285,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z488,(R Z4128 u78 78),Z488,Z488⟩,⟨Z1353,(R (R Z5613 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u107 Z2228 107),(R Z6686 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2989,(R Z7385 u16 16),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3262,Z7638,(R u1 Z42 1)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (R Z4583 u32 32) u96 96),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1768,(R Z6014 u118 118),Z1768,Z1768⟩,⟨(R u49 Z2499 49),Z6856,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3524,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1029 92),(R (R Z5017 u32 32) u96 96),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1946,(R Z6246 u16 16),Z1946,Z1946⟩,⟨(R u124 Z2663 124),(R (R Z7064 u16 16) u118 118),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z377 u16 16),Z3794,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1228 87),(R Z5319 u22 22),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2076,Z6450,Z2076,Z2076⟩,⟨(R Z2864 u64 64),(R (R Z7306 u16 16) u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4183 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1397,Z5692,Z1397,Z1397⟩,⟨(R u43 Z2247 43),Z6719,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3044 107),Z7406,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3328,Z7679,(R u1 Z89 1)⟩,⟨Z907,(R Z4704 u112 112),Z907,Z907⟩,⟨(R u107 Z1818 107),Z6072,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),(R Z6878 u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z277,Z3602,Z277,Z277⟩,⟨Z1076,(R (R Z5090 u22 22) u78 78),Z1076,Z1076⟩,⟨Z1973,(R Z6285 u16 16),Z1973,Z1973⟩,⟨(R u113 Z2718 113),(R Z7167 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z395,Z3837,Z395,Z395⟩,⟨Z1276,(R (R Z5381 u32 32) u96 96),Z1276,Z1276⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6502,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2891,(R Z7327 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4248,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u30 Z1468 30),(R (R (R Z5756 u32 32) u96 96) u112 112),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2311 45),(R Z6765 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7474,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩⟩,⟨⟨⟨Z159,Z3399,Z7805,Z159⟩,⟨(R Z958 u23 23),Z4838,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1866,Z6140,Z1866,Z1866⟩,⟨(R u113 Z2557 113),(R Z6926 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z315,Z3670,Z315,Z315⟩,⟨(R u87 Z1176 87),(R (R (R Z5151 u32 32) u78 78) u96 96),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2012,(R Z6346 u64 64),Z2012,Z2012⟩,⟨Z2801,Z7194,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z437 65),Z3884,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1313 30),(R (R (R Z5469 u22 22) u32 32) u96 96),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2204,Z6646,Z2204,Z2204⟩,⟨Z2966,(R (R Z7349 u16 16) u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u45 Z622 45),(R Z4356 u22 22),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u30 Z1538 30),(R (R Z5775 u32 32) u96 96),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u45 Z2330 45),Z6787,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3151 109),Z7507,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37475 ok37475)
