import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s36408 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 8707718984583891894322) (lf 57349)) (node (lf 3557105701) (lf 711647907975233552) (lf 3557105701) (lf 3557105701)) (node (lf 140750441922748) (lf 756691607138664478) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925283) (lf 1153052360651571310) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499207) (lf 3375457) (lf 110510650499207) (lf 110510650499207)) (node (lf 7315169293) (lf 783709901133414424) (lf 7315169293) (lf 7315169293)) (node (lf 13893197963) (lf 810740300225347624) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 127552744914956) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911367) (lf 954852741401444376) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325524299797) (lf 7600959361861928157208) (lf 64325524299797) (lf 64325524299797)) (node (lf 7583965201) (lf 864791192066850870) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107241) (lf 1098959680723943444) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159251) (lf 92369916493864) (lf 12282159251) (lf 12282159251)) (node (lf 16845889715) (lf 864790088797028380) (lf 16845889715) (lf 16845889715)) (node (lf 991321) (lf 1062965520469164052) (lf 991321) (lf 991321)) (node (lf 17114816755) (lf 129753781469226) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1335443) (lf 3211559) (lf 1153055653616320568) (lf 1335443)) (node (lf 100617059377319) (lf 6641539514444890226704) (lf 100617059377319) (lf 100617059377319)) (node (lf 112713432342661) (lf 9371756724247253647390) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 6936714436824497684488) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454317793297612932) (lf 3506545) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142328850567594819598) (lf 7084261376612771282968) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886871693) (lf 1080956277868068904) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218402152652) (lf 9003074034455920082956) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5435957263) (lf 105557411520540) (lf 5435957263) (lf 5435957263)) (node (lf 34638441930803) (lf 9371873814539030609944) (lf 34638441930803) (lf 34638441930803)) (node (lf 1080978823225868432) (lf 918839885421969472) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 111830139851395719213236274) (lf 97867541135396) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 118757524684948) (lf 918841539252813888) (lf 118757524684948) (lf 118757524684948)) (node (lf 8389107765) (lf 100063880069148) (lf 8389107765) (lf 8389107765)) (node (lf 12765696388744587329562) (lf 1098994318696153126) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 14093889002893577470014) (lf 134152364916786) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 9445804926912800079934) (lf 11074084997)) (node (lf 31338833174565) (lf 783705508053106704) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503843527) (lf 9371810767442782191646) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 140746616209416) (lf 15638257831) (lf 15638257831))) (node (node (lf 5167521805) (lf 3539325) (lf 5167521805) (lf 5167521805)) (node (lf 11289920813158069854242) (lf 7822203197156533583896) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 8707854109071898083468) (lf 1080959576402952238) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192090799) (lf 8707709957593427836942) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 10939760668) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 900806791724777500) (lf 31339772813353) (lf 31339772813353)) (node (lf 134705007206549) (lf 8855355999663247949896) (lf 134705007206549) (lf 134705007206549)) (node (lf 112434676543674628493180980) (lf 846766893926121508) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 4228112407) (lf 1144024269602144328) (lf 4228112407) (lf 4228112407)) (node (lf 12953575607) (lf 1144024264971190300) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 15571083368) (lf 1810525) (lf 1810525)) (node (lf 8658083965) (lf 134153036005436) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 13355786375) (lf 13355786375)) (node (lf 1044928033423917192) (lf 9371810759746200797200) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035269) (lf 954849990474891294) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404841) (lf 6936642381429482881036) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43433863667727) (lf 107212048367632) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638579221) (lf 7379517368183718068248) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092016033906830) (lf 900818889574252596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762097385646) (lf 9932570644) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108257235077) (lf 927848736225869854) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524816023577) (lf 1080956277062172700) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728711) (lf 122604673761288) (lf 1728711) (lf 1728711)) (node (lf 17114783927) (lf 127554489745446) (lf 17114783927) (lf 17114783927))) (node (node (lf 4362313753) (lf 139651063988344) (lf 4362313753) (lf 4362313753)) (node (lf 105015642808479) (lf 131949449314332) (lf 105015642808479) (lf 105015642808479)) (node (lf 1056849) (lf 140752454680632) (lf 1056849) (lf 1056849)) (node (lf 8658034753) (lf 134155988795496) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 936852081955274808) (lf 1106053)) (node (lf 125906229436549) (lf 819734300642738192) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 783713204634501150) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 5460866824533992112136) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84122371432581) (lf 3490145) (lf 84122371432581) (lf 84122371432581)) (node (lf 1433647) (lf 900803493189877784) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 7379562412976084877352) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 140746884644876) (lf 16846250155) (lf 16846250155))) (node (node (lf 6420178585566483398790) (lf 107212585271320) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915996995749) (lf 900803496679899160) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912858316945) (lf 100063880609846) (lf 114912858316945) (lf 114912858316945)) (node (lf 141303419363537) (lf 9445579723841686962196) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 6715326495144419672198) (lf 878307492130979886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16845791403) (lf 954862082686615580) (lf 16845791403) (lf 16845791403)) (node (lf 14564368585) (lf 14966620196) (lf 14564368585) (lf 14564368585)) (node (lf 2056427) (lf 9445534699940041080874) (lf 2056427) (lf 2056427)))) (node (node (node (lf 872488965) (lf 3522861) (lf 8560172059089269456956) (lf 872488965)) (node (lf 127005875314855) (lf 7526983229984559317008) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289221) (lf 7822239229252087496734) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 6936723444023752441864) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904783) (lf 7822131139562495524888) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306960662733) (lf 1144006672785571880) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307833233612) (lf 90169483231246) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 5435957257) (lf 109962102112284) (lf 5435957257) (lf 5435957257)) (node (lf 93696104730989123407855638) (lf 9371900836136794882072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728707) (lf 927847084676726848) (lf 1728707) (lf 1728707)) (node (lf 16846348531) (lf 107763145932836) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671579283) (lf 1080969474624847936) (lf 10671579283) (lf 10671579283)) (node (lf 12886450356) (lf 927847081589604380) (lf 12886450356) (lf 12886450356)) (node (lf 2056413) (lf 1153044111562899498) (lf 2056413) (lf 2056413)) (node (lf 141304358985919) (lf 13153894456) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 9445831951809099235396) (lf 13221601413)) (node (lf 57728185999399) (lf 810727105817378832) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 900806795214782494) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 1152996279987929096) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787525) (lf 3441023) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282405043) (lf 9371729699350954491928) (lf 12282405043) (lf 12282405043)) (node (lf 12322785372643846045710) (lf 7084369478396991160372) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 140203907735759) (lf 6567779561946705330196) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 756694358199435294) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 1080950779503951900) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406036) (lf 1080980466855444564) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706416615604) (lf 1098968476816965668) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 105014032031887) (lf 112163273277516) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691372719) (lf 112158239719452) (lf 106115691372719) (lf 106115691372719)) (node (lf 761885) (lf 15973736558) (lf 761885) (lf 761885)) (node (lf 70927023808577) (lf 114362363281476) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11208417415) (lf 3375445) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 8855355968876922372112) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035209) (lf 1080950780309930014) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 8707601870102859120652) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 87420906365067) (lf 83567380234264) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325524299827) (lf 8855256894083166552088) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436465225) (lf 927840487606960180) (lf 5436465225) (lf 5436465225)) (node (lf 70926084202605) (lf 127553281785876) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 954846693886673028) (lf 89620801847326) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94300641436780481642561560) (lf 810743593928343580) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 2023647) (lf 1004392886252634124) (lf 2023647) (lf 2023647)) (node (lf 70926621122665) (lf 1044926379994841126) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 204817) (lf 6198790635077291409424) (lf 204817) (lf 204817)) (node (lf 9371810785588483047582) (lf 139646433427484) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 106994141370981130044981282) (lf 1062965523153518652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249059008) (lf 140753327095916) (lf 17249059008) (lf 17249059008))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 1062953972912341048) (lf 1597573)) (node (lf 8412526037914533249156) (lf 927820693310242832) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 7084360459103108497438) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 7231754255613330292744) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187370117) (lf 3309929) (lf 110511187370117) (lf 110511187370117)) (node (lf 34637770743823) (lf 1080947480969052184) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114947140) (lf 9371810772940340330536) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501035) (lf 1098955282677432332) (lf 8389501035) (lf 8389501035))) (node (node (lf 7600842271574581174406) (lf 92369915805724) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103915996881045) (lf 8855355973274968883224) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579145) (lf 7822320312737077985344) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314385) (lf 9445804903823055896596) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3825410069) (lf 107214464319540) (lf 3825410069) (lf 3825410069)) (node (lf 1126004373065121946) (lf 1144013269854748700) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 761931) (lf 1044957720103157796) (lf 761931) (lf 761931)) (node (lf 68727329366077) (lf 9445615764733333897258) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 9002947960054632546364) (lf 1409392645)) (node (lf 127005338427527) (lf 711647914015047696) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670170696942895236) (lf 9371765731446508404766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 765686707202113544) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476787339) (lf 3506553) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746023) (lf 9371657641756916432920) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793800333) (lf 7822284274044454305838) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574823) (lf 107761669537806) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 114908697043081) (lf 113260637044764) (lf 114908697043081) (lf 114908697043081)) (node (lf 135801968418983) (lf 83571206193176) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 954868682440998976) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 130852890460196) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 107215269625920) (lf 1269899) (lf 1269899)) (node (lf 35738356146207) (lf 105561438289948) (lf 35738356146207) (lf 35738356146207)) (node (lf 1826971) (lf 1826872) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106334) (lf 16375513144) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 9445831958406169002064) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 819734305072136208) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 918821193455861790) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 8707709954294892953608) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112159850864778) (lf 878285499884830736) (lf 112159850864778) (lf 112159850864778)) (node (lf 133602810945683) (lf 7527082313574408159256) (lf 133602810945683) (lf 133602810945683)) (node (lf 131405666967695) (lf 819754096549871668) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773485231) (lf 9002749779680795328532) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801187861) (lf 810737553727979550) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136281) (lf 783718697226534940) (lf 66524279136281) (lf 66524279136281)) (node (lf 974937) (lf 1144030862041382996) (lf 974937) (lf 974937)) (node (lf 134705476960436) (lf 9445579732637779984420) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 999903581552427150) (lf 116561319788628) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200686117039) (lf 1080977167783411740) (lf 140200686117039) (lf 140200686117039)) (node (lf 8389369933) (lf 122607492333618) (lf 8389369933) (lf 8389369933)) (node (lf 70926889590897) (lf 140750642741316) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 40134926016521) (lf 3490133) (lf 40134926016521) (lf 40134926016521)) (node (lf 4093992997) (lf 1080943083460100112) (lf 4093992997) (lf 4093992997)) (node (lf 8560262138234951729288) (lf 1144001175227432990) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8855486620552901755048) (lf 93467883945996) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 96216999387271) (lf 878294296514854936) (lf 96216999387271) (lf 96216999387271)) (node (lf 33538930286629) (lf 7379562404179991855128) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843434513) (lf 1080962874937835572) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084186217) (lf 140747421515796) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 954862087250813060) (lf 1144021518340046878) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16845889725) (lf 918829986595848220) (lf 16845889725) (lf 16845889725)) (node (lf 2023575) (lf 950367282910494732) (lf 2023575) (lf 2023575)) (node (lf 66527500640313) (lf 9445579733737291612198) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 319523) (lf 7379382255796850196496) (lf 319523) (lf 319523)) (node (lf 4362592313) (lf 6715371534432717832222) (lf 4362592313) (lf 4362592313)) (node (lf 1876163) (lf 1099000917242314812) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 846774590507515954) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 1098992666072973368) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 79173158928400) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 7822230222052832739358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 6272559592575707807752) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261243017) (lf 3375473) (lf 110512261243017) (lf 110512261243017)) (node (lf 61027123585063) (lf 6198817661073102192664) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306155323595) (lf 9371864816135868874792) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389501029) (lf 8707709956493916209164) (lf 8389501029) (lf 8389501029))) (node (node (lf 1140973581) (lf 98966985670684) (lf 1140973581) (lf 1140973581)) (node (lf 846776247694688404) (lf 7822347312344609701912) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1080978823360118984) (lf 9371846814931498893376) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1153054011731804368) (lf 8560036937906308562980) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 84122774184073) (lf 100066497888310) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575925) (lf 927841584031383580) (lf 4362575925) (lf 4362575925)) (node (lf 679963) (lf 14966636582) (lf 679963) (lf 679963)) (node (lf 114852675792889672121417788) (lf 11945836594) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630683653) (lf 3178809) (lf 9003074060844199149628) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 756683910288834576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528711) (lf 7822284265248361283614) (lf 4899528711) (lf 4899528711)) (node (lf 7449927719) (lf 114358336749576) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 6641611576436974796824) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8117504253868195217548) (lf 9371810776238875213870) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438094895) (lf 130851414065166) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114358941237388) (lf 131952334995484) (lf 114358941237388) (lf 114358941237388)) (node (lf 1107986125593821334) (lf 783713199668314140) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134705007239381) (lf 9372026958916594040896) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727597867061) (lf 6936777502612443775012) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 33537050976269) (lf 927851487487967304) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216672815) (lf 954873077803057180) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056395) (lf 14966882372) (lf 2056395) (lf 2056395)) (node (lf 9408965512754617893054) (lf 114361826410556) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 9445831971600308535400) (lf 2617368583)) (node (lf 128104447402121) (lf 7822284257551779889168) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135164195684672269221896) (lf 927828392710619166) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751456828358694338600) (lf 9445669789237164769288) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 25840603766799) (lf 864780748316999696) (lf 25840603766799) (lf 25840603766799)) (node (lf 8929043885775664726162) (lf 810731503863889944) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092566125297862) (lf 864790092555223092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762366017742) (lf 93468420816916) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 99516071190675) (lf 864780749256523806) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524279119913) (lf 900812289282998300) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827033) (lf 139646433460344) (lf 1827033) (lf 1827033)) (node (lf 8523800631) (lf 93469628776486) (lf 8523800631) (lf 8523800631))) (node (node (lf 253981) (lf 131954482577520) (lf 253981) (lf 253981)) (node (lf 17114325175) (lf 1080980466318344220) (lf 17114325175) (lf 17114325175)) (node (lf 14832795852) (lf 1153044112099770418) (lf 14832795852) (lf 14832795852)) (node (lf 70926889525313) (lf 134154378182736) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 79791760605869320014209030) (lf 3424599) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7315365931) (lf 1143993478646005776) (lf 7315365931) (lf 7315365931)) (node (lf 99740291179273090748661770) (lf 783718702192640040) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960491) (lf 103363488743436) (lf 7449960491) (lf 7449960491))) (node (node (lf 113811198713999) (lf 819744752580083736) (lf 113811198713999) (lf 113811198713999)) (node (lf 64325255864357) (lf 8855301930079440338968) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418129) (lf 7527136373262611120182) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577380161132323242088) (lf 9002812830075578630164) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10671562903) (lf 878307491728326696) (lf 10671562903) (lf 10671562903)) (node (lf 12684976283) (lf 95665565057052) (lf 12684976283) (lf 12684976283)) (node (lf 5973385289) (lf 14161133582) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445145505848) (lf 104465013653546) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1368227) (lf 8855121781696298680336) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705601592) (lf 7600815249972386922526) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892547) (lf 1153037516237963332) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 1153019369732112434) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90119) (lf 3326221) (lf 9002947954557074407474) (lf 90119)) (node (lf 88255274414891845003001860) (lf 756683904920027152) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441922748) (lf 9371702681051725103134) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 1153052361456877678) (lf 1990851) (lf 1990851))) (node (node (lf 92919001325703) (lf 3408225) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315365901) (lf 810731499300290584) (lf 7315365901) (lf 7315365901)) (node (lf 15772246155) (lf 9371756729744811786280) (lf 15772246155) (lf 15772246155)) (node (lf 16846282987) (lf 129751768203276) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955783) (lf 954870333587488792) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987297813) (lf 7822320290746845429784) (lf 64324987297813) (lf 64324987297813)) (node (lf 101553901283135817486237712) (lf 864791192335286326) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419363565) (lf 1153002877057695764) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671546503) (lf 107213659013160) (lf 10671546503) (lf 10671546503)) (node (lf 12819194011) (lf 900818886352863260) (lf 12819194011) (lf 12819194011)) (node (lf 729113) (lf 1098994317488193556) (lf 729113) (lf 729113)) (node (lf 17114816747) (lf 130853293113386) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597587) (lf 3309863) (lf 8707718990081450033212) (lf 1597587)) (node (lf 96218610196615) (lf 6715326490739862650896) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377215173) (lf 7084369466302363254814) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 7231862342004387381256) (lf 15638241445) (lf 15638241445))) (node (node (lf 1138699) (lf 3424627) (lf 1138699) (lf 1138699)) (node (lf 105015105904807) (lf 7379409281792660979736) (lf 105015105904807) (lf 105015105904807)) (node (lf 121510062301381) (lf 9372026945722454507560) (lf 121510062301381) (lf 121510062301381)) (node (lf 131957302051044) (lf 9445795892225754628108) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1140957193) (lf 105564055535644) (lf 1140957193) (lf 1140957193)) (node (lf 31339772796967) (lf 8855392002071987912728) (lf 31339772796967) (lf 31339772796967)) (node (lf 696403) (lf 7822347334334842257472) (lf 696403) (lf 696403)) (node (lf 16577896691) (lf 11006312484) (lf 16577896691) (lf 16577896691))) (node (node (lf 972861642219094152) (lf 927847087293972544) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723570810909) (lf 1144014369366392860) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827037) (lf 11409186858) (lf 1827037) (lf 1827037)) (node (lf 14093889002893577404478) (lf 140749434781746) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 9003074065242245660740) (lf 13221568645)) (node (lf 22542605918217) (lf 783705508321542160) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893165191) (lf 7600959365160463040542) (lf 13893165191) (lf 13893165191)) (node (lf 16577847527) (lf 846751500763332616) (lf 16577847527) (lf 16577847527))) (node (node (lf 5167620109) (lf 3359103) (lf 5167620109) (lf 5167620109)) (node (lf 92487031301390908245950482) (lf 8855220865286147522584) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1695823) (lf 95665834098734) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 8707800029585975410702) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403094675) (lf 13087244316) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813337) (lf 918821190502694940) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704470204565) (lf 109959485259848) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706483601589) (lf 855774093315080228) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 4228112399) (lf 927853686511222860) (lf 4228112399) (lf 4228112399)) (node (lf 12953575599) (lf 927853678659469340) (lf 12953575599) (lf 12953575599)) (node (lf 761941) (lf 15839420524) (lf 761941) (lf 761941)) (node (lf 70927023841345) (lf 140750105870396) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10134610055) (lf 3457359) (lf 10134610055) (lf 10134610055)) (node (lf 127554691580040) (lf 7527172381168909221904) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912455598217) (lf 954849990743326750) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 8707529812508821061644) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81604190059559036492267526) (lf 107212048400400) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864371) (lf 7527091320773662916632) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712209) (lf 900818889842688052) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 103364025614356) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117110136316053) (lf 954852741804097566) (lf 117110136316053) (lf 117110136316053)) (node (lf 66524279021593) (lf 92367030124572) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023635) (lf 950362884595482632) (lf 2023635) (lf 2023635)) (node (lf 16577781943) (lf 129753513033766) (lf 16577781943) (lf 16577781943))) (node (node (lf 237593) (lf 139651063988348) (lf 237593) (lf 237593)) (node (lf 140200551833775) (lf 131949717749788) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585337443753328720) (lf 950367286131720252) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 8657969217) (lf 140753058660456) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1138821) (lf 3293461) (lf 1044938474622779448) (lf 1138821)) (node (lf 810740302977712260) (lf 864770297587531792) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 614467) (lf 783713204902936606) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 76974940848136) (lf 7315726437) (lf 7315726437))) (node (node (lf 92918464454789) (lf 3514795) (lf 92918464454789) (lf 92918464454789)) (node (lf 34637770743847) (lf 918817891967795224) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535388872717) (lf 7822284270745919422504) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 8707664920497642422284) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600770206283894702214) (lf 1144003925751349272) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 99517816152213) (lf 9371846792941266337816) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595529) (lf 1144014369366933558) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347177) (lf 9002866873271107174420) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1253401) (lf 819754099167117364) (lf 1253401) (lf 1253401)) (node (lf 855787295240175770) (lf 1080962874132037660) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 14564368537) (lf 1004400584444756004) (lf 14564368537) (lf 14564368537)) (node (lf 70926889558125) (lf 1153014971685601322) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 8707746011679214305340) (lf 1409359877)) (node (lf 127004935774343) (lf 7600770206279531741200) (lf 127004935774343) (lf 127004935774343)) (node (lf 125907840311429) (lf 8855256897381701435422) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547845) (lf 8560036922513145774088) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 131404458746027) (lf 8855148807692109463576) (lf 131404458746027) (lf 131404458746027)) (node (lf 121510062301325) (lf 7822230230848925761582) (lf 121510062301325) (lf 121510062301325)) (node (lf 131957302001868) (lf 91268994875406) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 79724190736521) (lf 109964249595932) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 1080947481506611224) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990867) (lf 9371873836529263165504) (lf 1990867) (lf 1990867)) (node (lf 16577880243) (lf 114360215797796) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671579275) (lf 1080971125838446656) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 954868679756480540) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 14161428530) (lf 1810587) (lf 1810587)) (node (lf 141304358953151) (lf 13959299128) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 9003056057440805912656) (lf 11074183301)) (node (lf 57727112241161) (lf 810727106085814288) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 9371846796239801221150) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 7231970428395444469768) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79174300680324) (lf 3473791) (lf 79174300680324) (lf 79174300680324)) (node (lf 100617462112403) (lf 6715425574329711493144) (lf 100617462112403) (lf 100617462112403)) (node (lf 12322920481182758551566) (lf 7527091336166825705524) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 140203907735727) (lf 738671706507608084) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46731190542357) (lf 878294296917508126) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023607) (lf 86869471903772) (lf 66524816023607) (lf 66524816023607)) (node (lf 9002984002601856041108) (lf 1080980467123880020) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134706416484532) (lf 1153011673150717988) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 999886538786652302) (lf 1144026468625399884) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115691372703) (lf 112158508154908) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 16376291444) (lf 6241820749) (lf 6241820749)) (node (lf 8658083953) (lf 127556503011396) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 13356032135) (lf 13356032135)) (node (lf 15772016811) (lf 918813496874467344) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443769540) (lf 9372026940224896368670) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 9445471633052583362572) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96216999387275) (lf 107212584484888) (lf 96216999387275) (lf 96216999387275)) (node (lf 29140480991253) (lf 819738703118647320) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843434569) (lf 954862085102796852) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946257) (lf 129752305074196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 954862087250813074) (lf 107212987891742) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819341491) (lf 819750793317302300) (lf 12819341491) (lf 12819341491)) (node (lf 1826967) (lf 14161117196) (lf 1826967) (lf 1826967)) (node (lf 70926621122617) (lf 1062940778772758566) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 532505) (lf 6641512492847125954576) (lf 532505) (lf 532505)) (node (lf 1581121) (lf 139646433460252) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1062972120223285308) (lf 1892581) (lf 1892581)) (node (lf 141304291786944) (lf 134156391448686) (lf 141304291786944) (lf 141304291786944))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 1071961172301299768) (lf 1138823)) (node (lf 1026919682161262724) (lf 954842291477118992) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 7379508364282998194206) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 9002641686692668473352) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001391241) (lf 3342697) (lf 92919001391241) (lf 92919001391241)) (node (lf 61027123585067) (lf 83570937004056) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344237589254090412032012) (lf 7527172394363048755240) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 1152998479011184652) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7600842271574514024582) (lf 107213658325020) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134702859460773) (lf 918817894920978456) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912724066449) (lf 8855337980866691924032) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153054011731837160) (lf 9445831925420820168724) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 31337759285257) (lf 900827140072210486) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126003272882405530) (lf 864791188308672540) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1007709) (lf 1099000915631702052) (lf 1007709) (lf 1007709)) (node (lf 114852675792889672658419804) (lf 9445669807928862441514) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483134469) (lf 3522869) (lf 9445669817824467091516) (lf 2483134469)) (node (lf 127005875298439) (lf 711647914283483152) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172895966150788) (lf 7379562407478526738462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 9127264264) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 6715371531134182948888) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 8855301942174068244526) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574799) (lf 114358739402766) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 79724123619464) (lf 113262784528412) (lf 79724123619464) (lf 79724123619464)) (node (lf 855784546461073558) (lf 1143997876692516888) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762974726248130400632900) (lf 9371900858127027437632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867123) (lf 134151425392676) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1946329101) (lf 1144019869408149568) (lf 1946329101) (lf 1946329101)) (node (lf 69823350956079) (lf 1144019866924613660) (lf 69823350956079) (lf 69823350956079)) (node (lf 1728715) (lf 14161510460) (lf 1728715) (lf 1728715)) (node (lf 9445881521099733975230) (lf 17180917816) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1105927) (lf 3342661) (lf 9003074085033454960744) (lf 1105927)) (node (lf 57728185999369) (lf 7379562399781945344016) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 918821193724297246) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 9002857859474782650376) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112159649513604) (lf 107212047613968) (lf 112159649513604) (lf 112159649513604)) (node (lf 12282388627) (lf 7600869289869380583448) (lf 12282388627) (lf 12282388627)) (node (lf 131405532717255) (lf 9371765743541136310324) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773452495) (lf 9445471637450629873684) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 83417800140907063963435012) (lf 878300893987373086) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953542169) (lf 810740295393411100) (lf 35737953542169) (lf 35737953542169)) (node (lf 974919) (lf 131949717815408) (lf 974919) (lf 974919)) (node (lf 2023543) (lf 8707718976887310499876) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140077751713934) (lf 1144030864524427348) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117023) (lf 113257751363612) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241755165) (lf 950362887414054962) (lf 6241755165) (lf 6241755165)) (node (lf 8658067577) (lf 127557308317776) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 79790579942186610048679940) (lf 3539285) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2885984269) (lf 1080943083728535568) (lf 2885984269) (lf 2885984269)) (node (lf 8560262142083443769480) (lf 7084333443002902364200) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1049465172316979368) (lf 7231889365801174908940) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113809185431687) (lf 878297595049787416) (lf 113809185431687) (lf 113809185431687)) (node (lf 33538930286613) (lf 7527136356769936703512) (lf 33538930286613) (lf 33538930286613)) (node (lf 5436448841) (lf 98964368982068) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695761) (lf 801722101290909716) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691192343) (lf 810740302842593320) (lf 3691192343) (lf 3691192343)) (node (lf 12685041835) (lf 927837185984806940) (lf 12685041835) (lf 12685041835)) (node (lf 9076798002143725928598) (lf 1062965519932293132) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 113643749955258445950943320) (lf 97867943788586) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 352291) (lf 7526956208386795044880) (lf 352291) (lf 352291)) (node (lf 4362575929) (lf 7084306415907579953182) (lf 4362575929) (lf 4362575929)) (node (lf 1876131) (lf 1153044112770859068) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 855781789896474674) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 1062977062656868408) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 1143993478645252112) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115943859833552900) (lf 8855247890182446678046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 6936642379230459625480) (lf 6778560549) (lf 6778560549))) (node (node (lf 6198790635083801870468) (lf 3408241) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026049777679) (lf 6420178589958019465240) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 8855364989270316662824) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 9445579719443640451084) (lf 8389501005) (lf 8389501005))) (node (node (lf 44531361898509) (lf 107214463729692) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098981675319574692) (lf 8855364980474223640600) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 941365585509941392) (lf 7600977398250670227520) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153054011597586640) (lf 9002758795676143108132) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 119307280490633) (lf 900825489529700416) (lf 119307280490633) (lf 119307280490633)) (node (lf 68723839311925) (lf 954863182198259740) (lf 68723839311925) (lf 68723839311925)) (node (lf 1007691) (lf 950362886608748582) (lf 1007691) (lf 1007691)) (node (lf 114852675792886373586534460) (lf 103366038880306) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630814725) (lf 3211577) (lf 9445795918614033694780) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 756683910557270032) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893181639) (lf 8855301933377975222302) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 127552476479496) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 6715398552731947221016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707800064226900869260) (lf 7600959373956556062766) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110621361578709332567834670) (lf 134149948997646) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 114358941237384) (lf 131954482479132) (lf 114358941237384) (lf 114358941237384)) (node (lf 1107989974220062870) (lf 810734797835190300) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311307415701) (lf 105561438748736) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528305913909) (lf 8707664933691781955620) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85837127663780156267462668) (lf 1080973874818842696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823216672799) (lf 1080973869248479260) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663131) (lf 14161674320) (lf 1663131) (lf 1663131)) (node (lf 2105473) (lf 127555966140476) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9597689991) (lf 3440973) (lf 9003083094431732973676) (lf 9597689991)) (node (lf 128104447385737) (lf 8855301925681393827856) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877768) (lf 927828392979054622) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487591464) (lf 78074720927756) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 43432789811215) (lf 878307490117713936) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482805) (lf 810731504132325400) (lf 1482805) (lf 1482805)) (node (lf 8191291231262545068174) (lf 864790092823658548) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017710) (lf 765693304271880212) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108257235091) (lf 878307491057238046) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279119897) (lf 918826688060915740) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777863) (lf 1004392885984198664) (lf 1777863) (lf 1777863)) (node (lf 17114783987) (lf 11140530214) (lf 17114783987) (lf 17114783987))) (node (node (lf 253977) (lf 1144046257687216240) (lf 253977) (lf 253977)) (node (lf 12819226783) (lf 116556286296092) (lf 12819226783) (lf 12819226783)) (node (lf 1827023) (lf 116011093688376) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 140751448047696) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 79791760605869320014209028) (lf 3490135) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7315218445) (lf 1143993478646038544) (lf 7315218445) (lf 7315218445)) (node (lf 13893214411) (lf 783718702461075496) (lf 13893214411) (lf 13893214411)) (node (lf 16040960235) (lf 104463000387596) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911371) (lf 864780748853870616) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864341) (lf 864774699392434200) (lf 64325255864341) (lf 64325255864341)) (node (lf 7583965257) (lf 7600923349557583544374) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161132323242064) (lf 9445534687845413175316) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10268893319) (lf 900827139132686376) (lf 10268893319) (lf 10268893319)) (node (lf 16845873323) (lf 95665833492508) (lf 16845873323) (lf 16845873323)) (node (lf 8120901717) (lf 14966439950) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955257345633878072) (lf 107763548586026) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1400995) (lf 684626316250775568) (lf 1400995) (lf 1400995)) (node (lf 141300197744829) (lf 7822176178857304195102) (lf 141300197744829) (lf 141300197744829)) (node (lf 1892515) (lf 1099008065611399276) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 8707709977384637136946) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155659) (lf 3162383) (lf 9003074055346641010738) (lf 155659)) (node (lf 99517145063557) (lf 783705503086903312) (lf 99517145063557) (lf 99517145063557)) (node (lf 17181450430) (lf 7084333437505344225310) (lf 17181450430) (lf 17181450430)) (node (lf 1990819) (lf 1153055659186454644) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370119) (lf 3440993) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068532865973654683660) (lf 819738698689249304) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 8634004080183119200394) (lf 7084369471799921393704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 130851279847436) (lf 16040943819) (lf 16040943819))) (node (node (lf 113811198697607) (lf 107212585238552) (lf 113811198697607) (lf 113811198697607)) (node (lf 93091568025196665124454420) (lf 8855337958876459368472) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912858317001) (lf 9371810780636921724982) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107217) (lf 8707709960891962720276) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12282224791) (lf 1144006675268616232) (lf 12282224791) (lf 12282224791)) (node (lf 16845889707) (lf 918833285130780700) (lf 16845889707) (lf 16845889707)) (node (lf 8120901705) (lf 1153037513016737812) (lf 8120901705) (lf 8120901705)) (node (lf 2089211) (lf 134151828045866) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 9002866895261339729980) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 7084261372214724771856) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111478853765) (lf 7379517371482252951582) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 8560027915313891016712) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 3195253) (lf 2885804043) (lf 2885804043)) (node (lf 96218744414351) (lf 7526983234382605828120) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 92367299215400) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994218402152652) (lf 9445831921022773657612) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 44531361882121) (lf 105557613084700) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638441930791) (lf 954846691940007960) (lf 34638441930791) (lf 34638441930791)) (node (lf 942163) (lf 8855365002464456196160) (lf 942163) (lf 942163)) (node (lf 16846332147) (lf 103365099356196) (lf 16846332147) (lf 16846332147))) (node (node (lf 118757524684936) (lf 927848738507571264) (lf 118757524684936) (lf 118757524684936)) (node (lf 8389107741) (lf 900825483422728220) (lf 8389107741) (lf 8389107741)) (node (lf 1810643) (lf 14161362986) (lf 1810643) (lf 1810643)) (node (lf 14093889002893308969022) (lf 12616958008) (lf 14093889002893308969022) (lf 14093889002893308969022)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 9445795923012080205892) (lf 10000375941)) (node (lf 57727112241189) (lf 7084360451406527102992) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503777927) (lf 7822320294045380313118) (lf 15503777927) (lf 15503777927)) (node (lf 16040911015) (lf 1044909887320424456) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11289920812058490978322) (lf 783709906099617816) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 61028331806791) (lf 1144009971320422446) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192058063) (lf 9003074035555431710734) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013707411) (lf 139648916504604) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 927828389891653660) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002018649834406084) (lf 1144024264971616328) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134705544077493) (lf 1044925280483213348) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551816850382935736334) (lf 1080976073842098252) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 954875276826345500) (lf 12953575583) (lf 12953575583)) (node (lf 761933) (lf 15839518828) (lf 761933) (lf 761933)) (node (lf 70927023808625) (lf 129755123646526) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 11208351879) (lf 11208351879)) (node (lf 127554691563656) (lf 8855337954478412857360) (lf 127554691563656) (lf 127554691563656)) (node (lf 128106595131529) (lf 9371900839435329765406) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 90169349013516) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81605370723245044590043146) (lf 83565232750616) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 33538661834789) (lf 7600878297068635340824) (lf 33538661834789) (lf 33538661834789)) (node (lf 44535523156041) (lf 918833288083767348) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 107762072190996) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 954870333990141982) (lf 117110136283269) (lf 117110136283269)) (node (lf 94298575369917379513745432) (lf 92367298560028) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728663) (lf 1044957718224109576) (lf 1728663) (lf 1728663)) (node (lf 1144050111280365750) (lf 140748629475366) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 237585) (lf 684626310076760080) (lf 237585) (lf 237585)) (node (lf 140200551833759) (lf 1144046255204073500) (lf 140200551833759) (lf 140200551833759)) (node (lf 843877) (lf 1044951124644003900) (lf 843877) (lf 843877)) (node (lf 141304358904001) (lf 130857722298476) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1062952873400696888) (lf 1204357)) (node (lf 1026919682362613922) (lf 900799095143366672) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1614019) (lf 9371729702649489375262) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 630578718380752904) (lf 7852597349) (lf 7852597349))) (node (node (lf 110510650499205) (lf 3228003) (lf 110510650499205) (lf 110510650499205)) (node (lf 25841409253391) (lf 927825091356753944) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 864783495485456424) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 9445534683447366664204) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600842263877932630150) (lf 89620801110044) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702322573477) (lf 7600977376260437671960) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912858284177) (lf 1144014369366966326) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057856721) (lf 9002947938064399990804) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1677910037) (lf 954870335466537012) (lf 1677910037) (lf 1677910037)) (node (lf 1126004373065187498) (lf 98964099989532) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 14564270233) (lf 116009483042852) (lf 14564270233) (lf 14564270233)) (node (lf 70926889558077) (lf 8707709972986590625834) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 9445615774628938547260) (lf 2483101701)) (node (lf 100617059360903) (lf 7822131135164449013776) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377182341) (lf 819742001653530654) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547813) (lf 8707610875103090622472) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 711652312061558808) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323533) (lf 7527136368864564609070) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 93468018163726) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 112161125400604) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015642841255) (lf 1080947481775046680) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728659) (lf 8855392024062220468288) (lf 1728659) (lf 1728659)) (node (lf 16846315699) (lf 127554355527716) (lf 16846315699) (lf 16846315699))) (node (node (lf 1302683) (lf 107215269593152) (lf 1302683) (lf 1302683)) (node (lf 35738356211759) (lf 1080969471201902620) (lf 35738356211759) (lf 35738356211759)) (node (lf 1827019) (lf 14966734898) (lf 1827019) (lf 1827019)) (node (lf 141304358887615) (lf 15570108472) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 9445795929609149972560) (lf 13221666949)) (node (lf 31338833158153) (lf 7084369458605781860368) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874311) (lf 7822338308443889827870) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 7674692286165279014920) (lf 1908841) (lf 1908841))) (node (node (lf 918813498284261508) (lf 3506559) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 7084360455804573614104) (lf 12148170899) (lf 12148170899)) (node (lf 12322920481182758518798) (lf 8855256909476329340980) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507191861423) (lf 6936714443421567451156) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 46730922074117) (lf 783715955963707422) (lf 46730922074117) (lf 46730922074117)) (node (lf 31339772715033) (lf 86869740339228) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002017000365523092) (lf 116556555026516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1103514964915290292) (lf 8560136017098110894116) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 999903581552459926) (lf 1080980471888609364) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200686117047) (lf 1144026463994478620) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389369941) (lf 17181597824) (lf 8389369941) (lf 8389369941)) (node (lf 70927023743041) (lf 129755526299716) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15771984011) (lf 927820696129224720) (lf 15771984011) (lf 15771984011)) (node (lf 7969930299079227113608) (lf 86869741076510) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992019110461640) (lf 91268860657676) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 113809185431691) (lf 734173610880778264) (lf 113809185431691) (lf 113809185431691)) (node (lf 64324987412517) (lf 819738703387082776) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965263) (lf 954862085371232308) (lf 7583965263) (lf 7583965263)) (node (lf 70926084202601) (lf 130851816718356) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7822230218758660702340) (lf 89620801880094) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819341483) (lf 864786790262095900) (lf 12819341483) (lf 12819341483)) (node (lf 2023623) (lf 14966423564) (lf 2023623) (lf 2023623)) (node (lf 66528306077753) (lf 8560136018197622521894) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 532497) (lf 6715299469142098378768) (lf 532497) (lf 532497)) (node (lf 35738356260921) (lf 6420223629252828135454) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925349) (lf 1071979319478042684) (lf 1925349) (lf 1925349)) (node (lf 141304291786944) (lf 140753461313646) (lf 141304291786944) (lf 141304291786944))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 1098982770468175928) (lf 1204359)) (node (lf 1368103) (lf 1080943082922541072) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 7527082316872943042590) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 78074452492296) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187435657) (lf 3285391) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049810447) (lf 83571205439512) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947084) (lf 8855355982071061905448) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389533805) (lf 7231970430594467725324) (lf 8389533805) (lf 8389533805))) (node (node (lf 1187857) (lf 95668450738204) (lf 1187857) (lf 1187857)) (node (lf 134702859460757) (lf 918817895189413912) (lf 134702859460757) (lf 134702859460757)) (node (lf 132505178579089) (lf 900825486644019264) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919587536) (lf 91270471270436) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825410057) (lf 954870335600754742) (lf 3825410057) (lf 3825410057)) (node (lf 1126004372394033306) (lf 900819985864507420) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 761883) (lf 1153044111160246308) (lf 761883) (lf 761883)) (node (lf 114852675792889672658419772) (lf 9445777894319919530026) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 8707908141265799938108) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 9371657637358869921808) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 7527136360068471586846) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 103363220307976) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 7084306412609045069848) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306960629901) (lf 864786794020339758) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574767) (lf 127552879132686) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 936828446616682632) (lf 116559171977244) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107989974220161190) (lf 1143997876692549656) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 102762089264516544363790356) (lf 1080969471739166784) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867109) (lf 140748495257636) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 4093878293) (lf 1144021520621748288) (lf 4093878293) (lf 4093878293)) (node (lf 69823350956063) (lf 918844280247222300) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 14966816828) (lf 2056403) (lf 2056403)) (node (lf 9445881521099197104318) (lf 104466221613116) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1006706695) (lf 3424585) (lf 9445795942803289505896) (lf 1006706695)) (node (lf 92919941079177) (lf 7527136352371890192400) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 9371864810638310735902) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 9445579717244617195528) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112159850864772) (lf 878288798419763216) (lf 112159850864772) (lf 112159850864772)) (node (lf 16308953267) (lf 7822230218754297856024) (lf 16308953267) (lf 16308953267)) (node (lf 131405532717199) (lf 7600923348458071916596) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452463) (lf 9002758786880050085908) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840614172431630340) (lf 819744752982736926) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524816023605) (lf 819747494782369820) (lf 66524816023605) (lf 66524816023605)) (node (lf 12618104419557378146326) (lf 1144046255204139120) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 8523817079) (lf 9445795905419894161444) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080612377) (lf 1144030866671910996) (lf 2080612377) (lf 2080612377)) (node (lf 12819292335) (lf 113258019799068) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 1062972119552196658) (lf 8389369885) (lf 8389369885)) (node (lf 70926889590849) (lf 129756331606096) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 79791760605864921497911300) (lf 3359063) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315218469) (lf 9372026932528314974224) (lf 7315218469) (lf 7315218469)) (node (lf 8560262142083443753096) (lf 7600842277067709333544) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992019110232232) (lf 97865930522636) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 96217938927759) (lf 810737553325326360) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325524332597) (lf 7600923333064909127704) (lf 64325524332597) (lf 64325524332597)) (node (lf 7583965261) (lf 1144013269855305780) (lf 7583965261) (lf 7583965261)) (node (lf 70926084153425) (lf 6936777493816350752788) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 3691241495) (lf 819747502097350696) (lf 3691241495) (lf 3691241495)) (node (lf 12685041819) (lf 954858784151683100) (lf 12685041819) (lf 12685041819)) (node (lf 1777753) (lf 1071979316256817164) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943288) (lf 11408965674) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 417827) (lf 7600743184681767469072) (lf 417827) (lf 417827)) (node (lf 8657575997) (lf 7379454321087469649950) (lf 8657575997) (lf 8657575997)) (node (lf 1925351) (lf 1062965523690389572) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 1062947375842525234) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335435) (lf 3326245) (lf 1099008059235991608) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 6198817656675055681552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 810734802398773278) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 8707529810309797806088) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379382255801213173892) (lf 3457393) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11142328850567594852390) (lf 6641539518842936737816) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871749) (lf 9371873823335123632168) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 8707745985290935238668) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1140973577) (lf 100066497314844) (lf 1140973577) (lf 1140973577)) (node (lf 1098981675319574676) (lf 927825094175735832) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1080978823360118928) (lf 7822338327135587500096) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1990771) (lf 93469494558756) (lf 1990771) (lf 1990771))) (node (node (lf 84122707067016) (lf 900827140743299136) (lf 84122707067016) (lf 84122707067016)) (node (lf 8389140541) (lf 1080963973643681820) (lf 8389140541) (lf 8389140541)) (node (lf 614427) (lf 1062940778772979750) (lf 614427) (lf 614427)) (node (lf 2089087) (lf 114361155321906) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9463472261) (lf 3277113) (lf 9445831947411052724284) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 6715398548333900709904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503794375) (lf 864777997927317534) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 129751499767816) (lf 16577798375) (lf 16577798375))) (node (node (lf 1946296333) (lf 3441021) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664227982) (lf 7084333434206809341976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854109071898132620) (lf 9371873826633658515502) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735787) (lf 140747018862606) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114358941221000) (lf 10939727900) (lf 114358941221000) (lf 114358941221000)) (node (lf 9076653868811560468630) (lf 819741997224149020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771093) (lf 1144019866925072448) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329169461) (lf 9002812838871671652388) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302559) (lf 109964249989192) (lf 1302559) (lf 1302559)) (node (lf 69823216607263) (lf 109959216431132) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056347) (lf 14966980688) (lf 2056347) (lf 2056347)) (node (lf 70927023841401) (lf 129754989428796) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10134560903) (lf 3457357) (lf 9445831973799331790956) (lf 10134560903)) (node (lf 92919873962120) (lf 864770301345923088) (lf 92919873962120) (lf 92919873962120)) (node (lf 128107132035271) (lf 9371873817837565493278) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205353373736) (lf 6936615359831718608908) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 43433863553039) (lf 918841536031588368) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538930286643) (lf 9371756720948718764056) (lf 33538930286643) (lf 33538930286643)) (node (lf 8781650092566125297806) (lf 9371810779537410097204) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855513644349823500462) (lf 8707628896098669903892) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136283283) (lf 900827138461597726) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953443865) (lf 927833887449874460) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023641) (lf 14161084424) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 103365233573926) (lf 16577880247) (lf 16577880247))) (node (node (lf 253969) (lf 1144046259834699888) (lf 253969) (lf 253969)) (node (lf 17114325167) (lf 116556554731548) (lf 17114325167) (lf 17114325167)) (node (lf 2089183) (lf 127558314950712) (lf 2089183) (lf 2089183)) (node (lf 8658034801) (lf 129757942218856) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 84122371432583) (lf 3391835) (lf 84122371432583) (lf 84122371432583)) (node (lf 4093943821) (lf 711652306021744664) (lf 4093943821) (lf 4093943821)) (node (lf 15772262603) (lf 9371729708147047514152) (lf 15772262603) (lf 15772262603)) (node (lf 16846266603) (lf 107761535320076) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124955787) (lf 878307490654584856) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538661720085) (lf 864774699660869656) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436416017) (lf 7822284278442500816950) (lf 5436416017) (lf 5436416017)) (node (lf 13577380161132323209296) (lf 846758097833099284) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12282175639) (lf 1080971124227833896) (lf 12282175639) (lf 12282175639)) (node (lf 12819259563) (lf 1144009971319816220) (lf 12819259563) (lf 12819259563)) (node (lf 5973385241) (lf 14161182740) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 114360618450986) (lf 2056315) (lf 2056315))) (node (node (lf 1466531) (lf 684626316519211024) (lf 1466531) (lf 1466531)) (node (lf 12953567420) (lf 8855193846986918133790) (lf 12953567420) (lf 12953567420)) (node (lf 1990891) (lf 1099008066416705644) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 9002857882564526833714) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 9445831941913494585394) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 810727101253779472) (lf 125906229469349) (lf 125906229469349)) (node (lf 17181450428) (lf 7822203200455068467230) (lf 17181450428) (lf 17181450428)) (node (lf 1597603) (lf 1153055659991761012) (lf 1597603) (lf 1597603))) (node (node (lf 110512261111943) (lf 3473761) (lf 110512261111943) (lf 110512261111943)) (node (lf 1351139265865875468) (lf 864774695634042904) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 1679437) (lf 819747499211669544) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 134149814779916) (lf 16040943787) (lf 16040943787))) (node (node (lf 113811198828687) (lf 89620399226904) (lf 113811198828687) (lf 113811198828687)) (node (lf 93091568025198314593222676) (lf 900803496411463704) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132505178595533) (lf 918834387863830582) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419363561) (lf 9002857866071852417044) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282159239) (lf 864786796906020910) (lf 12282159239) (lf 12282159239)) (node (lf 12013887643) (lf 927840484519739420) (lf 12013887643) (lf 12013887643)) (node (lf 8120901657) (lf 14161313828) (lf 8120901657) (lf 8120901657)) (node (lf 2056435) (lf 140748897910826) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1089541) (lf 3391789) (lf 7674728343549600366652) (lf 1089541)) (node (lf 100616656707719) (lf 7379409277394614468624) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377247941) (lf 7527091324072197799966) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 91268592222216) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3309941) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 7600770210677578252312) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724033677) (lf 1144006672785539112) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957302051020) (lf 81373390077966) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 5435957261) (lf 107215269134364) (lf 5435957261) (lf 5435957261)) (node (lf 34638307680295) (lf 954846692208443416) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745107) (lf 927847084408291392) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 104464611000356) (lf 16443662515) (lf 16443662515))) (node (node (lf 118757524668552) (lf 954870336271843392) (lf 118757524668552) (lf 118757524668552)) (node (lf 12953559221) (lf 918839882200645660) (lf 12953559221) (lf 12953559221)) (node (lf 1810635) (lf 14966669354) (lf 1810635) (lf 1810635)) (node (lf 141304358985967) (lf 12751192120) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 9445804930211334963268) (lf 11074117765)) (node (lf 31338833174537) (lf 7527082309176361648144) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486430125394151096454) (lf 900806794946347038) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 1062924286098341896) (lf 16577781927) (lf 16577781927))) (node (node (lf 112709673787531) (lf 3408255) (lf 112709673787531) (lf 112709673787531)) (node (lf 11289920813158002606098) (lf 783709906368053272) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12322920481182758551622) (lf 1144009971320455214) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507192058031) (lf 90169885884436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7748434236364146507923) (lf 139651063988252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 954849988058529820) (lf 35737953558569) (lf 35737953558569)) (node (lf 8117540287063797563540) (lf 1080976068808933452) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706416615636) (lf 1062939679261130788) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 87421577519247) (lf 112163273244748) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114341567) (lf 1080976068271767580) (lf 17114341567) (lf 17114341567)) (node (lf 1024093) (lf 15973638254) (lf 1024093) (lf 1024093)) (node (lf 8658083961) (lf 134153170223166) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 13355835527) (lf 3211601) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 900799098633388048) (lf 1400875) (lf 1400875)) (node (lf 128107668971721) (lf 1080950780041494558) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388457) (lf 7231862344203410636812) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 81605370723245044590043142) (lf 89620398440472) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 33538661834773) (lf 7822239225953552613400) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436465229) (lf 918833288352202804) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946281) (lf 114359142055956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 810731505810817156) (lf 1080971123556745246) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94300641436780481776877608) (lf 1144006672784883740) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1827015) (lf 950340894631034892) (lf 1827015) (lf 1827015)) (node (lf 66528440295481) (lf 846767993437749286) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 532509) (lf 5829855753602429288464) (lf 532509) (lf 532509)) (node (lf 140200551768223) (lf 8322482204) (lf 140200551768223) (lf 140200551768223)) (node (lf 942183) (lf 1044957721713770556) (lf 942183) (lf 942183)) (node (lf 17249059056) (lf 134156257230956) (lf 17249059056) (lf 17249059056))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 1098981670956531768) (lf 1335429)) (node (lf 1026913085091496068) (lf 918813493921284112) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630403) (lf 6715425577628246376478) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 6936606350433440595976) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001325701) (lf 3211625) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026049810471) (lf 954846689523630104) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 864783495753891880) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1044912086343680012) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574581174410) (lf 107212987154460) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 134702322573461) (lf 7822338305145354944536) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178595473) (lf 7600959383852160712768) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419347153) (lf 9003074038853966594068) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1677893641) (lf 107214464286772) (lf 1677893641) (lf 1677893641)) (node (lf 1126004373065187482) (lf 98964368424988) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 119311240331416) (lf 122606552809508) (lf 119311240331416) (lf 119311240331416)) (node (lf 70926889492541) (lf 9445579735936314867754) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 8560226102284798001212) (lf 4630585349)) (node (lf 127005875364007) (lf 8855148803294062952464) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 819742001921966110) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 93467615510536) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 105015105872015) (lf 711652312329994264) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 7600923345159537033262) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574827) (lf 103363622961166) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 114908697059465) (lf 112163272884252) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505322675) (lf 9372026936926361485336) (lf 135802505322675) (lf 135802505322675)) (node (lf 1744981) (lf 954868682172563520) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 129753378816036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 105564056027200) (lf 1269907) (lf 1269907)) (node (lf 69823350956087) (lf 105561169854492) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056415) (lf 1728568) (lf 2056415) (lf 2056415)) (node (lf 140204578824383) (lf 15838576696) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 9445804936808404729936) (lf 13221798021)) (node (lf 57728185999397) (lf 7527091316375616405520) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 8855355976573503766558) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 8560136001704948105224) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918813498284261508) (lf 3539327) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16308936883) (lf 7379508360984463310872) (lf 16308936883) (lf 16308936883)) (node (lf 131405666967751) (lf 819754096281436212) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773485263) (lf 8707601874500905631764) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46732801155093) (lf 878297595452440606) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136297) (lf 1144001175226662940) (lf 66524279136297) (lf 66524279136297)) (node (lf 729159) (lf 1144030862041350228) (lf 729159) (lf 729159)) (node (lf 1103514964915290292) (lf 9002857874867945439268) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 999903581552459918) (lf 116561319755860) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691307167) (lf 954876376337989660) (lf 106115691307167) (lf 106115691307167)) (node (lf 6241820701) (lf 17181696128) (lf 6241820701) (lf 6241820701)) (node (lf 8658083905) (lf 134153572876356) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 1053937981793255562) (lf 954842293893496848) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8560226109437932765320) (lf 1144001175227400222) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110461608) (lf 6936723446222775697420) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 87420906365063) (lf 878288798956634136) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987412501) (lf 9371765728147973521432) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465169) (lf 1080962874669400116) (lf 5436465169) (lf 5436465169)) (node (lf 62129856913489) (lf 134150351650836) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087049461892) (lf 107212987924510) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819341467) (lf 900815587817930780) (lf 12819341467) (lf 12819341467)) (node (lf 1630359) (lf 950362884863918092) (lf 1630359) (lf 1630359)) (node (lf 70926621024313) (lf 8707709970787567370278) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 303139) (lf 7084234350616960499728) (lf 303139) (lf 303139)) (node (lf 4362592317) (lf 6641584558137745408030) (lf 4362592317) (lf 4362592317)) (node (lf 1990885) (lf 1098994320172548156) (lf 1990885) (lf 1990885)) (node (lf 17248944320) (lf 140753863966836) (lf 17248944320) (lf 17248944320))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 1044942872669356088) (lf 1335431)) (node (lf 30239724216359) (lf 79172890492944) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 7600869293167915466782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 6936615357632695353352) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261177481) (lf 3342703) (lf 110512261177481) (lf 110512261177481)) (node (lf 34637770711055) (lf 1143997876691763224) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 918826691282436136) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194637) (lf 8560136003903971360780) (lf 7584194637) (lf 7584194637))) (node (node (lf 9346855575561) (lf 107214061027356) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 9371864807339775852568) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178546321) (lf 900825486912454720) (lf 132505178546321) (lf 132505178546321)) (node (lf 1153054011731837136) (lf 6936723459416915230756) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 84628054252196339615170568) (lf 100066497855542) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1548349) (lf 918834384642424860) (lf 1548349) (lf 1548349)) (node (lf 1007699) (lf 14161330214) (lf 1007699) (lf 1007699)) (node (lf 114852675792889672658288700) (lf 9445795908718429044778) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 9445777904215524180028) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 7084306408210998558736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5302198343) (lf 7600923336363444011038) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 107761266884616) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3375485) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260774) (lf 756688308335345688) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898132676) (lf 864786794288775214) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856700463) (lf 129751902421006) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 936828446616682632) (lf 116561319460892) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107989974220161174) (lf 756691601501437980) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 102762974726248130400632852) (lf 1080969472007602240) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867093) (lf 801730897383931940) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 4093878285) (lf 918844288233209928) (lf 4093878285) (lf 4093878285)) (node (lf 34638307647519) (lf 927851479636181020) (lf 34638307647519) (lf 34638307647519)) (node (lf 1728667) (lf 14161576004) (lf 1728667) (lf 1728667)) (node (lf 9445881518900173848766) (lf 107764756545596) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 9003083092232709718120) (lf 2617319431)) (node (lf 128104447402149) (lf 7600923328666862616592) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877828) (lf 7822347315643144585246) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807456308923179341512744) (lf 9002893888271801679880) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 878297594512916496) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 8855247886883911794712) (lf 16308920467) (lf 16308920467)) (node (lf 131405532684431) (lf 7822284277342989189172) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773255855) (lf 9445480644649884631060) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 83418980840616371656237060) (lf 878301993499017246) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638497305) (lf 864783491727163420) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777875) (lf 1144046255204171888) (lf 1777875) (lf 1777875)) (node (lf 8121147447) (lf 9445831934216913190948) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080612369) (lf 131954482544752) (lf 2080612369) (lf 2080612369)) (node (lf 12819292319) (lf 1144027563506122780) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 1099000916571226162) (lf 14832804045) (lf 14832804045)) (node (lf 8658067569) (lf 130855843250256) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 79791760605869319544422404) (lf 3408215) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4093992973) (lf 79173159682064) (lf 4093992973) (lf 4093992973)) (node (lf 5302231115) (lf 8855220874082240544808) (lf 5302231115) (lf 5302231115)) (node (lf 1080992018976014504) (lf 9395699724) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 113810124972175) (lf 878300893584719896) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339638464533) (lf 7822284261949826400280) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448785) (lf 1144013269855338548) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991999184976) (lf 8707664924895688933396) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10268893331) (lf 864783498371137576) (lf 10268893331) (lf 10268893331)) (node (lf 16845873331) (lf 1080959575597105180) (lf 16845873331) (lf 16845873331)) (node (lf 729173) (lf 1098994316951322636) (lf 729173) (lf 729173)) (node (lf 113643749955258445950812216) (lf 103365502009386) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1351843) (lf 7822104113566684741648) (lf 1351843) (lf 1351843)) (node (lf 8657575993) (lf 7527028273677414498334) (lf 8657575993) (lf 8657575993)) (node (lf 1990887) (lf 1098994320709419076) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 1098976173398360114) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3162407) (lf 1153051255569743928) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 6420178585559972954128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 810734802667208734) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 90169080578056) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11142328850567594852366) (lf 6715326495137909162008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 112713566560397) (lf 1080956277599633448) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 9445669791436188024844) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44531361898505) (lf 107214597963804) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098981675319459988) (lf 927825094444171288) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1080978823360086160) (lf 918839885153534016) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7852679219) (lf 9445498667844487168036) (lf 7852679219) (lf 7852679219))) (node (node (lf 972861642219094152) (lf 918839888039215168) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074909) (lf 100063611633692) (lf 4094074909) (lf 4094074909)) (node (lf 1007643) (lf 1062965521677123622) (lf 1007643) (lf 1007643)) (node (lf 14093889002893577470062) (lf 129754318340146) (lf 14093889002893577470062) (lf 14093889002893577470062)))) (node (node (node (lf 10000343173) (lf 3162431) (lf 9003074061943710777406) (lf 10000343173)) (node (lf 1384489) (lf 7084333429808762830864) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 864777998195752990) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 130851011411976) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143965709) (lf 3506557) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 7600842268271616311320) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 1080959576134516782) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090831) (lf 1152999578522812430) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3422724115) (lf 13087211548) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558581) (lf 864777994168942620) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510330671253) (lf 1144019866925105216) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434676557187077582389300) (lf 9445534696641506197540) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 2080595983) (lf 109964250021960) (lf 2080595983) (lf 2080595983)) (node (lf 11732417495893667069982) (lf 109959484866588) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9224371956932425629850) (lf 15570985064) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70927023841393) (lf 130854501072956) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11208302727) (lf 3490125) (lf 9445831974898843418734) (lf 11208302727)) (node (lf 127554691580068) (lf 864770301614358544) (lf 127554691580068) (lf 127554691580068)) (node (lf 128106595147913) (lf 8855392005370522796062) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 81373255860236) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 25840603750411) (lf 1080971122617221136) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638579237) (lf 7084369463003828371480) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125265038) (lf 7527172400960118521908) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762365821102) (lf 97866467393556) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 99516071190661) (lf 918841536971112478) (lf 99516071190661) (lf 99516071190661)) (node (lf 66524816023593) (lf 954855485616750620) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777815) (lf 14966390792) (lf 1777815) (lf 1777815)) (node (lf 17114783975) (lf 114360350015526) (lf 17114783975) (lf 17114783975))) (node (node (lf 532511) (lf 13087244408) (lf 532511) (lf 532511)) (node (lf 17114325151) (lf 1144030862041055260) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 134155384815672) (lf 1826975) (lf 1826975)) (node (lf 70926621089857) (lf 130857453863016) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 92918464454791) (lf 3318163) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315365925) (lf 756688302966538264) (lf 7315365925) (lf 7315365925)) (node (lf 13758980235) (lf 810740299956912168) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 114358605185036) (lf 15906726091) (lf 15906726091))) (node (node (lf 113811198697611) (lf 927848735823216664) (lf 113811198697611) (lf 113811198697611)) (node (lf 64325524299813) (lf 9371810764144247308312) (lf 64325524299813) (lf 64325524299813)) (node (lf 62127843385361) (lf 8855301946572114755638) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577380161132188991568) (lf 1062930883168108564) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10671546515) (lf 92369916461096) (lf 10671546515) (lf 10671546515)) (node (lf 12819259547) (lf 819754091852234780) (lf 12819259547) (lf 12819259547)) (node (lf 729161) (lf 950362885400789012) (lf 729161) (lf 729161)) (node (lf 8523849851) (lf 127554758180906) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351717) (lf 9371630615761105649680) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 756691606870229022) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925315) (lf 1153051261945249900) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 9445579740334361378866) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p36408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x177c1f290e2a363032401245358a4614d222dc43708b546be0fb831aa3530c6c8d4831ca3330f648cc51ad812a46ae28b813aa1cb177487251a98096083a8a0c43b2281469e2c68095027a04ec05380d3009201148d2c46d234715bc0cf4871911621c2430c8c510c1468601e80caa23307ec88c519f8772464a8ced1131131466e291857b02a21cec2e785368a8b149c2a250eb8a4e43aa20fc41f0975227644f889ca3330b2487a5197875a3e9a433c76110ce44da877c3df0bba43ba8cac5df21dd41862ef90608dc33d8412986e0a327085c19551918a1641aa415c89f10551526293854894df1ddc19ac3351171219e3c283d9035a462c1c8886714dd463e8bb8776a31b05940ae8024a317177c0c281ad03a546262b7856d066d461e23d85bea30b1b2c3f74335917622aa199c3330ae20cd28c1d14d0ee546060be917f8b1606828bec5a90b560e3a8bdc5230e6e14da872c3d921c944461ec9110a2f3025483951778cb622aa8bac08900fa00928b9c73b0eed43fe2ef90fea2e31d54879516f8efe442a8b6c03d019d20d646288348da31b448b450aba15620d28b5d113115121d646288750aa945a63ad875f0c11211e4248846a2cf232c431c89f10c5459639c8776a2c715ec8b0c5d50a461cdc3cb81b50a6d457e0bc9146a2bb177c1ef90608a93058c2a4515b8c9e1de28acc3bd2241455e2bf84fb0bc5455607b906ca2a714ac2df51519c4600928a7c50f09bd45362a9845aa297188c10651478bbe451a876c5df0796447c87681a9004945262b48571228f0f14830514581f241b28a1c2ff1e7d20de4578836901b22bc40648439086230a8a0c6c909b144fe3c187810c1144f602281670036034a89dc52b0f021cba89cc2951f7d44de2ee878507be1ee289ac0f709b544ce29385d70a9144c629385488a8b10742a2512f8c3a1a8a896c5270a8922264458888a16318ec30e90b0a2571b4436a8608a2530b241c5512787a61002892c2c9071d448e35e86c30c11448635a87a2a23f177c1e58185039944760d580e9039543ee87d886aa23705ec01251198d0209ba88bd10b222b2204889c8c5118544461648336a21f1d641d787a0a21b06b42ef9061071e05fc0c282d8a2171d641dd87a0a21309ac304433d845e0cf2883d0710f2d441645d88b8a20722f4880853690db21b43cb88af11794406457886ca1ff0f5c0c29060a1e71dfc3e190f30f4243f645c90fb9176231a838d071117143e60be81a0902f222c40b480f9176203a87bc889111622c2421c8c5108543d60be8761066d43ce3e190f18efe1e5a877c17920c1120e0d884830b7d43b60d581cca1d7175c20e85468d5702ac15386aaa1d319243238572a1cf1a1c36d50e58f0a438e3b087b2a1c318042fa805f0471437e02280d2a1bb02ac06550db808a388c06550d98c56150c3a850d78c3a19ba86ac61d0d491cae320872a81ab189435440d181a2002c06a50598c8a1a1c82c823c8e57019411e432f8c7a1cac19787ab0ec9434e3158748a1a304240318572a19f079454350cd83ca29fa865c1e3140520ee40c88b510754326204848f0835431e2df8e23093e034a428c87f10a1431625084b50b7d430e21e8472a1832cec85fc1db150542f60a290bb808a059a85cc4b10b7d42de21f8024a16b10242988418a16716242b950b18e0219c2857c67b0d4542b60d881af004942ae46288a8a1530f3436d50a7854a019413785f504791fc60d7838e800f1fc400350a58c521a8a851c4b50d51428634485be914b229445a888e886710342598432a13f102430b8531083542760fb804b0622084a84dc4af093a16fa416c8b31059229e2dc84bc8feb1fd44535099881a10ca84bc06b0ae5425631d866ea12707dc023820aa123019411c481f9166207a847c67d0cfe16fa119c609004a08cc30480250ec642360c3833aa11707dc31687270426003416c5089881a013c317842e90171034027862f08611fd63fa880aa0b7162c0d25059802609ba260c55f067512ee26085a70975415e23f84bc911b07dc027862f041d1fce02380ca8bd31fcc44685e894df02c4355c68704dd1a9e35385ed0d5520562478d1e8223155440a88af10f1043e0878013022129261af834b06c22aca378c34f06c62b7a374c6e90de11bb65248a6f0e7a29da374c6ed20a61ba482c46f1a0ae1bb637686f10dce417a376d05b0dda4172843c26304ba188c3365085816e16fa33bc8ad115e211233ac6770bd619d2835c5db20d5420e15390818d0e1b726dccdb91b6e15ca83fc68904dd41f61c9907b8f121e1c3045079a0ce074c23ac1ab004911be23a855b08dd41de34286830b7d41d62c681a2a0e716340d2465d9106196e45d886a8bcb19742f2865aa0e322ec441486588ee124a3fbc7f710c941be0b181a2a0db176c21d847b0a0a136a835c43b09bd41a63c287b490cf17743b087850f720ab41c846e19c4e38cc1248e3a8dbf1b842fa86de834f1a2c2df419d834e157c0ce438d909a22d4433438b871a16f41c5506782fe06a40e95065856608f2831c61f0cd941860d681cc9ccf15b42ae809908e1333e2c383510eed0d4e66783531a020d0c66c4ccf95f62bac19f8ad886a70d4c1a48cce9c4702a405685be9c2318042f6804b042500ce0a282d8805300a4019802d1c2100a673380291c45) (ReplayFast.packedGroup 6 0x4a861e6913f0f654a7e429881c8da73f442988ef08d9f1b4c3678608885f189c217529d835603f40e55259a22649643d180d70756074294dc4470ae521be2e5886510de080a94cc203252f45dc3b9529582ea45bc3ac855511914a4e2fb8748817f02fc3498ea2a52311fc25f528f8e4a1d22946c0a701954a2e1a28776a5131e143dc52878ada11ca942c43b09b14a0e0be81a4a503447445751418bae44cc2a387310826450293fc59b092949f604c819ca4f702540ce5279809218ac2185277886e43b293ac09304c948462e1857709e610549085273827a04ec063927181e60092937c4310c4e12f2080c1d301f703ec0808024858f0194163526d8caa46da8c1c655230549ae22784531c7149a6049819ca447488c0a4806f0339499e04981a4a4cb0b5439751a38ab6468a905c7592415488e42a887b2445498e3179098a4c315c40d2525f90c6221a92ec1790349496e3268772a4b3444c430877f0d661e7c2a984cca4af19ec352525580be097a929c56d09c149461f281cca49f463c299524d809210ba925c0a7019d49262b881cca44f142c91352478b9a053c39e8532a48b16e425f52438ec20f943dc52378fa21dfc3aa9236a4830f7c91e523f802a059a91ec7850f6548ee25680cea4731dfc3cf52378d661e7a91ac043007a12ea919c045019548c62cd879ea45f09a41c852198eaa1dfc2aa8877119222f44589218a45b1dfc3aa879e90af148c239846f086a104c42b865b040548ae00d8166a453187c83187f78bee1d1a26ac7f7117d121683b84d5090946d61a891b4a44f10ec26d522588fe12e2911c7370c9e460a910c6250d45487e23e85bea43b025c335813d027611bc024921b814e034a459c187116548663cf87730f261ab4326868f0e29485e32e820290df21744375215831e391a8f1c5c30e76478a8b3c4cd22ce1e8a908d2110a69484e2af911ca423196c44185e2a41f05fc012520d8eaa482e3bf87a0a41306b40e552078d261bea902c62b085d480e23d84d8a40310dc26647518d6e13323a5c7510bde1d2a8ffc477099147f62e187d30e6e478e2f1865d0a6547860bf8146a39f191411e515b8fba456a8cfc7610f654586110833aa11b089c84651598156034a8a0d1410ee5453e027862f042545062a98456a1db11dc26350c985920cca853c59b0f3141e623d84daa0df1ad41dc87a4a0cb088419947fb8efe4562003c075000e1fea82cc43b08d522ee01f80430a8d01860308572916b012c2a548b383020092457c58b23c122b62e3916091470614876489f8bbe41e244bc58d239d22563ac919e91270c048f1488b8a16450243fc5db229d21f60fd90a69093184c86446f183f6416229bc35f0de108662c5906e83e307c410c42c783f241920fac1f5058d0b0e0fa82c2858307d416042c583ea0b1210ec1f10439086e0f8821a882f102420b44198812106220dc409083514ce29185368407148c29941ef83de080a414c849105120ce424883290ef222c43b4007916a001a426c8b51099206645a881890bb227c42e4721915e1c822aac8af0aa921ee45788ac906322bc41845a19176168242cc8bb10b120be45d882e904f22ec41348419082225a43cc8411125214e42088528fff21fc3ff483d912a20f2404c895101120fe459883e900b22cc402472191461c822d0c87d0b41155643c855490ef21ec2aa485790ee155223cc85708f1087e0f8821ea3f7187c3a445458b12175c2a251f982f20732667c757199d46f62c691bca13f00e484f472b83f21caa848c1f921211aae0fd86aaa1170c3484550838c8a420a83fc1fb20fd41a62ee9068842707dc109421183ee0842218c40d08611cbe295872e828f14b40a3420d83ee0832107c1f7041d082e0fb820a847707e411d423d83f208f211cc1f9047108de0fc8236846b07e411a454d8a4e15322a3c5270a8d152e293854a890b1044242442f881a10ba26dc5db09b5111e207844684df07ec13744dd8bb6137226cc5db09b1137e2ed84de89c3176c27047b98bba1ee23d8c5dd0f611ed62ee87b485b307f416c403383fa00ca0e8c5df03a1072e2ef81ca839b177c0e647b38bba1eca3dbc5dd0f6d462e1eb918aa2771d6c89d50678bbe419a8fbc177033d074e2ef81d2a3eb105422c51f389ea1a4c82651f188761434239449188ee12428f7c0f523db06b41ed81cf8bbe073a8f5d16b0eed47a6289846ca3cf171c3bf875522c10cae0b9832aa3cb15c40d04e6f9c1e39bc1258e96a3c70bec1818f40a3c306840d2815b22e944762ef911ca3bf104c23651dd8a62372a8edc4130d1e12ea881c73d2205476604a91d782f241ca42fc8bf1116217a881c5230baa0e8c88151d590e222fa8e9c17d0345440e3cb81512205474607480ef0049473e28b8095033e47362b78472a2c316043e99160a3970d3c3ab8776a3931d543de877f0baa0e8c39c916194de1e5a45cc8ab0ee521ae3aa87bd0efe15ec39b8777115622ec43588b922c1471e0b191808cef19dc1fc51c589f61bf28a5c1f72295470e1fb8fa4a38305240d0484390860fe28dfc509096d215645788549027212440951bd82f202540cf48c58ef222a4461c8c511861e828ddd0f70ef146e60bc85df01ea04ec0e5807d011206a423a51358bbe10ec2869134a36f0d3c8dac7570ef146ce8ba81a4a1c7)) (q (ReplayFast.packedGroup 6 0x3f1e6e0824f1b110a4e7e38f8505263faaa10c2511c65507e05882a504dd4a9e33d86450e0a1344953541d88c64222a0dc2ad04dd506642988009de7506477982fd1e6d506617382e51d954cc61e79330a82f1ae43d144c9886e13a426454158d6e13b426554138eaa1f143cf54118e4e0b62925c03d0256492a7a3c2f705c23c8279dcf4705ee0b8479d4f479e8e0bac7fa51f38fae47caa07c05d03324f7a362c6c508821362a06c5d708f6141c34f940b884e12da906c7bd241950262328621008610c2a03c56f08be067aa02c57f09d2178aa01c143015e0092a00c57f27ff171c2f153fd95e2151457953fb80ca4e5a9fcc4ed0d66153c3cf85510aa6178c92f84c68a9f232c46688631112131c2a785e2a7ef162c0448161033d4fd62bf84fb02e14fce73c8f2505023ef2352c6810c521a929f8c04701a54fbe49d864f125531fe63f834106862ada63fcad9069a31fa559c359068a0d6c55953c3969e3da60f18ab09e33078c5554e45a78638ae5a581e3155938967158f451e32091c7124e2b9c8a09041268e2a9c8b39141218f68a7db227444353eb977619445ac445789e6115a9e2cb610c9e2d62713d3c504a2091471353c5a78a387a9f4cf3504fa3a229f3cf3304fa3a1a9f2cfbb1e5a09c47bf53e38d0e4b429f0cfbb1d0209f479653df807e02829eec00b003605a29edc2451e494f6638090d6a7af007c00880d2a7ab3c9c7e2827f1f694f4e02093d18c52083a9e7c2a7046d4f36316820c9f47003c0654ef19f463ecc17182e105be3fbc778931b1e694f2e0ec8c0ea5fb4bf43bc53c9811e4f1e0418024a78b092c78a53c383b2076c54953c183b22e729dfcf731f3e09d479053bd803605ba9ddce2326ee032a77cd3bb1df23cf417d8ec89df30be417b8ef8a7773fdc77983031e6d4ee673a82731e414ede314820ca76b01140b753b38ba6030c0dd42c78c8a0b1a989c63d0ec94bee3ce92fb262527ce4f984f70a022c424f9c9f909ea27ca9d8c1e515054ebe026802499eb33cc3e08cf4a75b17142f153ab87a647429d4c5c509ea178a081c5c509e6178a07ec10301fa00929d3c7310a894e9605580cca747012c2a653a1983a1d5c607539f8096013c2a3539d8c7619b49cdc5ed0db94e660f1891aa72f08f43af86450f714e560458261008e04f295dc5072575339e2e385c519cd4e4e34a869719cd4e4633086c70e314b6696c838ea71f1c9c9c6c6250e914e1e896938722614e2e3a4862b0a8d4e26898912d028a4e1e0268166a70b16a42d58390a707145c3358472a703145c844516b8f7a1dfc3bb916b0f3d4dfe833937d03a6227c2dd844309b54df62b7818309b64dee2408024a1d71624875537984de1a1c3408716a24f1f948935377808a01242a351d1a69a47429bac61d04c147468e89373a69a07440e7818308e9410635c9040a6e345a43db536f81d603c4012536d811601fc012536b808e4c229b4c0a702194aee364847b0e32136433086670ada4aea9b3c4b302794d9689f86d18f661b443da53638d921c629b0c793018249fa43cc785078e1f943d9481d83de195c43c881c90df0764541485b878a100a22bc415086e170c437886510b6216442a888308ae1da42f1535f8b7212da9aec3c5035a0e3a9adc1ad039d4d662af856f08e14d5e289846ea6ab110c07984da982f30542738c16a6a7078c5bf53518c3e1c6a9a7c1dd13c94c9604b9324a69b06a40bf81cca6971f04599534985d20ca29a3c69b26814a7e94f8416a68b145c09e51e1835247829a1c17f228d4d063bb83350f354cfe1408eeaa67b01d499dc7ff1121487628b921ca6731e148a487b2a66f06a42df533588ee132a999c72d05b1483e0c1920ea66303d40e7532f8eae1d545d1532d879e03d40e8532b87a61eca994ce8704e63e12993c69b0f314c96335851708dd4c8e3ab87551a194c8699093231eee09f4738532384e209cc73c53219e4a399413b8f1ca63f09c413a8fbca63b3f0474382771f094c6e02593198c5a084a98bc6b520814c560269098a6271d6457553118f4a45ac3bc530f8f4a119e88a85e288bb119c22e8572a61b18fc31e8572a617170c29952f58b062c928a1c2711f0d40f681e92f522863ffa97ac2e905da3d4281ecf5725ea40f20b8c1710bc54c263148212a60f03dc0e54e078b86493a6ffcdff0f22381a982c4150a6947568ea90f094971cec5255303964e076c63153018e7247ae3bf91eb0f414bfe3bb92fda1ee178a97dc7550eae2bba97cc38f20fe0e2a97bc00b04dd4bd61729006a5e715ec39b85cd249d4bc639d8739164d4bbe04c92ed82fa41ca975c6cb0f6d45f61e083a7059245f2461c6cb0f6905c6461888082d705c4006816aa5d3497c26652e78e6e1dda972c64104794b8e28a8136a5c30f241ff52df8d6a1e9296ec0b1004921f6058887ca5b7041c27052d9816241fa96bc77f22054b5634382a704dd4b4e34090a4a5a302ac13752cf8d9a4b3628384dca59710442df52c98c5a1d1a963c3c7258b1b2c83452c387860ffa960c6c909b14afe2b881d2a57b0884846833305a6009295dd13f0f614ae6058826ea56f011c10952b58eaa1dda959c22104bd4ac633186690c114abe111825ca55b088413152ab85924aa63c2838ea54f0acc36e52a58efe1d543c987730dce1e7a951c26b0721) (q (ReplayFast.packedGroup 6 0x16c01e809e8f370f743cd9185251145ce2bd9172aa2324d449b80248ef7247c48e802480f71b9432793ea80f3058c934400180f2000403d47758eea15443bd550f8d9a4a12a86c17d24cd45861f1876102fa4582a85c95512ae00924b6c96d12de0092a10c3db20c10f860c283e103a14c162dd81ca8b97172c98253f983be07b44f351e38f964fe28b5c75522d5456e2bf915a98ef16048f1423183f208c263acc7518ed501e1279420a0df1d64837533982fe072a7f5c2fb1fd54bd62ad9406a5570f7c99c51b58b024bd23fdc3d925551c863df87fa8a4b161c8da44798a4a1c82205c40b08f1481e2e19206a90f18aca43541b8efe506a9ecc63b27b14f3e32293cea7e302ac9f85251830a4942923c57d248d222e2ee888a909300d442446f1854e1bc298dc317263544ee167913aaa131d543d0537b89be1374221937aaa0f455c27d8887113a1bfaa5cc2c9040e0814a5c51238ebe1d6c89f91230f6942ce29390b2a31f1cdc8c78202890b13a421b84c6816716fc0598484a2231d848884a6f8eaa29bc8785505863e0c643938746aa0705e40d2911d22e953fe23b84c8a9f753ec3ed87d3135953ee4d887e113bd53c6206840f0bf217c42c494f0a07340341719038932353ec4e4869713b12636a7f898d0e6e2642a80c5f90be219cca72866ea9ff1cec39c89d08ce3024c338486d8e7a21b2a7ec5770b9a1cdc3e9886d90da14caa7dc69b0d2a2712a7cc8c7220a1e4aa7bc8c729eb441487854f3a8aa4832a78c46b08da025c3374e9d882a1a6c74e54ef87561012a68c51329a153b620686030be2162c2a3912d02c61d220ccc1990ae553ae04c94e0a9d33be478082df1da1539e36d84e0a9cb145ca6854e387860ff2a70c40d081e163423854dfa6b241caa6ec1d903ba234aa6dc1d911a553660ed81d911d5535e1c185bea9ab0b7ca69cf7504ea3ebaa64c14f1e01270e3b094c89373270c27384f31371270e4e184e9136d5346206840f012a163423654cd8a1e5332a67d4cf0fc21f3c4f054cf935a1f1c4da54cd8822103c96054cb83b224faa63c6090fba531aa64c17d0ae5531e3eb89dea98b23f40f18926a987061419d54c1879a43d2a5cc333044e08a4856907b071d528e076848109b5481e2bb85e29c4f13e49034e259c4e3892a4cc22107aa0ceaa43c5430861506e3e1910e8f370f7491e47958f2a164c3cd51fd8b0247f288ac0b10d0e506a6e4c7bb080d35ee2f191150f450a566d38dc9052a35eaa3fc78d293e3594a3c9475a8ea0ff2a3ccdb51b1209c46d35475815650a61e191189b8b004c0654d659b6a362413f8dc48f1b50a46b2878d28ea508c6b08d98a8eb50a43c69486a853528ca1444338092189c2194d658f1a527c6da8d8904e209fc6d38dc5015644641ea8d64a8b307744f746c18d8e1b043045451894a42223c6c78d294651e4a5194b929320774a28478da94615ac2ac878d28fe083a3c6c6290c5a51d43c694591b9d51fe025947ea97f30ec0ec8baca97b00240058112a977279c0f28a7ca69f07640ed934ea97315ac2ac9266993b327465454b79aa635563e08d54a96b02ac88c4c4383fa07ec1c94a2b8bb6177c51584fd188552ce0988714a96317d413754af8262032aa56c00f01a552ae02393d0a95317b4107549ba93607baa53c623294b011c10754a39b620fdc6e783eb28e952863208236858b1c7c162549f9ada362413e8db488af161422b549d8c46096c6ee54758bba1fa26eec041041d358612c94749ab7356c6c78d6104a23772a4dc7ff103552662ef8a2503b2282aa4bc7cf1aad5256388813aa9271904a44549191d6523e0ed890ea8cf519c2ef81d9291b078c557548b8c8a08eaa44c70b21ad521e6d88d89049a357aa42c469013d520e0ed8b42a903256c0ec8926a8ff0684a3cd47903b251f60ed8a86846317e41188024a8f7190411d54798bbe2cfca3bc1e3154136666d88d8904823662a3ac64128e7017c11d547183b23012a37cc3f28db07645d8546b83b62a42a34c3c107f9519e2ef9465952a518e0ed8b4ca8c3287c0ec8a04a8bf2ec4a2ec1e315f951662ee94590fc2516e3e78d58a8b3177469f87c71a75449632282369bff019411a4dfd9b3237041248db09b232a040ed8b389acb16c42d791249ab7356c129824d1b21356e6b2824f1ab537ce6c48db10482093411f94231b32326c6af4df180be08e26f5c05f0469326e02f878f8c8208e23c6c78d1be237cc3c58dea8f1b37fc3c7878d1bf931d62ed85dd18ea326c63e4c9d8f821f1c6524c9b8bb6177463a86b7193931d635a86b318e931de2ed85dd194631dc35c8c9a9bdb06dc6f6545780aa01d2653c7c1194d51561d583fca8a715fc68854298ad61564a14945103b2076c0ee8a8724ce282aa28c56b0bbe156459f81e303ca2a849338a24a89f07b4500544d83ce2cdaa25c6450471087e02b821ea867176c2ef80a72865512602d8112a86704aca1954478c6a195aa22c065055e044aa21c059053650faa20c7c11a6d50fe31c821ca87b07645d9543b944a0754505543983b22fcaa1bc13104c950d638486dea867016c085543183b2300254cd431153207a450e543183b607744f4542f83c62a62a16c1d914fd50ae59b81db14fd50a62ef942797e607645ab54258c8a4242a11cfc71b613fae17982f71e9d) (ReplayFast.packedGroup 6 0x47dc835566d8c4e1894896566b8e724a2ab34c079238e058c5ab8b93236e161432688971749599e0228168accb4b541c556638c4e1a8aa9ec77f0eaa54f283cc50920f151f60ef947cacc307645d251a58bea1a8a8c7c58d0b8e1604979918f25fe052420984e32349596629187390b8e1604b2c565f9192597643d8772acb7024c09e562186b25882b2cc757068a05d494592ff231e22a4b2bc44b10e959562798d10a1f7483487d917aaca717344365651879a1012b27c6952bea455ab26c8892809592e30086a2ac9339dc13d8f748ea310dc3a85647885212e2b22c3a12c55579e2e695e6ac87144c20e84b8ac830eac1cb83fcac7f22fc4449156ac13582429a563d80b60092973c57b25cd49b6044819c8b0b1614936563b8a2a04f2a96c1af2a5949be93784b8ac73023cb1bc15f033952a602380ab295209bab1ac5150975109e213854cac671d0c39751dba3b61e52b18c47b0a1212f2afad5f5110558be37b876d0f2958b62b781a4ac571a543ca5543812e04f242ec0650211014621288bb26ee4e7c02848119022204c42e88c12a8558a61378394a4ef139493b55f1a25657c2b13c2210ec20f8c19d562587e643cab11c14922f717348bd56218caa1dd29abc41d012a4d5ab0fc4eb0df9587620e8589216e02042364c95917a21ecafc4c939926350432a8c94992719443278c92ac3711ecaea56198b165432b0bd0ad0b7d5856304869d08fa09ac3465613814e04f2b07c74b0b7216a494784272c1d58462dc85a90a8a1074947960f8c4a12dab06c5c725ff160497f44cf899e15ca869c54721a644c2b05c5170e3541ae28b86c920d610ec07680f308da10940125609882611bab03c34b06aa0d84565560586960d8457651ff89ce47fab01c7032511580636495feabf30d64afc4ebd9d12390408b8ebc905320a446055ff8ec20f6494455fd8eae4d02afdc09920e94a662bd9298abf319443ba55f7a0f616fa962c3dd258942de20790b6abeb44143ca4cc986b60d4466455f38eaa4592a9fc2212a7d57c63b083e30f7157be3b083e325d557b6110825cabd71d843d855e98cd61c52af3c14f10d957963ab834b0eed578e30e866cabc31b2c15c5505863e1894a8255df8e6e1e5aaeec22304c1576e3af87b8abb3111432555d78a1a41aaaeac6c92af1574e2f995d18c0a1d22ae7c13d09a204ca949c5eb2525573680782fd1e913bce7798f411fe20bac77e55cb8be2180c3a455c9a6b2067aae3c23d0882191427055c58c8a098aae1d0e9047554d62fc86030eca54d2a73c5f10bf219b280dd30d0cd91cae12e872b04c9405e2fc840f0bfe1044a734e8fa0363a3c2479016a49f15ec92755c18546097aadfc05b02114d1604a9344a4c7013c93155bd8ca23f8aaddc7050f6156e62f685f50cdd56de34b86feab6b025c13155b380964c22ad8c0a7021156be30e8264ab5b0f0416c55ab846a08dc03490e8ab531a5c0608e829c0731d470152af80fe4abaad3c07f044e0972958c2652562569a90ace1d2429569e132825d0c82418aad2c40707fa0f1c3f355a3880e0ff41e687e6a2f715ec8bd55a1828a0cda669d5a115ba0d4466955a186b60d14577559f8c520842acecec5038640faacdc55d0abe0cdaab9c55f0aba0ce4a899572ab3317b42fe8748ab2f016c04d558f8efe563a8cfc3cd233d56562f685fd0e8d38760c881951c39564e116833aa133012484c4ecf9e763bfc76782df1ded56463b087b6ab1f53e4906558d8ab216faac5c221056956263939552ab0f1894313854ca42b485477f4e499e06063c72455858402560e1ac8f48ab0311dc27386b90a9e1e9221fc43f08e555fe27393aca58f1f94963527181da49c2abec7e5080955ee34d83a10f294c063aa9300aaf3143c26e55778c4a1d1a194c3510eae21ec41b8ccf06521cc415f831ca68f1ce49a355758d9a03e426e50b38bb610ec8595573844e0092082c105004955c61e39068a4ab4954132556f8b02171439d9216a9fb0644a7e556d887a192aab5c7e521c955a61d5920c898315742605255a4aa0272ab3c737242d55968198f9304f24132ab1ca2303b627b2ab0c3c72479543e285950eaabf1f941e383feaabb139c692555b87a61f9aaacc77f02e1555e21d94a2a5171d5c945555580be027a90bc4f3082a485c2f155538c5a1d22aa8c4dd09c210ec29050858bba1e148428390a6c3441442c85d10d364d82aa7c4f302e155360fb831894cb13cc532554b8e7614ca666d54b06a20d6c666554b95ae0d1457455498aba157ca4c55478736551639c8796aa871e6493fc59324fd550639c86930f2954fe1ea90c8aa7b1dcca9dc3350f2554e63308667227d54de797931f1f01335ea9b87390e6e335aa9bccdb0e7634c2a9ac40f0a5215ca9f5c4f309ce2eda9e2d3eb0caa4f12a99c1df121d47de2c5815b23ed54c60ef890ca89f077ca27552faa5e3f8c3868fe8aa5f1c443878fdcaa5b0b34a8f552b8aae15940cf55299e66549e7f382751f09549674385311cbd548e7e6827b1ef554862f685f50ce5547e0bb8146aa3b3edc794827f1f99546e2ab8565034147962ae91e4aa3308c411d551782f601b2a8ac70b26d60992a89c1fd03f20ce2a80cfb71f8214c47714fb59f660fcc7e14fa79f4e0fcc1f88fb49f4f3e9c1f78fa4a9c30254a8094e0a30b)))) (q (q (ReplayFast.packedGroup 6 0x1cf4b2254f5a9ea220ab6bc023002205b2b6ac6232da7012c10956d18d021a8a213d319084e084ab67c411081a12fab66c79305ea1e62b65c77f0f315b26296852b05b15b1e36b9696883f144c20f56c58efe1e8ab61c26901715b0669d87d71a695106a208d3f0fae34e2a20c7cb28815afe3e08afcad7b34f43e08d3aac3729c43eb8a76a5331f2c3e08b2c912b0d3444a4d55a5321f5c6aa52999aa61f2c6ac4d13ac364a64689561b89f6586ab5dc509026d230e3f288c2ad731a543cc56b7a6de04dab5ac019003e103c08484daad67188438a554b8b02552a664ccc9159a0d1456f56b1aa421c52b57c4f524fd555e2869556ad5b011c9d255c98b1a5722b55c3bd24195aa623f80b8a59714a496556a784ee3e1a964d2c906315a9635684849a1f13bc687569fad3e294c2808d12ad47193c37b56a1897e12ec23d851eab771c3cadd569f89fa13ec52d569d8b8e43c2b4dc2d32a3d5a6636487eeaa9b07f4aa6569781f25a56284969388f61372aa5c5c32a955a46404884ea2cb170c101435586aa4592966c47b259957de29385db08f6141c36295f6a30f176c8c3568f8852151a967c47b259d5a3623d89f4a09b40cc3c8904c820b089412f40ff81fe0412b45c56d00d95a2611782bc8caf195c20b9687909a223ab42c47b0a0a4a12b41c3dd0da157dea0695f6a2a7182483d9152ad031d841e687b6a58311ec28392c0acff141c901567d8a1e4b02b3dc43b087959e632f846eace706c42df51778e76466c8bb8774a4e71424939566989f631da94cc4fb253159669b78132acaf193ca835297a52e14cab0dc4ed1a1d57560ec8922a2a315940bd9150aba311042b955818b8a5602aaec4f52ab954b692f85e2a90f07645c9522fa15a48bc01251b78ca246da9abc17702b2067a19ec3d50679448e71180d28f67448c3d952ed8852153294cc4e91a494986016861503dd488e0a2804b02dd48160378262a3bf0134a4351c586960d8454251418aba4982420c2ad0e2920964208824a097193c8e24e538a8e481489848c58eaa2312454c04b041521d60ac952c80a316340b0805090af0b4c0b748358ca21bf22b3c1fd03f60e2a21ec0f90d9a21fa0e0c1df28da076421e91bb0ace15ec2e681df03822eb441a8ba509f6455c8fe9223110920d62bd87370b9a144c04a858d25da2e4c0ba875710ae19348bc92990ade477a0e0c43d2376159c39b852f03be20d45d291410e962e04b2c8b93038219545ab809324d205248fe83a908aa0e8472941c18a2a15ec39b85cd209621d43b988a91162444c444940503822ea490696011765412e3a9875517661e141ec90e50f721b243838ba909d2412a8a0c515124e248c39b85cd22822e4c0ba875710ea193432a8b57012649a409e813b04c658e40ac80c7231f019401248758af6148c3b99299115222c443a88890896178a8a0c57b0e6e1734291914123322ecc3aa8773253222a44589113111248342f181c12cad450628a89270c9a19545ab80932c7249a4a86813d04ca0564063830b2ae520d621e85152376077c2b38095106a46b45c948358b1a15ec39b85cd231d159e0ef91bb0ace07645d5456783b210f42b388350b16077c5d685810b8e4d5c442887b10aa57445c98757174a193c27d915b22820d140b18b808acf144c2b355d18b16471ca868b8116ae1ce4afc53578bc6455c2718567174920d60ec843d0a2a159cb3c85d729da149c0ef8923172616042e38757174a20d45c08739068a4a2c97f88a909d2444c5d496730bb611ec36487850b7e575490181b1035e019c2b793f7004920d65c987570b8e160403c966916ae22a4458834f106a444c44491932ce650145b68ba901f2586a2b3d0eb02c2058c2a293570ace187cae8567983b205f49fb858b2a1a471c21e85150bae53b429381df12462e045ab85c70e72159c5d2962111622224a028ba92cef176c23d940d0d8a41ec2df9611a6aa42b22b3c58b0bae149c875841d012a58440ad846d0ace42dc711847f2c8559d6463865b220a458ab39cb9322de2ecaab3c3592391116621b84e508b151f61a29340a35b05f48bc443d83be59cc0ed843d2ace46b40ef81d9175651f45d6809509ea47f40a4819caacf10f40ef91bb2ace59cc0ec85c70b022eaca3e8b930e6e145c04a858d231f05d43ab8857231e19ac1a78b56aacf46ec21e81df2ace59ce0ec8ba6aacf05f40ef917903b251f62e385811756559c5d251bb83b646b60ef81d9150d41ae032823a887b46ec0ef858103b2171ca3e8ba717021ce421e87ef175a13d42f1888111062214889910510f64a949458bb321ca2e4a21ec7390b16249c49185c70b0210f45c9875725160d1497f88a909e6139c8898ba5175245bc04a906b176510f649389230b8e16040be93f7087a22c444485e309c613cc2738ba5175246b404a843b294603ccb37d1f7004910f62c5950d16ae0d640be93f70e72249c49185270eea1ddcb10864d0eaa2e945d98517012a225c2ee847308de47dc21e90b7084614fc89f8e23268946ee0ec966f03b6077c5438ba7175a16042e38079238e13d45ab8b930bc619443ab834f237559be0ec966ea32705d41db9192ace3145c8d3566f83b6077c5438ba71246249c2c085c70b16471cb348b93115222c4889888922de178c5d984f309ce2e945d4809520d7) (q (ReplayFast.packedGroup 6 0x1440a196f3018e58748c657818ada11b2bbfc5bb0b56144c21080c909715df60fe81f906655dee5b38b51077a0ee459b90ff16a95ba630796e8a62306b43c283df07211f261d986b90f921d549884029805e00a2aedc237224a576abbcc5d7083a12dabbbc73b249d45c62e6873722e15dd63e08a78aee71f0453057718f82286a396d6c900661cb42df576f813241cabb6c0fb05524d32b60d6c10fa61f7469b576b8e760d6c927576184ca098c1028223245d147e28e85450a3d5d76bb0975caed307f40fd8394aecf05e40e5576583be259abb1d76118395d76bae8c1e931f3a0c0918e3c931b26344c75761aec231b439e8c60aec31ce439d8c62aebf047408c8e0aaebb1cdc60c49c38bba270a8d2c27b1e3933662f591a49497565491046ed8dda292c4fb4cd799ae34ec697873d19b1263e4e7898f0e7a277abadce150246396abacc7370e7230628a8c17722a1292e39b8a4aa2e71d548b9531f9e4a4c7c7bb57578356072aae6c24d048e3c5a879c4ad01a1224e87988932b993cde17f8f36aeab0ba479e4ff19fe20b8c17c8f389fe33d041768ff0ae9f0f0401944d789ae043ab5cc861222643b42a9879e94b31f2c3aa970a945b17541d296b894270e9ca344401874e10024fbd74f14b2284c4fb915f14595d4e1e783fc9427078c50951218efe4482b84d0e30b7a494290fd21f0c115bbeb8496eeaea301ac11c574f83ce284a516ca2d03b2284aba6d70311010cfe1cd833f07f15d2e1ed838eae9305ec04290729f1f40ec7a882751f1d5d1e1648394ae8b1a7c3044e539176394aba1c77f0f7e1e7aba0c3c304dd5cfeac3854d226212cc2c4924cae7b0a943209090a133188484c572988ca5ca2b9dd73b0fb61f4c65a573b99861f8465b5739a4120fa2b9bc0cb0152072ab9ac7e125f95cceb9981df03b207745055733ae66079c0f28a24ae67513c59f409f8026002c04f5731940e077459d4a7b8fa61f1c59a46198f8e1f4c53d409b8026002c04d41ef8c320c0c01b81eeae5f002c10746118c2207ba10fc323043d5cb62de81d2ae571f0cb6557298c4219ca85bc58d216e0094042846c9fff3ffc55b81e316c55c560a4930a9fff5c545ff915f1ffe3232410c0f70a1e2082a2cc05b26d14fe609792258352072a7ffc1e716c51fd60bd80ef0395014604a858d0bae1074875851300a211b40ad90b7018e48923a0c1e503ce27ba0aac13f0a621c7c0aa87f50e813c260aa969108353bee77d82f705d63fe277dcf0305be3bea17ec2431ec90b9e9fc945915410b9678482e51da60b9c79f42e585fa0b9477d4f099ea23c241758ffeae4f3954229902cae4b005400d810cae47170c2e285c91789327e64f87dd0fa63282b90c1d918d5327e64f87d719495c7e3e987c717d55c7663787c118d95c6e0ec8bf097fb07645fe477baa1607643bd57118fa65c42b8cc1f703f20972b8bc94903b224424abc96f12a6255c4b583452e2d4bf62c092fcac1b1f4c39c87572c195c5e2c085c70fa6178c442887b0ef21dd439c93a0ae2b07645b157138fa61f745f157118e725832b87c7dd18d1179e132825f00be08f2161c3df035a48f48348571222a074a10fc81f105a087c2f382c2a833183c22980012832105ab86c3d32af95c26b8481ccae171604327915721ee1dcab84c1a50342016c01f9402842301043118210ae0f49a4049909d04b95be6296852702dd33de3e387d319ed52e62ec85bea7f73f8c3778fda909b21340ce53f3a4d2024c426d09d04c920860bc911d039604ec0d491749033105c42688208833186c40c884d083207ba9cbd3f32df14afe05992bea01f06b43c29137222a0e427fed39727f6060c0e945498b1615227fbc3c11e9e0b241c5833306320c6c1148227231a1d143a1826d0c113d3e1e094b89e7b3d3c79e8ffd05e23fda7a7d7071e9e0b7c807570785ba0b947a4570581ea462ab81c86122261662b80c3cb08014e2e2c585d7271644ca150c21705415bfe340867d07215bf626c84dd08860422b7dc01304713b2e76582ef1e914fceb7d8e8304fa4fcab7dc27f050239e2b7ccf2f1cca0a0c9f9529ba1d24a6ab03c3eb2c0e0d4a82cc50520b15bde3ac87cf02e15bd6789902105ee3d5ab79c14302cd5bc6293852b0e9d4b7e1d992dea32705e490448178eae0d3c8c947a18ec21ee22ccc4cd0996154c91845978ade072a2aac61d0ce507163669696822304443d088c9119a155440b8599038904462cf859702220712b77c17903a15bb63c287b0add72e040ec8c108833053c20c56e988a6105a879cefd1e020bfc765486d8b9a1cf4436855121e55af6345826ea5731a0495c52c9a5920c72b2ec5c70b021d543e8920d02e2563c46486f32cb957c689f95f09a8b35143e787db1aa1351669887c11a6534666a287c10fb63462a2dd6bd0fb6516a461c3d111854c2e2bb930aad3706bcb4d51658aee4592932c75d24c9172e2bc85caa30b04ac8c2533983524ce295ec3d525794a963de92a4a97307dca5c53bb8a4e4eea9fac7cb27e93bc616d8ef0a6fb05fc9be4e078af6381a950c761254144362b3910cadcf598c25c56e58e32129438956e388fa1a32b70c30d0e4e1d3ab6fc7110e1612ea94cd2991669351668b87cf1a89516ea2d8d3aadbb0f7494456db8c5a1d3aa7ad4f52809541e3299506adb3) (ReplayFast.packedGroup 6 0x2576b3589530eae10341a595e525ce1cc44bd44018fca0f1c20048d589de13a446a94e512b9230648280230022006400f894b2a161d5cc04884d0b0223fc3e3896f0b8e1dfc4b3894f077205c446084ef29ca23524b3c94b120a008c0088019003e542cc02896f0b02255c4a983452392243a4abc3c32995252ec02890f120a2134ab589710f8e60242c0896f0efe51a41d389532392440c1ac89652fd658644a5484db012213447f896709da24143ee858112ae25c44b785c708ce48da4abc96722c216040088023003e0064872950b0eae243c2e485e3110a21ec4ab484d921e2134c0351618c9e5fb44ae495792de160420689570ee61cc439b897ba9d22592426c9050fde1f9c47f896709da17fc3ee85810b92178c442887b0bf25facc0786dd109a284ca7097f322c2572ca73975d12f63f82426c9670fba16040088023003e17c400c950b236e252c04995a5074e21343268956b01f0f1c0088023003e0064aff92892a1615742b891b724ce252abf6c64d0ca253ac4a54553876645c22a8c4e70b8a15442a985e324be43b2b5cc3c10809536e1278e1e88b701bc326845a9df33be4bf5454f8b8a11dc2a796b90f3e22042a885e29df306f4a6d8ef903d207940f6980f11f93be68af94db03d23be2a6dd81329b6457cbf6581391b6079c46951e38b8a11dc3bf91e2a9b7536c46a581191d6603e487915f124d603635987590f3d602e923891ab013243cc03c1e311dd601648781e712b5532e1d383fc91e7078c4794905a99625ac49f81e703c626b48af890493770b641ca497d82f24cb24bdc97b0c9e19544be497b937619444bd580393aa1cdc4f149cd939a1cdc4ec58018e6e22e2a70c58d2a1a5382bffc58d13855ff60f688e0934b07ac4d257fba752497c93b57f981ea5d9a484c1eb12115fde0ef81ed11a95fd62eb94ecafe714a4207858b13855fc60ef896a91731e5c88288b8a1c70f9487181852e595fbe159810c9e9315dc90b4ef983ca23aa765cf491df20b8c1768ecaafdb23440f188d2afd7537446a81e5121d5fa61e883feafc35f847934f379e7a5fa479b8ff0afd33cf417a8ff091830044011801f003225744b684e911811dee0088023003e00643bd42fd85fa3d2c1238f6491831f040b8483390662302bf3c1ed13ed5f160f38946934b079c475493383ce24da47fc8ff134a079c49952cb8b16151a4b0c5df035a4b2a47fc93303b2078c4b0915f11fd53a62c597c49e933be4a7482e105d63d22108c25b04215f962da85af0ae55f8e064808d02795f8673d82731ef15f7e340941e997b036c65e57dd83b23102bedc1d918dd32e669586b719715f661408f22afaf0794530476ba8b61f84beb4769afb21da43b58facafb33f843b78fb0afaf1f4c69f51cd80960c441055073a0e616348e656e18c5a5b82980c04b041d46be0b190eaa2ff1ef49804cc782c645fa662ccc50f8e1f4c6634cc5998a1f0466151a9a35e46a28f5c7bd23d55f560d98b6a9dfb024c9724e1bafaa3bf40ca8e1aafab06440c78e42a5f34be413797d38bfa0b62972c25d25ca0992be8c87500494ba6a02843725d15d3627686b32e995f3e1dc9580af9b072c2dd9134af97041c96757c984823eb2ba3c6df1fd9219e8c581ad2bfe1e1443391152e8e0ea2be3c5bb096d0b563ae82d5066d5f160b1854a9c0f1cec3ab83451c0d59963ac96428ff70e9c1e395ff0ff60b2486481b12cc95f0e0bc9420abfb15ec39b95fcaf830f94ac857bfa73e4c6294dc1f903ee097a84bd09725355ef60f289f6a66f14b499b41a7834e0e52bddc3c3080915e62e68578af7316a434657b782f60692189c31327995ed67d58f2b04823d7a44ac17311295ece1e28404a213442415d57b18bbe0f140d685bf072202dc13753af812a45e4ba4819d02ee4ebab74c02f2dd14a861e695910d864a82bd7c7bb25555eb63dd9650af5708f413145798af214ca714d5cd1c515ea61e3957caf4f3d74757828d1eed5e961589124abef175cafb57a3846e37fc11a85f900124dcabd0c50b25095bf62fb8672a677138c38c45e58c3a1c04351407580aa114c03a933b0bc90dc61b783712189043eb7e810eaf3f31ec3ed8c72a18f0124863579d8c424932784c7f900e5184e023978d06225e720aac5310c2604fc0aa869b1e115e7606880cb0956006c0b781672f37162c89650b5807242d210fc13f043d5a462eb9250912314c4b4842c5827e0b12447c853100201da20cc88f112210643ff8076af33010c217474f8bfa1d3abcbd5990d515e4ebc980bd01822f22bcaca070e722862bc9ca6b0186285ab43d6870bc95e462fe86a8af1f0c4c3a45691ad22055abc6c31326315e2e446854aa93305f4a4c53a38f761012928c04f2745490e92885bd24855e269078572af0f1d8419d5785812604ca8b3c6b922cd5d36ba69206a64f1f1c2c084e9264e132443088631102232c2f185932a114c9e2c087550b3616440b852318eaa2e728f5c7370eaa47aa6cbcdaf1b560c8c6cb4c2b8baa0e949934b9da80a1ae44408861222648c42424ae998562ba40f18b9caf0703d48e89377117604ca42fc85f0f315dfe1ed81d0a7f3023c0d14cff80820672615cc2b27f2457c67f53f983ce2e729e0c179223a4fe48ba4c2ba78230aab21c7cf07665602b0ed77f0b7616ac28990eb2c86))) (q (ReplayFast.packedGroup 6 0x2baac18c1f903f60adac17d28d00124da2c16c1d9305948fe004923eb05b078c54e582b83ca28c24a8c1d912a160a67a582e11e7d609e0f28a20845308a419d522b801648aac12c1d91879608e0ee8a08a15742ac40b582192ce2cfac0fc35b029e1cec780581bacda606ac0ec1e51465606e38998198c42187c896581783b22abac0ac1e513f9603e0ec8b8eb013077c59d580783ce2ceac02c1df16795fbe2c590d285373d7414d8fbea6eb18a49ba56e7adce1a9abf6c1df16995f8e0f68a18849738d41258fba82030f6c08057c98ac6159419b4dfb86fa0ff26fac6810d5136066c08dfb0a6237d2be2d2d31b495ebe1b983368a5307ec29585290d0218a430457878bd63772baac67b244137fe1578dfeae1709546f856f18a56149c30f8746adaf079c5cb56bd8dca1a9ab5ac5650aae0692b4ec5270ac2155c2388473094e498aa2dc62108d91dae3b5945aac7b19ec36e558d812e0342a92c13121e5535e01f81a483e30114b7c405980b20a5c0f84d63807a14a429680a72c79140e6bf81931ac5105e2ab958c871b105c1c68502a5534aa4a6b8e7104f239e2a6bc28304f63dda954ce831f0209dc7de4ff1ac923eba7f5c35f06962fc279ec6252de13c1e2f585ed0db5350627e85011a81042600c801f02111dae3e3876a9a871f6c6a14ed18f9e1daa449c8931da23fac76682f91e0d3cde79b8ff11e793cdebaa8f369da3224c7f582f105ea3b424c4c38529ad1d060f5874103da27924a7d5251cf9245e73b8f2304e63dd2479c1ad2551119e2e3858108ce48b246bc8d71312079c48b48d791ae253c0ec891691af235c0f080f7078a074448b817911e5235e46b81e5122d5a3e053812d09a20194bf756838f0a5a0aa0cc02f283159763bf965cacaf1f74b8550cd8252433296fc5132fc542d60be97868f9b1f3496f4f498b8a3d2220dc61b08350b1617782c48bcb19ec2f2402980de00a230bc617216948b63de922cab971c8c8fd55b78822572a80bd01703c1563e05b96bca99b53340f05297854a42442fa941ea4331ef490c432982e60ca2119d77d046520d62bd9296884f175c21344f989f256da3eac7dd2cad0d563ea83548fbf1f7c41a508583624212aa3c7bd2b1d5466a8c8234aa831f54aa347d18fa25502ae5d6b503c154d63e0969ca707025c9c1433d8ec60cf2a96c3110096059a20dc03b0835542e37e93ed240d08be117833aa9db00f494652658f0e4992a57c03d015652baa12c2b32849539e1ba9076a9c307a4a705399a73227e40f28a90a73307a49cc54e596f6078c56354e183c62862a6ed3b129ba27aa9d8d3b129bb07a40f18a06a9b3175cb4746d38da63fbaa67cff5064e40427b0c6eb15d11b867b086e11eb63d867b08e3304963eb27b0c249048e38ea122cf61048a3c8c1248f2c9ec33c547ad824f1ec1091612297c8a033177c2df85650399035634080d48e9f17b43a7500383f6002c00f80b126e53c368018f0d05c24062a3bc75927e94e660f18a14a19b048c73f49e993d2432e0f490cc93d3432c4f452499cda3a1414d8e5aa42f3d8c7f2829b1d6d46ee5c787c1172145ae61f916198721cdc61e5121a376448459f81eb14f944860f39476a0bf0f1407b935a8fb31f641d99120a01f05bc012817b115d3c460e081df11b5278e1d380110bfe180c00f85f1078245f416494ed07161d1c18d820f2a7e09ba47fc3a72b49078647f81d903c126461e3840492bb1f4c3e389e291ff3c444a1900f125e23fc0f08905081a16043e984e72afe221c44e94dd29b225748bc94e5012a4d6449d89910c9a1bfa4aec7d3125e1744a6c904729ba1604abf888122262184294840f0bf20064495895d242e49dc06b80e1038624dc3568917241a162c1e18947057a4f5c4e197850475411e20687310e721cdc48d94e9126d403e0f094d91286241447f80110c06008c00f85f100325fd43a395110e6e403ca68892b09d2411c28a8fd8a08f4fbca738fe0a01f53740f04f11924e077c0f0496783825cca478c73722d5100682f88f1208d078620081e122be259a4dcc59b22c526de89683170a8d269e185830d0a9925eeae5897982ce15324b3c3c5228e157c4b383c521fe532c30185f10e8e004401182d92dae084c765939911ed259ea658933881a004401181672b96152a426c3a7099b0f141fe41e18802177c0f084cd12662134a62495d925653fc4974933899a07842ef89a5109b05e42c590ff2a691336482895d0c0617c43a381e10fd221342668927134e26c439b89671312078cbe188fc899b180c2f88747099a24cc42689050e6e259c0f381eb122e5f0c475495d83c225724b3c8ff0bfe17e414486b90dc6417a4b0c6b907661e924aed7c5136923c62988f10899b079c4a141e1835a213420685ff081e007c00c83df0f0a25842e090ff21de45740e7855f0ae2035c92091370f361fbc3568709058e0434383870308d61334b1a826f201e04ac1ca83a90612098471289791226078447844cd920a160426689b92a59252e1ef81ad24921e6a460c8c1226d133647f89b9266a133421b89b6909b1eec42694cf11ab4904460c57122b9213648287c70fa65ebc4f14401920a10043e9896e880325bc47f884d3012235446089710046004400c801f1296542c48285810b8e178c442887b2cd6254c4ae840112b5) (q (ReplayFast.packedGroup 6 0x353256ac901120743fc55449019202240c56a81e32605351607a92e3189b031c8d84ad595aa240a592c56f03a12c0e96f91d095ab0e9c0ed81e3099a2d1a481ca8f1a8a0e9c54784cd155124065878c4d1202240c5c48bdd2606171c5cd8935126e160cc3c81e9035a0f144fb933120be47445e78ad517b213b42f1888510f659ac5ed4ad581922dd45cd85152c764b7c0458deb17722d7c27482171ebd240e0f1890182d62c3c6268a8f1a8a2b544818b2715ce24045818b290e962c9439c83451e022aa40f281b313ee3a4406493aa96071d642e4890312022aa40f281ad078a27dc8e8933120be2b0496f8b19173a2c0a981c1eb17554aae0f18d51951e35160f38af69a3b2c943e98b26989b1eec6268d1d11aa351268ecc4d1a3a1eec9558b2903c62f7a68ec7c117ba078c5934c4d989a34726a4cd510fae1f4c6a44d519a961f746a64d4f9a9e1f4c6a84d1db0ea4484bd48e450fa61f746a54c4d8f824c0a5e2c1dd13ed2c3e5e298c31a3a0764626915f161d02f605e8e78b187079c5e252bf8f0a4afac24c0bd1d054afe0d685df07be490495f9068ac9b0254c244b0f83c62c3a6a3d64d1199324e6498ca10d2e325a649c69b0d2a324c6a356cd879647429a4c16124d91e4e3bf875902ea0eec88588c71192441441b87930f325b349a4559f848a1b84020959eb18315342c758b189e62a22982c0f73102143cc589305317f04ec01e8138b17b62049b6813aad7f5afc57f58bb8f823242c5cd35508f6629ac5bcee11f6262d61778f98b16303dc287813901ee62c42b7987308f6369ac59c1eb11cd62c607b92088b2f03dc28784dd10fe16ec2cb530581ee00949be930526a962bec3f93b4b15b620c12198a4a7cf16ac1c95007a7ce3f027fccf7d1e5609c47dc4f3f8156437a642cc851ff23cfc17c9006adfb07646014f4b8bde5bf2642cc851e960bb481053b9a7723dcac55d52931564efac2cd3bf29a60b84c2c58ab85c6534ac54c2711ef5629e004801301a5629671a82711c5d628e2ad855d0c9501d60178074b1031044c4058a19efe3a0413b8fbab13f3edc73e82771ef5626e79a989b1ac23ecc1208f64b13b3cd4c4dce41049a3eca8a1cfc322863cd2c4cc40f082213640f05537a63e54dc79782791e3954de98f827f2a6d625e7d28e7705063eba3f8c2cd0fe16256207841103c2143cc4858938d8e197c38c587d815661f2c48c4d9222a1b34ac784dab11f02c409c588da7e204cac45c0ab2e8162260f181db166d621e7d28f7504e23c8ac42c7170c761c6ac41cf5d04e23d62c40c40f30e607829f4d3e91f8552b636681e10d81369e00e94ac9adb36d46b682771b4d61de9b59877261161fe00d800d01a5616676c98591d8d61f601e80d2b0f760b48605879951e076c5a34aa983c607645545877808204cac3ad3c303b261b2c39c50f09b561c60bb816e8333066cb7c8198b0df07645f7586d83b62a5ac35c04b1ce103ee07d9372a9a7534c7915869808a011c765586784164734936582983b23062abcc1d918293b6e38985172a41386670c818f032238c270cce19032a3b6a9a9c0f72af132ae9a98aca829732ac5b4814b15715cde01e94ed2e6d46962c085e2a07f11ec36250119dbe3bbc1718ee0a003010412a820a9ef3397c13d8eea9eaf4c247f84f47af7e44b277dd00120220b8c81f42739e6a3e1c1398e889ce33d5c7388281234939c673282751ce137567bc8f269b5b37546d68d689da73becc148ed29b5b36c416f8dac9bab36c46c482df05023752175cf4730ce3b841758f98b0cf0bdc16f8ede9e8f3c8c7a38ec6b0cb006c00680ca9ef33f1413a8f78a77b002c9de5863807e059ac2cc26730b10c0e1818ee0adeb5bd4c3182f905f63b4ac31cf0306063d2ac30c6232139617e31692b6b0bb095c8a5585b8082082ac2cd4d305ee615e76c82751dd51fde2f587f6b0ab1d5cb2b5095878e19bc84a875f25111b5636a875f2db942d61e690b4a487490ca1281d0b0a3058c0ce47818f021c8c3dc584ba1d237c294cc7d7253154265b08b650f7e2d9aa7bc77f29ee5422999c38b26660e4250ed85130962872c29c7d7195161460ec81dd140508b6164822d066547261a291c8b09f0544299584d83be2d5ab8dd71b16a9612e0ee81e5166d4a462eb92908f671e143d958498b1a47c2b83c0932e0e09743118262ae871f9438b871b0d865ca209ac5bb0b56032428480f70972010c09a56f78e6e3d228dfc47b237d4f269e4819ca33b0ebcb7b46f7ae86467437b4f898f0a0e527abcf2f1f0209cc7414e8d9d1a3cfc1398f88990b0b7c1718f5685cf0b9c0f48c84ace709bcac79672b0872d541af8b9e94932adc5249842b08f388c86f5845a10a09bac21c35d068e2baa95fc563257d50eea1d98431f420b7c799584385f20b8c79058419cea0b8c743543b9f623c8c1768f989f3b3e747d582e31fb1321617381eb287523ce1ef88f2956f321455a8a49156d3216c208c8506a23232c20c3491492321ac1fc18f00e560f65d381eb15155986b308c32b07717742ed86deb0730b443974e9f8bae461a72cce9f024639629b2c1e10dba4d9436c58378c52427242fc59d0b3e217c24a540b8e8a44c28dac57723694dc62dc85a928151e0e3c0878322564dc281cd0391ff560d639c8e44a8b7516c33a583383c6) (ReplayFast.packedGroup 6 0xf54049953f293208842ae906504ba215c8e947c5845a240469987c500ce16049d4888122262b540ec8cb118721d7487f8cfc95ab174cbe1889a9203174c11690ef1201240e1ef935a913708b44804817820e41b2265c6fb1132226c4309105214e132a2e9d2ab045b240c11685d322be2d1a2e9c5d317891bde34d87928ba708b448185d317ba35345878bdb0fa659c45dc84f3280222044419113220a1bdc5cd916f102d1bde11687d31a9a2c3c2e883c12ad6284c1fe8bdf17120e5c3bf95448ba756941168bd917ba2f6c6a68b0f0d260e9c3538b890e961ce47f3422daf7a240c8af81d90ba630a4630858115aa318c1168d4d161e59c462284f328022204442911310f659ac60c83a72f520ff4ab48c648ba7240c0ec822d1a9a2c3c2e9956b2f7a457c6318c650efe0f0456a8c61235a284c1fe8c452eb20e5c2799107280108b6bde8d491206457c6a68b0f0ba608b437b81d918be318c60c8c290d260e8c60c8c6318c25d742c0875728f91bde6a68b0f120635248af85d3078246b458c87850f4207643568c5f18c63114630869309ea455c9f696a2845b35248af85d3074e284ca7181d918be318c6148c070d2613d45938c6523c61dfc11687590772315c9fa86f7188a1934b264b27874e0f1c1fe4b23ac2604ea58cc7e72d712b9e287957495830224b1b4a8f8d361a5c6a5490392062f7454787d317b52a3e4818d4d0bb22a3c5738ac123562f7c87f8b9b0eb20f140d68d4d161e07a49ad89f7266203dc5ba97cf179d2b9e4818bdd151e2f645608ae717b62e6c1e28d4d161e160c5fd93a895cf43fc560d8791207240c0f18d1c95531d64be7451daaa21472481cd4d161e1764554890303c62c9c5738b1915822c8a58cd7bd078a06b42ef8b0f26b6073482f85651632478c594878501662302560d1ab16521d6495f8ac12f9e2c640f2905f13ed4afe0d693312f7946ae3f292be9a9f16e42dd838e9a9b121c0334b5f8baa0e8c39c88b893ab1bbc7dd49d383d62a3a49ac5a90b7212e2480c1e703b230e2338c9d513a60092088c0950ce1019e0338b0f120204445af890100ce2c3c088915f168e2f1449a8b9b07aa46b41fe8a13080a2ee41cb8b890f762f742e38bdb0e7235346a78bd89a9b171c96381c517be53d45e74935926a2d7e5d597c3260524d68af8b47178a0f0c5ed8581126a2f643ee8b5f17be5b1c5ee8bcf0b8e13b42f18bfb910a21ecb3594cb17112d7e49a83c30f3a24de3f38404926b457c5a38bdb0eae160449a8937258e07145ef8d4d17ba2f3c1dd85c722de1dfc464817110f613a4b358bb9171202548d592df10ea4dba088cb5f2d8659fc5af811122be2d1c5e28bdb2e062f648d68bb909f62f7450994011712220c39c8bfa96bf04445af8bab03da2f645ba8bab0fc627dc0ef8b47232643bc07b8bdf0fda1b7cba2c6b51fd92d7e8af8b47178a2e6c5ba915f168e0edc5af8bdf078e532c5ee8bdb17121d2c1a2873920292d7e5ed875702222f643ee858116ea1d74464887b236e2d7c0499745068a23fc5c457458fba16048ad877917721f26326851320e504463e481112d8743fc5a34111822259fe0ef8baa8f932dd40888bab17361f245ef90ef2607077c5a347c983da1f3c3ac83ad126a24dc4fb851517b616041a581df168e06b40bc911d23261fd406b80f7179e258499387c911922ee4326887b012a11bc210802510ea2e24b358bdc82232dd48af8b4717ba04441e0956b17b62f7cb5588c7220a284c1fe8b89072e1ce4a9a411196ea2e6c0888817af522f7a088d15f168e0edc0ba8bdd126a24dc981875922de232443d883703ba27dc28a8bdb0b0259ac40b8b8916be21d4b2d80932c72031c09d951101ae49c4ba48111179e10dc5dc51b98a2a46e2929d89b04891d763e5906e867b031c23f81b101d65b0a033c90100ce07643ae833c92c71a74ba2475d83ce5f0c61c433d867a079c87f8c3884eb09d47f4433d83ce32c461c833d21de34ca19ec5c92f7a34bc3e38cfd0eae464c07b8d23173a4764688422d980e1ad462f4209a7d252d48a1406792022c3c8af806702fa0f04bbe896303b2259492982c9074e21d4894822d066e0cf4134826b0eba1824012815f04120c62929d15f18c2172460c8ad518c65d741d197bd235a311492991ad188a55ac0e28c6529ea315a95ac2f306024ad2af4c4e103c1258e587890100ce457c0ec8c071426457c6318ad518c25ef48af9759183217248d68c4512c63194ab5925398be353e8ab888317f74414b22496398320e8cbac85812ace54d45fd88b72a1a444c2ad8d4f2459215e025885680cf457c03381d918ca0f1ca65915f18c630a463087570b0259fc2e48c192eb20d141d193412f521a5462f480f88f61b5c92996dc80cf59fc8af81d900ce30a22cec5112bd1019e8af8c610b02318c8e48067180e0f0ca65982880cf07944fb915f18c61dfc63085810eb225944b185c90772482c0b888c71192232c271880f10f6218cb359829074e21d41d298c317f6596c93480932c7202ec0638149027600940dd927100ce5d242ce8c571a9e121462258c3869e3e92b3fd15f03b22b5663187d318c124064808ad52cfd5c0e3dd87c721ca2f7ab3fd0ff30f14c0e3e08bdca3631ae49164e9189da5c0a6a7c6ad0d6a1ae462f967f18ad35366a787c10f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c6604d5797621f045d944579a7634c468b8d2908ae3482539d4b70fa61f1c6ab4a7194e61f4c5384ca58fc21f6c6524d7f9bde378c2988d7eb2031f6c3f08a76a04b297c3e98a5c99471f046515023a04a1e2c81158ff84823e92c1fc5e11f71510e0559442abd300f486e5443807a04c406650a1881e57a242ed41f104606b48504823854a21723ffd44310461ffc06890df022a60fc771543f83f641ea40cc61b0076090c02b8451103250fa534c62d2959017e02f825914d163f6386912ea6cb0ac49b258fb8c8a1a1c26882c721ca1b8aaa0c1df1691521631486a8a88f12245da53eda7da4ea26a0c70524ad29a601e81312909298e53184f71a812996373944694c7298c27a8a6494c729a427d8a62a49b189c9264335866a5502c7cd17113ed13965b88b7309ca2dba6a4c3e70d963522c7ac68f2d95565e01e9596ae4f03745d45037ae4e40da359d8f50d661ad45b940db979a2f042728bd681b3036406d8b72b1ef2d245a5864f168163d65f28b7d0d6e2f5ac79cbaf0e6e2eaac78c5d12d9563be2039120b1db17bc2fe86a2b0031d543bf9800b0af615c76358eb97e60d3c61158e98b9e45ec4399101102622f40dd859f2bbd639e57b873715f5353e23e97411a9d6396022803f2c753a660618e98ad2f5a5c61a58e38bae4e1ac70cc6f25ae31b2c6fd66d29e915f63bf857cb1bb616c105804b03394f369e688b50415636e6f992aaaf2317bcbc858d9ab1e2622c6bc177115d63561008359060d5efe2c5914f2f7e5e6a117c763045d634e1dc920aac23142423d9611230d6346c688b2d0d362c42c68c6950d2e2c52c67c73d25e22cc2c66ca9d25ae2abac65c2df1ce963260a293b4b18f031c457817702f63132b0ad865276934962c596152261259e0de8966997b036465e436f86de0dd419b4cb399661ad43598cae9967349435c8cb2b18b11ecbbc4d598e7a1cec6ac58c38baa43c2c4dc0dd29fd5dae1dc94f78baa53da412c3452ed508a63b182288ef30a047f446bb9be204da33cc75706961de231cc1e101ee620480b42cb82b20b2c8f04101835a040210ec67900ae18e4147821d104a1aea0aac03902a959be9fb966eb0f31db47dd4fa3803a3e8abfdd4ed014e1fcc12e53bb81a2175c9dd57ef8e6e19dabe7c5d70a915ef68999088af5f1dfc5164e918d663a42bd1c45d0cd95e5e3f788d522414bb60b285d725d9493e0a4924eaf1f15ec39b91aaaf070fc48b84677869619dabbfc3ab232919de33b95e4aeef258c25b576d87b243d2bb5c5cf02a25dda3e6c7cd0766210abb1c47b020d4ec608a93b08a9f139c2a7575daeba5d8a9bdd89926f5415e063905694930fac52444678fa6119a3a0c3eb0e81087e170821ea3d715ec8f55441a3225102a98c1e72a614b6e20792da98cb1e1463254ed825653b2baac7032ea956261869588975708b45d555698b1655a2bb0c6c30d7a1b240f08608abfb5c64bb052b1ae324ac2433c3d710cd48be2b3922e9023174440844198b9a57f201bc03708314ebe20693aea2a315ac8a84f4f874e3d3abacc57f2ff5087e123821eaea318b4bc7572f83f25e8ab96c6252f2d4a863f292a0abcf07ecbb6457d8afa579ab44c14f2ed5585639397ee862b43ac18a8544a21352b4b4491088d8341ec3609614ae4b19cc1225703836211fc8a956c782f2331ab61c3e70da154fe907953ead470b348f0569581ea544cbc1567fb03219b29cfc16529b14af611092bd11764e7c12e564d82b65a6a82bc51520ad57462ed87632ba158e662c84e718a1587e23f90eb083a14440ad90b6a5b717c430192daac2744fc3dc528182f24a023c1c40f082257a2368c7830da1568620e84ba9fe722ccad04227830e089c19c4f43a02a3d0c1768ff2abaf49c4aeb55cf8e1a04f2abac1e10a1e6262884d4ad221155ce8ba9658aad30584a6c55518d6e587aaa2c2a70dc5419eb929066820f0f6c0838b2509b554fe0d683db2ed2040290fd07b243d547e212854aa60b528c98245518d721544b2154cf82b6547a7b5c4db03c13516a678f6a916b453c45a44238846152a593c693164d060e2eb80f5067a0f6cc4081d120ce060ca89802511763512a89c1f903f60ad2a7ad08f0d454dbe0f0936ea44b489498245978d5a165a768c3eb1da1530e1b697aea9334aac19d52dba95a104496d81e0947b0ecc1d78a3ca92f126c06850798a5e41e2a3ec0f723254fe6151825ca60705ec03e81a4a57f47bc89049e783b2279a955c57321d25d42921c1071201490687f9120a3ab0ecc1d78abaa357475429951918fc61f6ca4b506d8cd6582a1f2c3091ce10cb60be87612a260f9483681d1248603dc0f0832ca2731b248c8512b8bd6199c2f3511182be4fe2883c1852221429eb97826ea0f305440a5506d8ec20f94a614d1d9a3a44da6a6ceaf22723dda6a5c3df20d10a6e14d8eae9a931edc3da85712e5934be1f382ba9a5b490468ec3df0ae20742632c3df18c706b41ca4c61893612ac2df4c5f8dae07848954c57849a3c92622c5ab039530a607b9694980f03dc83c4bfb8ca61bf25edc5d901652f1635b84849653573c0894b2789ea1bea3e2c7c5045a079c69647c5845a1f140f38d2e8f8b079c3e24ad58eaa1f32196d50d0ab649a4049817d223a58e40ac91d12ae6009419680ef00d924060bc977e90af) (ReplayFast.packedGroup 6 0x79c98f87191cde14540618d1ea63f52acae7424b804e329481294ab0c52083c0208f5d1c6a39e412581250e1a3ee2922c1310e310906203824126423ce4811c12d0bc23fe279cd7a705725cea74dc0d1264109062038240843b3ddc7df821d1c69090674d8f39048120568b488149e734c84bfd82b89e2f101c3b54241880e090474dd73b07cf3d747bb828f1f7d090665282b904860904095932084830ae415b93210482029c02d9185007a033cb42810b07ce1daa120c241315a3c5a6a4c2811d35009e0138fc28f6f1c8caa94027880e009a3c5c1d9187511a679c9570804f009c63e44579f763e941298e3487ef420452d405f87821bc2013c407004e017c1fb871b08ae1dac36584690a2a1e2cc7d87b704aa62323dbc45707ee1c6c2349437272d1e2e1fb871b08d21454b05811500be115c11f80270dca4c7c954825521125a3c03ace351d5e3e947db8fbb0ede01d2234c05f0ed61b2c1fb871b004e11a4c7d961a88d3017c22b83f70e36009c98f92a904aa5a3cb7d4457804e017c3b586450d96439411b43f780be0fdc0138257263e1aac9cb43f7804e017ca1281f90ed61b2c3c794a11e7201ac871931f0c465d842959245321101c69ed8e3480bf009c38987170c82017c954939704ae188c9e797c7004e4aa49cb82572e7a0fdc0f3807119865dca038c25708d20104aaa405f804e1c4c38b81f900be5b0403895750a2a4fc43b584570cce54e43d995eb0546629c97244578ed61c4c013845721ca528222bc0710e261c5c013876b0a2e5b049e7861f0a2a04b428780bb07ee079c1518d490f6e1ed42ae85a93032115c8118fc10f1645ac0e18ec0af8f145c3394071ad82009c389871700be3d0403897c72fd20a94872872aafd3009c389871700be5beabe3d6c1004e1c4c38b805f2e7a5bee05e9024a79f5cf43c1864103f244fc3d995eb05465282038d6c11e82009c389871700be4f3c01383f703ce1c4c38b96fb01a2144465480712ee55bee02f8e34ad83009c389931f1a33095ca53407180e23462b45cf3921cd578632296fb25a957362f585ed320208e2922d7ff224137160048dc4804f3f0c0138f5ca0db15c4b454f6d808e61940b384269e8302ac3f94e17ae82100a013c407004d2056a9c87b0817b491471a402798fa02f4013939707ee079c70b8f4104b61c6c28a941d10293d0605e80272c76009c9cb8e17017a41b484483f703ce3ef473c8fb7091e347a40acfbd1f4a3eec73c88151f6d32760f381e313dd1ffe64e8e34817b009c1fb80bd2049009e01395cd0ffe02ac7b693f08fff009c02395cd0ffe034c28a983e8fff029caf04027ab9a4c7cc4a80ab322e385c7b6987f0ffe4db438b812d263e02ac11f8e35004e3aba3ffcf4127c5009e02b80d3004e1ffc7df4f6d8a2a3db438b561b9a5a5ccaae6ce172b9a011cb0d56878ed61b2cb9d561baff6032c05595e18ed65e9caf0973aab9b4c7c05591a104ba385a9edd91d1f714f3e98f80ab0cce645c06880cb002240943b587b3257638d492282a9305d491608e8eaea1a3114cb4396e8a1731784817508183da07945d648058bc24022268c63b09a242023fcc8050ff1428650a81e714b5385e70b8fc2a0530284805c05d00c1329ebf48ca4993b048c73c4a3b993a1f4c6534a3994721f4c51d4e179c2e101c6524e179c2e3d727b6d3791e831b2c3b54e179c2e63fc792949d323d39760f28a5e9c2f38d41238fa49c1f16acbe34cc39c2e397408e8e0e997f330c65f48a78b52229a74cc5a9248935560f38a909aa706748904d218d363a6268fcd210fa6347a650cf41194131f6b608d5294e735545394c7b98f61f0463e4a1f83ca076450f4f4d893e42e27a0c7cb30a53ce687293ce9c5327e40ee8aaa9bb72cb43e98b2a9aab1f746aa4dd38646374a281c5031bb5317e301841118be4282710c7dd2c35330e3ee87d71985350ebc490d0848709047148f668483090412195cd1e81090671082411c85343e27e8d431a1d393e7b693db201609047a64d438fc2350a725ce4f205211547254e4f889e11447274ca999521f6cc5d4ecd9dea3ce41708ecc9deb0b7c17b8ef4a7b74f6c7b6425184a23d3471082531e810946128824d049e393a128d00b04a2390a70bc1190246385ac94c237046a17ac004820eaf031574bc04c7998f21f4c63d54b1846a08dc00994b0995332a43e78c8eb24f461428594589edb3db478b824f1ecd2a3e5478b0eb24b4adc9545923976264860f58a94b23f3eec1248fa4b23b047c757591b9cf20464757591996ae1f3c5b3591783ee07ec98f59158026002c050591396ca1f045b359118bae6062c81d8f317615dd6bba87e1320529a60fb8a68ad831f8cb60590f880e5102c86c9ff0f8227f2bc4c5df2f115dcebb98a5eb203004c13748158ede2052812d9012049642e87286f0b21318ec31186728e531ca4bf2590784be19142f355458d0e1914aa24d53ad821f843ed8d5287ef101c1fb59059672036450259038fb62f9a1fbcfa51f860fdcbba4ca5994a323c3e98c8caee3202c25f5591aee22862521ca410fa6290a651c7c718e132866518ca087c70f8cac848238162208a6abcd570fb61f3c5f5571fae3e2fa43e08be6aeeb2ebc3e98bb0a96f2f943e08be2a6972a1c0f48a0a94ef1864bba8a7699834d2c5984cbf997e)) (q (ReplayFast.packedGroup 6 0x8762e687370af629ba03ac57b300101c67e18027843a01c4032802700ea509417383e321221e3c87085eb07ce1a8c38c812f324e191a1f3d78721210f8e173821d00e201d403281f9054a0abc20383e3264250cc0958d632b2e46142c68c7d0ed657bc97585712b850f8e03a802727a60b9e10e807100ea0194173878f080e115c65242e7880e08740388075284a0f8c013807505ce52ac10e8071055e101c03281f920d651ec2f585f904a21b4465442e785ce101c10e807100ea50941f1c3e30ed50b9e038821d054a4c8403a80270c520194a3d906b0bf207e415786d1080e491403ac21d00e207e4013807505ce095420393db2fbe4c84867876b29f64aec92542e780ea08740388065004e0b9c9ed870507ce5f7c99095b126d21dac36497c125c90f9e38282e700ea087403880650ffe0f9cad847ff8e0a0b9c10e80712642216c411470585ce01c410e80272fbe408c99043e7ae021caa173c075043a01c4032802704ae0b9c02387050ffe0f9c9b4840726c61daa3ffc0a700ca04b438c8407058e1dacb8486c902251c161738071014e087412b87f300e204b464c8407238634d485c876f10090b9e17384070ffe4092173d3db043a095c013862900ea01c403284070ed60b9c38c85150d5217d433e95eb0479191ebef932088d3392c72642e7843a01c401392a70279090664e8a0a80eb01c410e8027054a0acc157824100ea096412a932107fe00f40538c7d24761c6203ac071043a0acc157807518fa07e401382e704ca187438698990da21daa173cc7d043a07e401386290ed653ec3d94075843a01d40384241843a01c4152824101f2078415781f9004e0b9c36886292b5d0b9e10e807100ea1daa120c12b04aa4c8203ac2af080501c60388ca7043a09046f5807521ca1daa03ac21d00e2329c1208df10c8a37ac03a80272d02331453b8d4d296a646a120c071194e087412084070ed6439412c82550bce191cb764241a7b601c410e825504b2329c03a8027320e1c1420390250ed61b2487182e70132343c7dc4071848235846538027147211a46618071296a52ac3868d4d04a231e2234c02700ea329c1208cbf1ac208748128469148532fe6628d2f14ed28e61208d61194e087465f8a7318fa11a62348d4c856317ac9b242419ac2329c03a821d03f2009c3229125047200649ec92c504821c140388a39204a094431492a0848309041588c9e9ac3329c03a80271cde52d46b08d4d017a290a6b0c0271cde01d433d90d50e0a01c46b050d5848201c4256948521aa0992962c67b0db629dc38280709cdf330c03a8d61880e4092697ccc3296a3532653c40718fa4b143b546bb8aba606a158ccc32956094203ac02700ea1aeca5582b11a5e329ca5a8d4d1ac21c640988251080e5e7a6b0c075194e087415880270e1a19047374ca79a5e0ac401380750d7652ac6b08719026209446538a3a9ac30ac410e80270e1a4b84af78d60a5c34b843b54d619ac204ea970c21d25c23584a504d2f8562009c03a821d0c8a1c146978e6f9be204ea697d4590563009c35d82b1296a34bc6a68cbe9a5f0ac401380750d7652ac10e86451be217941288c9e8563643c158957118f90ac610e82b1080631f235dd3db1a5e01d410e80271cde1aec38c85151e2e50e499090e5296150e631499290d5219f4af54e6fa7b634bc3c18075043a07e40138f172bde39bc3d982a32642083c004804104764b8c9b2c5f50d5139be2f5862904764c840098e6ea4af06b48905245804e18a4107804108ae32a235dc6410e1a1aea854c6810c52429a697c075043a009c3228d2f0e0a04dc6f882a727a64c82697c21d00ea42a4013867b264218a4697924524ae4d94a2052578c8a1b746f896baa48b495c854c645054e5a2a697c21d00ea009c33d84030c8a5e9415890a880eb50e49ed821d00ea34bc12c92449a5f50e49ed802729421c6413285150c5237d4a1c84071a9a1dacb9d8d2f0f0a1ec48a09120a9434f6c013870d027501d6a1c93db043a009c203807504aa096499087190d021454354876b258a43948954075804e4f6c372823f022a04dc971870d0a2e09948448074a8734f6c0138701287209940498f170d96641c87198eea8b3087414482b107fe5a1aa1cd3db004e0874382825502754d9632281f90dae4d9210ec21d27b6009c382983ea86f079ca1c5257a4ae18a499053db880e31f29e7cd3503ce2f8298fd825175d433e0959458a0f3078c5d75027808204f20a5c14b20f2053c5404f6ba6d604f279cc74103d2433a726d02f1c9a114c8134c999f721bd47dd4c83993239e2640cc810f82320a710c7c1135d347e20784111ed50876203821d004e38843148d1f1e2d388663e8f17043a009c71080b11cdd38867108027043a3c5c0fd86810f06097c40ac61d1029347ea7d868103f6347a710c027043a3c5c73780ab016238846528e4f0e1a04e2737d2c522313886013821d1e2e4b14a5a8ca5204a393c73c870d19333abc08d8fb8992f18743544a7199321f0464b43e7814e48ea125d5e30bea44ba120ce2114e108762038c7d080e1b94120876b0f3a092c11f8f3907ce39bc38c812f043939be11f879d0dca096c10ec21d1eb90f9e3b58027048218a40fb94fb07ce5cecb6197329a3f45a4b76424b8482009c1258ca5295618a410780412eea) (q (ReplayFast.packedGroup 6 0x79c2e38397216e1a54b9588b722261f640f68b6b141247bcc0250b78efe171c1cb910f118e441434a972a9a030d840f381651a022f9278cc1ed143534061b081e702ca1a542e38be9187e1f540f68bc11436476465ac1eb152d30fe0f381df169d132e69c92e109953016602946b169130160ec8f1895e3313409c49efa90e308a1fbcaf3216e2bc21b0c3a706c2059453983f7263e52fc4f78967184527be2c0877f0b8e0e5c34a96cb116e22fc4b3973322262224a0992370eba4ea43568c372d2e30121fbcd3d12ce31021b0c3a702ca29cc2e392bb07ee132c4f7877f17262b7c68087550b0230fc1b043f78b8e4f3c69c8af90eaa16043bf83f7187f4654a3e91d90756344c0b849efa576059453985c7072e132c3bf86952d9622dc45f9113111260343ae920b075632d42c085e3275214048ca8c3f13dd32d657d8d27248632d2265c5c7072e2ecc57f869503ca2984be1919328fa476406b8d131a5632cc26552bba576059453992c50b06062c2e3839725c21dfc34a96cb116e22fc8898889301a1d740f185e327522ea45b6983d09c65d8a970c1e317654b160f18baca577078c5c952a783d62a4293fc1eb1525476e5a681dd143146ce7758fcd0a623f9a8cbd5d512b145562bb9452907720ec1b4489f83f64b7444f511bacaa019a883c5ab0abe5a5261fcaf309f613b461f8af0a16f07942f189ef09da30fe8aa8af4956b13b435b950a92971a547c04897a69e52ec433c1e903c62802422c1d9152119e60f18b488cef10b4c0b8a94885b078ca31441983c6076c2f18b4909f62d021f2c7150f5a1c6a120cf3904810d860f28a4c82cb0e9c0b28d3b02ca0f941b090ef08310d861d3816507ca10b433c867703ce2a544a0886716f60f7c1b09197174119e621683e502ca0e9c4a586778fc207040f58aae885b0f940f381652fc510660f397ec87cb05941d38bb107ca43bca2e43e582ca0eb61d3946e8613076461f416587ca0eb40b28309074e0f7c88390ef173e2a4c4a58349232e2de21f2c16506120e9c5d743ad82ca0c241d38baf0623077c5a5416582ca43bc2c0816506220c241d3839723320f940ef8b3d0696513c20c8b39075a19dc1fc8737108a2d1c43d816300f219e459b864d0ca219545a488971dd91066184831107ca077c0b283a723322cf41a5944f121a243c1cb879b236615c45a1869b0832331c5a343e5874e0c44184982082cb059418483a7062a0f7c883894b03d62a14540834b232d0c561d3912082cb0c541888309074e0e5c4938923150e070459f83df10ce2e4c46a87ef02ca1a3c34d8ba70a2a47440649235027905961a8875707be248c49385810b8e4d0439898f3227623048ae91d12ec2157c0b2842d0a950c5618483a726950c4618483a72ee90c261d381e706120c440ec90ef18790c4618490ef062a0e9c1848875233217540f383970fa616041f294cd03b2256461191db0a2a472c18888ab1162196c88288890f2a1a3c55a90130b164e7c2eb8cc720ae446a55ac9590b021f4c1018ab50826032462680c7216e62e47769405186d472e39897cf22d50c463ab91cb0ee62fcc326809324d20c4413251b390ea0e9c3cd833d0aba15c48d951db83ce30d473784f32ce23bb2737c69b018617542f1888310b2441493f8c2a956b15ec39b91db04050c5618490ef074e1fbc63e83090baa079c1cb83e512ce30ec34a87d51dda025455a83150d4e3fa255ac1e70f8a45ac737879487cb0e9cb994309874e1e140f392a707ca533495d912107be06b44a597691ffa078c46a88c126b647443838709222a4e546328ab50612091295dc3a7220e44821f2d2a7074e5ccc481894b11aa23048ae8063222a1b24381936907c94a9e1d39796a48b1cc439b9244a5430764c0e524b83b260aa922d7cf045948ee398873725da08b28e1c5892a3d2c9607b8b25180d46ae35b86d189da132a35dc7e50d96230c1e892eb0da216a435d44238b12108a412c75710490f961f28c6489ab1f4426a9334a2ff0644c2b4347b0860d1c1a58b628ed31cdc3b48fee902320449d94b6f8f7e2dba69dcbe703ce34ea892cbd503ce34a269bcd3703ce2f8a87ecc3f03ce2d32871d4f5203d435660f90d5184143863de94f6a1ab1ef4bc750cfa41a482c6804a438b9a290a627c6950d36313a85ccfaf2fb239da811c2811e4d3d5e7ab8916933f079c5d19171173524b64cf81e71259404e61c81e7168d289651281e714013bb661981e71681294e52981e71419332634a8fae8a6f313425d435399920d4a1a6c18b0a6e0d346804e6f917e067443896229c7f2e3c71f8be69c9b2cec1a28b3c997f32fc5f34e3f868a2e82263c435098d3586baf975a99733bb40c78e3e996732cc65c4d35a1fa5b2a697c52731bd343e71981231ced330e88283e6997f2e3cc0f8a94995344549ad4ca78d2a106207dd34d01f5327694986dc86571d5c1954c9982d62e2c548981f17b10ed60f383b5075e2cf263cc6b920252dbe34998f086ab0eec1a2917e866b1dfc3aa833506a929be87f8ba0948717445874a398af61cdc42dc5cd2355208e0928e5a900b14dc55b470594be1c144fb47ff95fe2bf457b87058efe483487e83e68c8f0ed459c45538ba62eaa1f3c5cd2bbd0b9e0f382e716dd0f8e5bc8be90d722f4a173c1e717822ef45df85531771) (ReplayFast.packedGroup 6 0x32a2921c3ab23a947ee57c87cb15fd0e9e2e481e715f22af456f8aff15ee1d743ac86b5077215dc1d34d359a6a1d728edc1e723de09021d3c8cd261e222427d83a6a3ab06b40b2912923160b2496c51cb95762b9457186b90a9d470e102831ea20f0f3c9969107266146e611282a72c2532a64608ca926213fae7f598ea99671b9465951a98dca4a620a5c52f0295353e23f8d4ea0971f74825519d8a5e633a5a3c411168d055617781549a3f347c9be4f399a3e4dfa77ac1652351219e3e5974c86bb076c433432b86a20caa1a6c35d06990d4eb038352843b1ef410e4a398f7a28e2268c1151e710ab615684d094cb0bc477a460b8c1629923dfc7bf2f5d45c61fd8fa4a2c362e46e2515582ca5cb2809c22d2025451615395e0a2530594894510f82ca47ea18ec16506390c7e0b2831e8637059418d431982ca0c621d4c16507514426259924ca0f3181c96d4f3d82ca3cf20f8c16503e1403e0b2954c9fef05948494f1982ca51fa3c6c1650f1939760b295fc9a03403c0b34cc3aa2644225efc01d2e050d861b095a2865305941944b47aad2587a0ccc03f0331217e0b298668b2b165442f41a78f12069a181c2f906052c9e0b292c8960b05947fb4ae782ca541252cd8831e2928f611f959e93eb4b6c8dc434783ce0d1a40bc789254513be4fc89f309fa13bc58288171635041e27689f32d1a138c276810713e9210e2738b1a8fb71f5c59343f7965e0ee456140278f76009a1d6c47b0a124d548c381ab035204d401241c58bb6071421e850f15ce03e42b085a70b7204e4c5f9122874f4ea41fb43158a2a04ea173c47b0a1258c49aa8c4c82cb05941738315074e1f32173c315075a0fac4218315075a079cbf18165075a0fac18a8d3b035a1f6c1cb97f923b25b1c8c9947d232a0b9c06b912507564c9a421c1df21f90eb642183150759267e95091da90871f6c0bc9421062a0e9c5d88e5d062a0e9c69d8755176217240b2876b196e1f6c8ec947d1a2e2e7489247db8fb6079c18a99208fb70c541d3945e87f305e4b77431582ca0fe418a87db03be05941fc83150fb60e9ca1e47db874e0ed65a781e718810c5618a81df062a0e9c3e081d912ce2eba18ac3150f820fe43ed81e7074e0e5cb998b4b076a2d1cbc1821c876b471c03c83b51fd6210c90647db87f20e9c18a88750efe1f042e3836102ca0e5cb9987e9187a1d542c087db2a6a22e445b88bf0c9a444c444922d0bc61ab499d47db987a160459f895b12b21cc48e59161186a058c2a48e6f09ce169c27184f3186e3bb4aab93552386009237cc4f31cdd0c5618a83f982ca0fe437c899f03ce3c640f387db072e47648ca90ff2d8e2f041d58ba317d22f7c2bf97ee933f1be41d383f902ca2eccbeb83a7136a26cc43a8179035a1fd4bfc911d14b22316b1b80248df30fe40b290b7074e34041fcc6f907f2231487f839703da5f0cb638a3d221d231646283f98df205941cb83f923b24654a3e97c321fe0eacb6381e70efe171c173857f133e46742748bd322e22f3a4cfc1e7133e2e7a1fcc6f903ce1f041cb81eb23de43fc8ea8a852836233c42383f906962a4a462c7410df3330cb6383a7048205941d387e906c241e45d785810eaa2a1c3bf87c10b8e0e5c92091ef17262db41a883b9118a433c37c8170a0f30e9c66187c1072e49040f191ef18562b7c57d8abd0e625daa615c77f0f82078c8f78abd15be0ee490588c7119a44144448c2b27fa2bcca0084e9228a2bd2661c39720f20e9c12087058efe1f048ca90ff07561c1486781e5118e2ebc6618baaa0f31dfc3e085c7072e0e9c83c91d921fe4654a3e91550756433c46388cd220a22242f1911b07ce48de68a84e91a4d41e62a987c1072e49048f7919113b641e28c8ca8731ce2bec55e976b15bd451607b8c070ade4822887c1e731f2285a85bc1e71969420611d82448e0b1c1452e4d55a4a651ccc4e4a1f943e07640ee8a1a943f2d3c0f28a348ef33cd43bc8e88907b20f43fe4a05943e2ce40ee8a049a7f1b8c38a4b758c8a1c6258bc417034127fe4ff81e303d2286a4ffca9703ca27fa585d57f280a2f3496f8bc094df55fca028b1725be2c2a37cc8c709c6193488298f50e35132e34a86f886c3132c1d3836121fa077ca3644cb82ca0e9c1b084cb0f9b34fc0f38bea89970e9c1b08d3709965f0c1d38361072e0594a208d3b0eaa2dd40f38b7b0f9a0d2c5374b75874e0d840b2944109962ec472e96c7232651f406b8b7489970e9c1b084cb074e0d84c914b759a625d3469444cb83ce51721f8c1e316690d861d383f109961f041b0908121424f3c0e090ff1876079c5a44a759aaa2be252cd11d0c7245d24eeca8b15022a248a28a8c87e3132c3e08361072e29d40be8a5907d6079c0ef81ed238e42dc4ee83b307e2087480989f72e0a2dd285bd0ff169529661b084cb14ea0e9c8e3817d0f82171c85b896721fe5ccc8b0917914b230ca85bcbaf21fe609253ac3a7248127762e381ed03ce1dfc3aa917127ea27dc8bc8bb893b71dfc3e094fd0439132e0b284cb17ca059426581e71a7227744ed836103ca29d40f18b2f15825b34b9044cb86c2059426581e703be43fc5a744cb8fae05941d38bb309965f72680c1651766078c57f436182ca0d848c88d01216e2ba43bf910f119e211c1d7839707d64f3c1a583f8a16f)))) (q (q (ReplayFast.packedGroup 6 0x13540f387051346266c4d784e9086e46548c997c30efe0eac06b9167130d236ea3e88d9118b0794382c8c309aa079c38288c5136a4a0453048c589aa5f0c38288c30fd21dac26a81e711b623149408a5d14be28fc2c0890714ae242c52291c921fe2932485c8c303ce28fc26a858b0a4e05e42ef816502c657ec51b890b149a56ac10b8f71036a3b5a485c58b0a4e05e48c583d72ba2242a483c77f1186079c52e84d50bbe1ae4233854f09da295452d91af120d23160f388c311b61354382876b0b9206b49408a5d14be28fc52985810eaa1dfc5ce8a57118a57dc52a84f32efe05c2485d0912191231652d969f0d6a119a382c4d52f86230c3b584d502f2079c46d87051a7a298469981ad223a43fc3fa8d05104a337443a917511891c1646184d503ce27c438288c309aa079c4f5890b23b2297a485c8c309aa079c4f988c70cb6441448549eb918643fc4f5490b8efe230c26a81e7121527c646184d503ce27c4382d47d14be230c0f384d528fa29744fb88c309aa079c3829195036a0eac87d49f1918617240f389f11a7632dc68b92311a5127c60f388c309aa1dfc4f988cd13e22224688911b280127ce8ca90ff0756433a4f8c1e7118e233432d91051112481c8b192369217458c48549ed89e650024f5c1e71962079c67e80671552348a485d1d914b9241e2c685110bae10742a28b470972583c9dd48fd9016477c18d42cb82f24474b8282cb0c720674807917491ab07f40fb831a91a303dcbe647dd95d21f5c3ee8d089187457c26a42c385861f4c16187c11a1503ee1e780fa8fff06d47b347b580120054680447582f211d232ec6e71fad11d60e5951708e913be0fe85f303ee18143a3831a89ab079c1568241020f078c0834425884a33cc3ee8cf0884b1f5c3e98cee874f15743ad90d2858734343e38d08820f041c1d382c3084a1e144618dda85870e9c08387bb078a0ab43ff84250f0a467c99587b51bb61d6c364906705b20b0c6324425820e0ab426a43a7884a041e15687ff074e1e1487f865d1186041c2778ae914f62b5a083c7ff074e1e1432e88c321fe0ab40f289fd13d627ec4f68107068a583232ec3a7055a19740f2970d13f119760f2865c9087149c74f465d8dca43fc0d683c50ffe0e9c3c29769055a177c2e489fd13d623444fd89ed074616043ab8739104a0d14b2b822d2e224d044f8852722ba4d6c8a484e313e61a3c2c4841d0ade5de42eb847f09764ddc6a143a7855a27fc87f83a7055a605415681e513f623dc4f644d583ca64321d3c2ad0ffe5372156c3a7055a1eec46a42ad83c60ab41d384d501ee34b4b4c8d1c89ab0e9c1ef82ad03ce135487f8adf15f6209457b87570b0223f447d87ff06a6172457a865d14ea2bf41d187392e224d0427391d10d1e2bcc21480c92c69197615681e715ea135487f8adf15f61d5c3ff835309da5c4457e44d5855a079c3ff8906855b0e9cb8681e3055a376c212c7d70fba2cc2156d0ff12161ffc1d383d3269a1e142ef85c90cba06b4460915d20be47bc9ad97690d5a157c2b2856f03c2210c06b93ab17b6135453d8a6f084a02349ac846d0c760ab436e97d318c929ee5958b2d199a5832537ca6f14f60d143ab97110e662c2253dcb072eb22c4a537cb1f163a2c0439c985489ab2ba45768aeb15ca2b8c1d184d48cbb43fc48587ff074e0f4c9a687850bbe2c940d688c122ba47bc7fe855f0aca29ec116816b0e9619740a8919d1e0229bc78583251da929ee2eb9077193a4e1a537cae909da2b9232ec22d0e6a1974903484394de13d44214a6f962213b4586490b8ffe0e9c485970d15ad242e3ff83a707a62b642c08adb0b921f5c82f91ef26b62b4c55c80d709da178c440888310c24414a0a859b14590e9e0f1890b074e43fc0f38aff15be2bf447b8afa92171ffc1d381e7120f078c56648f9873e009a1d3c3a70f765eca47accf719e90fde53d8cc0874f078c8f783f7074e23d42e4863921fe0f1447c8b3515de242c59091d116661604b3590f714dd23e68a3855f26860f143ff88f50b924bec47c8abb07722af435c8aa9173a1e94463865b220a1cd455f8907162a2c0c5844abf874643c43988739270e175c5894abd963e23dc58e4abb958e23dc56248f991f22aec5768ae523a22e743bf8ae125be472a47bc581239123d628788f50ade05fc98248f581ee447491247358b9208b48da919d309d0fde8f787ff11ea2b7447b85c9157243fc5658759078a417c8e88ad315522e7456892df159d0e9e0f183f723b6079c1fb8af923f62bfc3ff8acd0b922af439a83a715be41bc46388cd220a22248ab8afd03ce0e8c8788b6f0e624ff239ac3f724811cce27d864f25f90fde3ff85c90fce06b41e290ff20be47bc9a181cf01ae03a4399839703c61b7c39a8b2f15d22cb456183f716361f0482047358dbe46a439a8abf18562b2459a4c2b87724c5a55fd1a9157d2b2634a8d3523562c8255fd4e515922afc34a96cb1d2222da39acaed15d22bbc55d8ae50d2a1ad43684733a5f24cca358ce2113651abe91692a50d621abc39a87330bd11ffe3ff816519511ffe0f187fe91b718e446d47ff8ffe079c42696be8fff21348ed81e303ce213457f8abd23222b7c1dc8afb15fa1ffc1d290e104821cc4615519187ae47523ffc1e715fa0e9457f8afb0ffe490c8c84ca987be) (q (ReplayFast.packedGroup 6 0x4ea45da4c21a9062a2a60ed3872712060419b4b479c0e2d1c63b4c0f83ee574c7654c0ba4a637acc4e4c098bae5e6a5f8c58327fd2f6e59d924714f92dbe07c936e968f2ba427d8b94966b2a44542947715112c4e0ed8b12965f575c0f0850d31312cb628694f094cb2a44afc8a7e85e70d6c1ab8c8685bb3bcc53282f305ba3b2206cd90501b203745a24b2b8ffe285a590cfa50ede3eea58fc4d517212c760848782941f13545074b1b89aa2a1258ac8c3152d2c462e19688961b135450b4b0991862a42583d3a716812c1628298c496071ffc50d4a1583b22852517ce2903b628ba244c4892a8d2be66378c510a9e316257bc739068a3ec2579caf306b20d046164af3981e0d3c60e4af1a2be267a577c7ff171d2bb63798fba95cb0264bb7987103392b8e7028df90a623612570c2f31e252b7e39b954695bb2dfc1dd8b3a887f021c21f4ad781065eda047c5272fe6162c01289c3011e05848d14ad3863e051418d4ad1b01623aa567c4fd28012b3628895a09597461415e47d786b257ca3e5d4b70fae1f2c5f5436386c60d5c5c64ac994c20ff23ebc7d7296d2b1e3c290ad07212b162ad962c958713f45a04abf8ffe2d3255ec7550e6e597c9064a2f83d228ba55dc1d9153d2ae6855858493bb13b44ee4ab18e72479a557c1e91529110626d84dd0882439a53dc08d026604f428694bc94df2d4c5b18b5b2ade2d62530c3c5112d23c62bd88f094bf1d543de92f294bb1c3471242fd85fa390252dd1692479295ea708a9494ab1d543bf87bd0e6e54ec9734a5383b62a0244ac895077220dc464920c949b1604ab34a37a49628da522c4d516c528fe3ff8b62946f285c0ee8b4a93ff2d240ee8a1493fb13b42808a1093e727cc4fe46798cf22aaa4fed42f166d27cec44942c93d7079451749e383b2608a4cdd71317ce1f5c5f043558b02076c54b8a8506aa2a524c3d8350ced25c60849016921705f42ee8761255642d2483d5890e4e4ac247fc163201e162c164917d13c6474c18c940b160a3772435c31f10d60c7246dd58f25aa138246cc30b2f7a152a455c743227521ce0f080f913fd21ae185978a906b0f343c287a1216a1d842ee817d235a543484b86d72555204e55289ed154508be11795f08fff07940ddc1bb0ffe08b437681d90aee13545108a3111b228cc8cd882525ae0e8c8808a23146a22f4ab587950d2a28ba0ddc1d9102606ec26a97a91369204e0dd873589aa07644cd89fd0fa6319a2cfc1d913f506ee0ec87ff045a15dc26a85c90e6a1d2cbae8835120e25c4435815125ae0e8c88185330b3e21cc32d9101102622ac44188bd0376178c3ca80bb09c61a3c24693452cb604f447f882511b658845f848ff98de3144ba1963490d7135441a8971120e303c43597a9184121ae26a8c1d0b921e744b5886b07560d3c1fe8bef072e49a40a490d4906b15dc26a85c92ad60f0448581510a6623fc32d91ad1156220c1fe85e3072e138cc70883518e2312cc7496210176596c60148358b9215dc0a885330cb6220c2f188ab09aa4b5c3aa9173189220d41ac864d089e1154600809304ca453c72b490b83c615dc26a85c9183a2a7460f8c21235a1dfc3aa8c13074a435445c81490caa49a45f74735845a242c0a887ff0e6a15dc26a85c92eba14cc32d9101115622f44b88987251659145744987ac8a319a4b8c9eb18d9242e3ff873509aa306c26a93a1183a08b448385c92eba27acb2b88db012a0e9434a8795130e22fa483c4d503c6242c72247358e6a46b41e087ff045a15dc26a85c92eba25c40a8853310e6196c8808813110622f42f184e313e64b5c88189070b3e57fc85a83fd072e06ec05d8139027a024ca1249f398d2455c624497189aa172460d8c1f18260e94b27496f89aa60b239ac7ff09aa5d740f18a9d155e2aac39a9101117a5912483cc6b18425b6463848ff8aee13540f198cd30e9236651887d314651ffe47f81652abe076411687ff02ca13545188a3513e628ca3ffc8ff02ca37240ec81652abe0594a718165045a13542e488d9120e2b0443a8a1309de0ff41d5896f12e231c461887370eae1ffc0499269029247f44f8c83509c61934591813b231e098a3ffc4d518621d5c6068c03069e085c9798149033a37ac3ff496f8aee13542e4875512d6302c4b78a37004a28fc591809313e128fe271850f261e1ae462d49f1981630bc600834f042e27c251bc96f00fa5d240ce8c4902922e749088c5b24e6314a4f8c2351eb5241e46c822d09aa532c1d5890703c62ac44b5c73713e123660b2822d0aee13542e48c6f12d625a46368c090efe2364560887514260ff461683ab0eb205c42718a3700fa5d2409d8c4724e22e7462c4a3789c625a44b58025164602546238b9d09e63164628927115e127fe2f88c5e93fb1f5c4cd47f182ca1fc24fdc9fb18d21f2c63849fb8fae1f0463549f992ae2a6a4f9c73707fa0eac4f8d0fb036a43824f5cc1f104a30ba4dad71d0fa6328a4cdd70f18d9261e43897150339242e54e8825153d241e26a948c91b7304c4128c2491b3135472248c589aa078c0ec8aa68e0b162c10c9111278d1ac60af91c289ab079426a817922ba1ac446181e713661c12358c8d90f3a230c0f386b1118923660f288db0f3a13540bc88c303ce23148bc88d891b707943ce84d51186079c46d879d1186) (ReplayFast.packedGroup 6 0x23120e2c3c1014205f411482d50b1654341d2977d011e55ac9778ad70342058429385c7249607940ec97eb143e16045108a27215a1dfc3aa873916be54d432688b7117e444c444879f13da178ca0286ad1452138c51587150bae1a7c90f40db9c8a61d486083a11561028606d81c5011e134c1e0956b07fa0e5c050985b1fee58ec19840a1811e55ac1e084d307fa0e5c06d81c509ca0284198c3310d363082050c3c107fa39144f980a101920cdc2ae855f2986534c1b1835915050cde2eb90570a2a5df4293893311660b5486996f31a02051419b85690ec6487cc8893710e2a2d341ca40a18a2a58ec5668139246a016c05044e58d1e0cc62e38e4513e661d42c096cb117a21ec3eb90c081b7071404784d307825df4ab5852702fa162cb269303235a637494196b907fa4fdc1cb88ff0472375473894ed02626204c6380db166e2d6c5ac81c30d3613cc76140dbaefa62048568e7102623754a6985c701b61c54a1182450d5a512c36690970ea60cc41ca93bf0efa139445b88bf222622243cf8c2f06b22e42272c7990f2e1a6c1718b8481b75df438382bb26f61e3c43f97b501b60ef4272423982fa4fdc2c5928331ba4c0cb26977d0a4e1c3c381870b2aea22bc45a82b111b253b415d937b047228f419d8b5b16ce2d44bbd8b5d0ea6560246cc1392fc22dbcbbd9091147922d616a977d189a258c19e97e1122e1d8cbbd8fc7293120d613d8f86838b023cab58a4d011e134c41a83c1080a55ac1fe977d0a4e05f42c5917927ee593498198dd2506076447f88d927ae486c09890ad116a534c0e2887f1ffe2fd45fb85810df121fe6f9984b06760914bda856d0e0e21fc60b83592c7107160ec81c505760ad4356870714a63ffc5fa8c0317f213a42334a5383b23f1c84b8331072a1df457c858106b255e460b8e6e916b5df42e382b10e061c2c15d937b047222d419d48d9b1ba236473848ff8b164a0c0be977d0a4e62541b994c3115e0ccc2b48269309523662c5930327ee45e429385c705621c3c8aa87030e165e6409c95752f3649c45b785a3088e08e42b988b5947a1d4c5fa8c0317f22e745f6483587821014ab58a4d0bae1454bbe852702fa162c9fb964d26066374bfa82d5004a313482b833d0272258c9c6870301621d8c19d81d931b62fbc5f68bff0e720a4a269c08f2ad620d451b9731143a287c1d084d2906b023cab588348fa34e5c86e9536811f43fc1b0808e8dbb0c3446c44c1911a26da047c08f1c8a1604602869511fe307452985c70782569420287e70bba1d843c295ff0dba157c2c495492b36130457b82d30d4e319c612952d04aa220c90a91050fa11b7647f8c1d078210143f387850ec25df4ad2808f1c8a3014529893318d21b74633914f18d616ac553854b116a48ac7f9952c98cf57fc35683970b021a542e3818118ce44549f181330272332404b84e3184a220c4439105113a58ba633d4d31ce244f4c2b819115060bdc797418187825df4b1390652bda06041b9808b16de562a3e8ca8315262a4454583a10fa12bde1e0822915ee0ff260eca53011e171c60289f30d2a541c60e85891682076c5444c1d811e27cc602869507825df452993cd18d2307220cc419151130767978faf06c6080454146dd92661d842ee977d0bae307494995990dba434ca6c85ef05aa2f7c45946dd8bae24ccaff876124564af4949959921b246fc36e4979a4a225e2582d14f18d616a42d58aa70a9648aca968e11028a4194b144aa7ab325624bc6906525ee0e52529cc670782023c20283fd0fce17743b087852bfe2a9c2af85892a92566c114836f14a63014c1681e303b2261cb22907110252a9e1e0977d011e171c6348c05305a078c0ec8e45130e59142c088bf11124ea49ff9157154a13b45518b05154d31ae8a78f4698d31a9c2eb893331da33649c6966d27124e1c304907b035e1a041ca4c67811e3014c168e45130e27cc64a9644969b0dcc8a28332949b60b4c3a8e45149a27ca57bc36f14a7149c2eb918729ce1b724e1cb831716412c5c6490b8bae59b247fc08f112d135e2e38b63177a2f8434a950689a71ce41ac91e683631a543ea408f91fe4bbc1e0817d11fe162ca86977d2c9a149c58c85dd0f0a1d844e190b52c4e57fc9dd9097211a135c269808f036202e4a6183fc91ff08bc58c4835a49607940ec8a1f143a1604ab38a20845f0f04bbe817d05aa23fc2c585270bba1e143b0883512165fcca6090b5045e57fc9dd86d7228a425c529854508461a9c4548e7094a756249c68e708e431a5485f83a130da171cb6588b722261c8452949fdaa6a2f921dbc3b713fa5c3451b49fd876e1f943a5822d0ffe1cdcb8690212e622d3472643b7a2be28dc3ff95a5072e1d2c11685770e6e2bdc63383b713fa5b748f281492e62381c4f149fd8b8e1b5c4ff89fd0bc6220c882962a98cf0f1c80a9731169b0d144f143b78ffe1d2c1db8af796762bdc59e43b7940a0edc4f14ab996ca2d345f38ba116f62ae45df4c5f8aee171c39b8c5b0efe1d5455e920d2a8e05c4463865b0406113ca234c5b97823d245e64c59b1622a2a629cb67169e2e8c5f48b7d15722f02623cb8d17062e445c285810eaa1dfcaa74c31973e2e545cb8581265e553a617cbbd13da2f221abc35706822a12616cc2b16fe0d645cf4c2b86820d3c5c64c25a2ae))) (q (ReplayFast.packedGroup 6 0x3f0a4d4c92709aa52024d2c9a5298925e60dd948e92ef17fc2f893d712e31aa449941038afe040a4b5c27f1e6924e61e29384926f234c49d95a9125d24ce00885f1255239c40b2821291ff5a9c74448efad9e12e428386a291b3078428386cd313122e67e18f8704f23fa21fac3f5004d22d60f089710a0e56da459c47d211e12da43fc35b0e7222b2434c4f323e91e5e3bf873b0aee170c46388c90cb6441443d954b256a1e5a1f3c8692202444c45e83e68a4b138c39b852322f6080c0c6844b2431147e4408883222644141f3c77f241a59041f3432ba16a1f9a194c58b013209948a797bf26b2399cae4846f24ce42cc2a0851e842b0eec4b5419786520cac2928149042a1934902819690e3171caac4857ad321fa2419c2692a7d204e3ab915a8ff73e3c3fd8f5504f23c7a3fdc27104fe3e5a3ebc37d2a6d1e7e0f38bc28f2b43fcaa047639352079c49c472192ee079c48846cf83be2e02334d44d17e5197663981e716a10cee19d836b067115f62be8fd31fba1bac7ef457d8afa1bcc3778fe48afb19747ea44d796da2ecc1de8b3e879b28dc3e38a1e8473073c44b422f84ee3b642988f7a845301ec3dd96b880f708a41e690ff00f608bc03d82390ff655ac1e682290ffe08b4577841917ce2f8c8d69269177e0524b34422fac3219da03dc22904721fecab583cd09ae46b411787ff15de2f9c5b28be304020d64c6e807a89af08a487f867680f719d403d8f44847308a487f82390ced0b4e1418fe884730f341e08229235a284cbbe82392c32543493487ff045a2bbcb5c959b277a2f9c4a18bbf0fce0b4c680956f31ca2f2a11cca1331ba08a411c87ff045a2bbc3a58be716ca080439d958284730f34b5c8b1907820ff450998dd235a08a487f88ff09ae07645c78be716ca08e41ac94d289af307c6008c6d189208041ac865529a61c2c7a244198ffe08b40b5874b197d0f361e6822914322abc1148af0879b08a41b7c4d5254108a611480752e3e08a487f80750fa61f04bed42bf9e4e3c741458f1484535eb403a40db9c32485413c8e1a80eb43fc03a956b00ea0f341fe82bf00ea1fec3a592650ffe08b431895ff01b60f3411485770b8e0e5cbbe836f0d2a1e5445f88bd111221c443d920722ae2f6c56891652182391427184ed0832076c2098a65151a025c367866908dd036e03a8229079a43d48d68761057e08b43ff87fb2bfe0b4c3a5863101b6215c0499269211a4ef49da8b292f09036e26b8675278a3f8203ac3c107fa1c842728229057e08b43ff85c7072e059431898752a6a22fc86080db1c8a2224438857d06b201d4903916513e6113c209932515111c8615f87ff045a08a427294690a670594299873d218114ce0b2839730ea54d429988bf180a0a24438872117b514ce0b283970aee171ca9a88bf21823014444857d240e4ea48ab89dc85ab47f416a44e5845246b415f822d0ffe0f0450983fd0e9618c449b84e517d2316c28a85332a1a49a4b2d98c92b3514ce5c88b6731ba5612272c2292d720e5c15f87ff045a0f0450986310e965df40be857710b654d40a488bd24da49a4b4d91e510f6082ca6195290e060a4c2698b6916f21f5c5a844d396de0aea114d0ff1426225c114956b057e08b43ff85c709ca5cc450f92ef0e7a0e84a9a88bf111221c451b920722ca01d42278b4103ba2832114c229112d0dbe64c8be084530afc3ff822d09a60f3431887850e9605f42728229216a589c3b085dd0b8e5cc497783fd06de530c29988bf2db227fa299c577111221c4903853314c60524a8d819d2e1654a486289170ea70bdc79946318e6e1cf45c644d3857e08b43ff9731143e134c45b91130fce28dca77920c89cb0afc11687ff2e62225c50e98dd0e7a08043a59583146d134e39e83a12db227f216acbe917920f8c5e9877f0a9d0afe509808e838b3db4068408fa1fe023a050c0b12b1e41fc2df408f85aa453c0e2808f01420f04ab585c707fa0afc58285750b125524acd82d32b1225e42eb8e4530ea430406d835b0eaa1dfc53e8a8118b20ef40b843058e1e3daa15fc3c107fa0e5c0ff817d0b1654340d092830292400419982bf146e5cc450f87392a6a20cc18242d585aa071404780a1078255ac2e383fd072e3914c3a90c101b616041ad87550efe261c53e88b92a6a193445b92b322265aac54042d5878202840be822905aa59342c5950d038a5df4047956b0a4e10141fe8ad703424a0c1cb816109a613940688e712fd65cc41bd8373004a41941998dad04da096430496730a7e150431844e582fa162c0d0816115ae171cbfa90ad2bee28dcb988a1f0b021d5439c877f117254d432688b72566444c50296ab23622d12269c58b25064bbc0be82292efa171c347870f0e061c2c9c698992566097c4b197992f36169c51b9731143e281439c96cb0526551c45b97df077a218426e8a0116822d14c4d8b4286c7453c28a96350e36199c95b43378192313485682d307290cc629385d70192585a0e2c1c5074a023c05083c12ad6171c198914f112e60b40f181d91c8a61d4992898715461604c6188b7117e444c444922d0bc6204ca0286ad09c6175c4628c6b0ab6480a198c3a52efa225cc1681e303b23914c3a95a7130e23bc2c0877f0eaa630c5af88b7117e193488988892566099454d808b012e46c485688132bee) (q (ReplayFast.packedGroup 6 0x17942ff93be864f07ec0fb81f903fa5f8419393b88bff07ec0fb81f91baa0c9e1938f148bc307ec0fb81f90bc217c410082bf0bf3245426a81d9129917c648884d50be1178628585050bc20f14b8b45f183b225222f0c60103f607dc0fc85f304020d046cc94d3122e36341b886a88a1717841e0850a8bc35df4285c9990c0a17cc3a489970e721f4c7f74505889a18140fd81f703fa54dc9c68f3688cf17848a1444d923213544a8443d8a8612e2208c5eb2735103e5c584d5183607645c5440d83d62a0a0f4c5a926bd078600881fb25b904260f381088363079cc04410989aa5baa067c0cf03ce5baa067c6cf167503369db820b008e4aa2060c1f9017e08d200bc01700fa007c0ce40bfa4d2024c00f801925ca08f42f596d280472e3cc0784d5183d007e00880130f69006613196d504b9004677c801903ce004420781e1082259f421e86392a650066008840f03c21044b3e843d0c72045400c8905019e3c444ad40118046006448280cf0bfe17e42f886a1002202fc336801f133a26c44d089ab0c9e1a4c3f79054803f079c2f88011017e008c2ff86a1003224ec4a1892f0d261fbc00f40bf81822cb40f0401f920a033c2fc85f10cda4fbc82a40118032604c0f680190fde604c008801f004603342f885ff0d42033c4d889a1135602fc493402380320304bfa89a480330044011801f003204244a184d503b225b2084c229120a160406785ff0be2042448f844d03621aa449781e9127613d49d48883110a21ecb3591b71236244c0b2840d11d60d44c4b440d920a033c060904702c64d8493488d283d3171c4828581019e078449984e30a1e178c469888303d24d8482388ea836303040f0840d082217fc2f881b0889b03040f08011081e007c9eb80cb2fea301ca4841098182078420680110bfe008c00f85f102124f5c06597f50bae14248df98990d461c0c203816512f5042606081e1081a10442ff85f1021206c62eb88ee821313541d28229002217fc2f886a90212084c0b281d91a42257a084c4d5074a171c4828581019e4e5c0b281d90ef6257c4a98757068a4d1a067c905019e17fc30186070bf217c4a6389d90f76180c30385f112ba53ea067c7d30bfe180c30385f90be2033ca6389d6819f14143dd86030c0e17c43e089fd13c1030606089a9019e235c08480c10fde17c4a7d86030e8e3fbc0f381b082130784207843d20f25fda067c0c129f6033c285810910e61ba4c4040cf8212033c0f0844d03be257c0f688dd01ee6202226c1090a16160422680c129f607842088467313255d4bd084e30bc6220488984890ce21bf439b97e68dfb0304a7d844d0b02626427185e3110a21ecaf286fd1e9257fc4ca46fdabfe264a338c0c129f60044011801f003219c4c018f49138112261d9920c88cf04240f086c90182215c356850b03ce1134a7d86030be21d1c20681b1128e412423383b309110426285858103ce033c06094fb02121ab437e892f12764fb43ed46fd82121ab42858581019e0304a7d89d913924ea427a8887113a1f7c37e904b130619344df94eb1211042628580c129f61e0c08486e910e707b447146e983c20044011801f003203dc0e0896c82131e0cc4c80c10fde17c406785ff0d42142ca7d86030e8e07842fc810901ee1434336976503821ba439b896482130304a7d844d0a161fbc2f880cf0bfe1a8430187472fce0a243c181090b02626427185e31102444c39b905d10e627143ec8d4b139521ce34981ed11bd142e14480cf018253ec0f0840d0bfe17c44e789df138e15dc28586a10fde275c8f993a90d26220444390452226227420a87d90fb626f44f086ad0a1a352c58e450baffa0784c4080f72fe1033e060850503c2033c28398990d5a236446b840f2582113406080110046007c00c89a903ce06c44a19511128e1d541d9962511e1141649f81e7135911362e185c713a1033e24380cf036203040f3806713621cdc4d641b18022008c00f8019128624fc39b9510819f03043f780c129f6180c2f887471fdd03063ff89ff0182033c34a893a819f17fc06085f10d46180c3a38fe7019e17fc00f86070182222c2f886a3089a1f9c439826f11ae27fc2fc8019131a06c41b0894b047a3d8ca65828f0f5a3f92226c6030be21d1c2ff801f20ba26340b28e17117106c64e689d6819f17fc2f880c10d4627fc3ff8011003e033c06585c703c2103425d8505127e24ec0d8892a819f030400f8011019e17fc2f886a30ffe24da1dec76d1fcd03064ff888b0ffe180c2f88607077a0304bb087e52ae103062f881e1002210442ff801f0182543c137844d019e25c2226c1e108220304bd086ad244e142c2068011128e24fc94688d308ce12ec09387031d1103061f580c111b222d446981bd13b9030649580110bfe007c2f880cf0d52030411696f7125d030620689cf138e030447043bd93fe222c3ff81e1081e0454a669575087a1ab446b863912ee08a41168947127e243c4bc891f0a4615dc23383bd11d64a5455e94d1089a24aa4bbd89512ed27fe3ff894292670784208840f312224ca445c6030be217fc30385f90f76531c44589df13b225764fe895c911707842068011082217fc207801f0be21f4c3e089cf13ae2784b3e888b258223844de80cf138e1aa4060c0c11d3927f6bb0957093bb07a4c0848ff91fe) (ReplayFast.packedGroup 6 0x3e72211cff1068a004422687e7146e3e2400b90ac843710141e38a731de106ce0a7832900b205940c5913d03660d0cb24814f01c6062ca96814102ca48ac70883292e82418421641b3865208a4439414f884608b410681d5065201640b280e3229e1a9c1148873029e63448af819d013249a40688a630a42086c1b98f0d0e7a267a0a7c14f0365108e0ea832902ca038c8a7854b0846157c8a3842d83b6313c21644238a96162cc68421b84363e142f085311db1086e13d894e841b038c0b2832931ba63440b280e331ba082c004820d0bd63fdcc2d88a9229607541948059229e1a9c114821b10e608ec21183430dc2324c0f18e8f16b50d761ae8f7305c23b621aecf7904f60b8473a41d58022038c98d978d00160c4c0b2844d001a4f24020985f0652016435398d1045221cc1a181d51c920fec7f886d72aa61e0488a935b02660d7236bc0110652038c0b2931b2f1a01040058313089a00349e498d100b208a4439834303aa1f9c72441d58022038c98d978d00160c4c0b2844d001a4f2419498d10c5a1eec2ca81d50f951656008844d078e566452d4329865229cc1e393a285df16547f8428b9fe23e7c170828a850f0a1c36b8ff505de407236bc28705f60b8480245958b2a3e7a194c6a71fd20ca47d7432baf0a507cb83432980b21a9c194832b0b2b0b8c7f3432b8652016407186a702ca1654025832b02ce05147cf432b81c642742f7804b02ca1b5c019814502fa0cac0b7900120b51b5e3538f9e8c0b038c0259861239a0fec0b2914f01a2629c9f8921b01a662bc89e80932e0e537cb0c8b230182146415d86d70fcd16560b28fe705f60a1c1b98edd1ef24adcc3f85ef06d308a416c432980b2038c353832905c23e7c1b3c22921150ca6071931b0d4e3baa192c2290065075626a81d513f50a661708e8a85173de476e42879e1e3bdc1718efe843721cc30281b386863b8202cc425050e059420780e30d4e016498d978d008205949c98e831dd638f40d9818f033a2a0a02cc6a701c605942079393050e453c1f5832907f63ebc7e28fcd1fce16547ee876d06d24004c2d8f63047e18dc19283671072207c02c821b1d6e0a2c14c8f81222a3f921b4c3eb131e38f41298453032a000441e83688b2b3a0c0b2914f1f9a00d47d783eb04226174c30914b131e38f47b19215047e015c1928073107a0d92194c16527263fa2143c16519ce038c7fb92b7084a188c05d840f2726453c0ff8397065233942c0828722ae178c66f84e30a021654237432982ca103c1cb84f510221e64441915727522fc4903858115b233ac1948ce08f33216488296af0f3120461cb8811050f220c41382869023059420784f522ae4ea49038ce30b0633b41948ada8b2b025c52340e38146109407180a302ca103c9c986a70b2a1de473883fb06e608a47cf87f906423f123fccb7f09aa4f2a3dac16530de2d4a2cac6a70146059420780e302ca4e4c7f483fb017603443da802322be234c6ea87f9033a052486f80a71646138c2ca8b3b03863ada2cac165072e55e42ca88108ff303440b29393012602540b28ce70ff22d4ca838b828ff30594c3781d92a0e304a3dac165272644f43da8e1d30fa45fa3dac16512de2a0a212c16508491e0e5bf80c31995038e0518165081e1a9c0b293931f5d028e35387830f6a1a9c45a80a301c63cba3eed1810e9514fe350984681c7234cc3f816529aa0be49df87dd2a4d028e3da88b511a661fc35381650452028ca6a82f9277e5044a9340a38f6a22d435388d30dd23cd41fd8dd5045221cc1a283410f6a22d406888d3022a61fc3538165089a0c849df8377282254a417d9857315e437c05180a701c6024c7ff40e38022162c022818b034a454429f8e1f1e3a3aa4794805503860a4401780e30ff201ca469cf3f30fa067245ac6e90d4e1de473883fb06e61bf47908f2f045221cc445c3211e4d21ce57486970d2a341a3dac6a70f6a21cc37e8f2f31a208a40f18343172e1a5c57448738d4e1ed40b28e7130fe44f4c2b87df85c20bec9df95290fbb08a4a0847b58d4e1e0ea6986fd1e451dee1b684048e6b5ae4bdd80be8dfb0dcc30146e98e6a266a2cfc59f0f951b3eb2887dc8d4315042ec4671b0ae54a417d94d28c730beca944607a67e397a302d8d1029e2a3a301c2eb1e7e180c14098cb1ced180e7cf82df1f5d17fe0b2983719fe4c222f8c4d503b231522f0d5231ce514169948f32889b003c226850509aa248a282c00f232e11360f381df089a1412285c73d1e9114160fd81fd0a162512226c505089a079c49e83358b8e160419a450b98ca2432282c1e712810c9e0f398b285bb079c4a2423385ba3b32010c1fb03ee4c82007c50b002218040108505064e003c00e85f30c0a0fec11981fb03ee07f43f286a30e92534c9df8dd52a520c84171898a8a17004430080210a0a0c9c007801d0be618141fd823303f607dc0fe85e129a64efc6ea83210a151786008860100421414193800f003a17cc30283fb046607dc0fc86a30e16097c51e897f122226144b9898111ee25d2285c91d09aa07644aa4327889a0c9c28585050042003c00e81f903fa1784065970702ce303a2f0c1f703f218140fd800f0be607f49dc8f5705be0c8c17187491e350c9e2f083c30bc2142c2f8983103f207ec15a81f703fa080419394ed1c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10647914113878217840898095046a17cc2fd81f92e49044e2f083fb0cfe54dc05597410bea044c3888245054608da089d7410d161a1c09d8715055254848af97a12e92044a33fc70b0e1e09146ff813a8bc30fec99093970d021c3c299d88f2e8108d604a807d07f604c4299801b046a54dcba086872d6108d63858245078608d2299c01100fa45d462680ab2a6e1c2c1589080884715bc2af91e888330764579440187420e645d84365a1fa1a6c194cc3503ce2d0a120c74104810b060f58a7e856f007c1d4416fa86e613459b414b8fde41a203dcde11b2a0b7c6ec401f82ca63b400f807b225e443c340816f029660dc1148416829705bc03d912f0d021004c76910f003e0fec0a782290bca059420b914f261217fc15b8341001a08b416c81ef0526052c808416f80f644bc340867f0cfa179400f840107f605bc66c98ed029e1a3c11482c10652071c46085d706050b0688783fb02ca60dc0198395035a0b02194c4010fce100403d912f07f6179433e81650f724794c3d42c187f60fac0b289172fc24ee428283210e3e0b0441688390652062cc3d432986ca08fc86b41ef8652404203dc1ef003e10041fd816f31da053c0b2868f0fce1e1403d914f261218a4c1b85ff06820034351867b0cfe57fc16c83950b5612e4271822d02ca0e5c20c87ff240e18c4afa407b82ca10043f387850bba63b49c681ef003e0fec0b7814f122e5f84282807b082e1fe419093b906ea5b24019909b06821ffc2904417922e1414a1d82fb05f200cc76343b7ac7e1efa181c22d0ffe05942078aef0b9a0c0c08a93b122be5cc2181c165072e281c5c8807b2d962dfc45b8d35222614cc90591ef15b9046608c8eba83df10043f3868124420de4969801f07f633640b2837303de230494495ff0aba15c41818ecb028e068421197df076e51cc09994dc876f00441b98ecb02ca113413285e704d24db4a6e4303829e1a04351840107f61f9c0f792890aba242c2b895ff11824b4c0b78cd902ca05240b581a5007e0c0ca398ae524ea059451b8417076e2bba20bc22d0ffe2d1a181c303045907be1b984010fce1a04351862724420de496983fb02de053c88a81cf03de566c378824504be108c20b8c0913e5108e765842283df07bc200837907f644540e7837306f61f9c34086a30c4e4884969816f029e242c20b8ecb0846420c8a286f125aa461c82c90f92312002c25494a324a9108e122825f0f69105e0a4837302ca08b40b593bd21ea4b54181c24504be28fcb8d8e070f6907be200837907f644540e783730d024b4c00f816f0b4a149c2d997c9045a5b9c37884e3048a097c51f8303029231dc3da401f88020fec0a78165096a12849b5801f0d020de4a5a837b225e071c0f787e70bba4a242df82a7048a097c0f88303aa3627ca0f7c5630ad2431200fc16526d6053c25984a1095a12d420083fb0d9e488489786a3003e561c0f78417038d07be0a7848707d60c0c7728fcf1e523f2c7d482f70322093c3b6883b03dd0c0e0b283031d8e3c8c36c8f328607059401d84230bc23f6477383030da5178621187691dde3f8417b85e08ed300ec0b283030bc21b4c7744423807605947708fb1060614c460c982903b6108a36cc03905f61b4e29881913052108a00fc401003e105e3c287e6803f00440f880450d9e48840b2814f0966128425a840107f605bc22681c7082e007a367c16531da4e34008867d029e128425a840107f663b42598165038e05bc22684170d9e01140f8801fa1b6431400f90ac8d9f128425a83fb038e05949b584b3068208b430890c506ea06bc76587ff002205942269731189a005c86046119b6e47746be453382ca1ffc5b4441782ca15642b585dd0b6244b41ca822d3192068444b94670ffe14ca200d8ed02ca4e340b7814f0c221b3c3b48417080244bc3408f86882f3214b7a837506ee0dcc0f88da9218910060a78769096612b4367861102de121c66c8165081e4fec20b868108021a8a20bcf8b1e3e3e447c985e11f2910060a784b3094212d41bc837b082e59b411686d315c610042df91870bba1b623b4c61102de053c0b282730d020de41bd8373225e1a8c64286270f32175c1168aef0ed21ffc5c647999b9e121c79a8fb31b9a3f447f185bf0bc212647ed46cf829e05bc308826704e612cc25a86cf03e21b4c89685590daf0dc420246d383e2053c0b2844d276a05acc3296b9080a0f0c1b8983b017e37cc70146cf84ce09ccb9f86048c2305bcc76814f02ca453cc1b83410c0b1b4c11645e18c3600ec127844f253e1842290c165045a18c457744239122427a1a0c5d7271a15320e3d35b2032071c830432985f662d215bd85d056d05be0b78425068208041948a730f761a0489795713216108a1a0c32914e61094791816f0d0244bc3dd95710d9e642c1a0842384be327a0b7c32914e60594c76938d084a1eecab0957121ca1e141e3899b0aba15c433d86a30c4e05bc019854b0ffd05be0b283951d9616ac0d7912d02de535c0b5432994e61eec31486a30cf655c210dc30305f63b1a0eac1d51ea239ac1418f5483ab07546a4903a83ab09fc13e8ea283673fc47b9827b3081053e0ea832900b20594071914f0d4e08340a7909d1c22618402585ef03666344114915f10e600cc10d83fb0c0a108c19585210132537a290ca630a42) (ReplayFast.packedGroup 6 0x3c060915f2b4a0f1c3c2839702ca217c00f844d002e080485a8075045a28fc3ff971b0f6a2d845b28345194d01d600885272ad2175cc6390ad1ce216fc0f0847f0e8204ca007d7a90182023c277822d052a0454007819907560ff41cb8a3b147e01d40dd821d16a60d145aa4199801e0a54060808f09de28fc11687bd241a1ffc3cb8b52801f0044060808f09de003c14a822d0b9a066428a8ac129960eac51d8a3f248a1604aa383e721f61a3c10181490826067425d807d018e5f42277c7ff16cd003e277800e811f023c2f0c1fd03ee003c0b18318811f00440cc98c70022030451d81992c7601f428a81392ad20a54217928103c24c847ff87b5122e059404783452e35078600880b131ae078214ac0c10bc22d920ccc199018259c41168295299655f451d87ff14dd178626a9430852b0eac0cc80c122be5ea41e0829502ca1ffc5b28b5b166e644c5b38b5516a6290c37b4295833208b4b3880c1080e1eec51f87ff18be2d920ccc011018217ccb388199085e17842269281052918c61b6836b30b117860b294cb02c61f5c18c442f8b166374560816310d61d1410741998be659c42c580c1033206840bc82959ffe07643188c0083335e440b18229006600442c58163089a056ca8188a902c20ac498185f301825ea48568199078610bc2f083fb052a15043398c8530dd19cea1d8c80852b149cb3686a90cf6423cc37807b14e231ec06182951eae35a416f93b8852b486c14a45e180220e4c83e85a92cd910be1b691590bc10666008858b2606058c2268161215a5ea4b38842f02b63404bc882b107fa10148aa87650e1e1c0cbcd8b230b46169c2d48199072a111c0f084dc8c6307645fb8bf50b021f4c37c45f380220304488967116ca2d6c9408b5904522cdc279857f16aa5ea4c898b6707761d6443845e187fa101c2f093091c22637495486312f090ef67ee83bd1f5d167e2f9964a8a67004456343d18c4207a2071cfbb1e5a09fc7ee40c1847e038c20383fd01826374560820f0bda18a431183d10b3e14ccc4584190ce63dfc13c8fba8ce719cc13c8f5d049245c2339cf7504923d6220ccfaf08323f72299c533255118c605897408b3f1b8409898970aaa09247ae8f63050639b22aacfdd1f760a0c7404537802214da290c7ad1e0d10661248f6287a3030411f80e307fa0f441e099288183038c1fe80c1047e1064a9b939701565d042f685f50cde091415183c1046d106607180c1047e33641e88419048a568c11b441999b2435a1e8c0c101c60b561fe840707a21f9a071c0e307f608fc42f80c12d72457c1e183c70b3e302a15ac2a32b9908d6a6087e681c708fc42f80e3048a03042028165002e08063f382290f0a576c36a823a81c70304202823f10be038c3f38675212a16348bc8513012a15bca2d411386e650ea060c229018103ae37086e32965030600880c1299608fc0b28407022607dc43a8ac1041e188c4ab99290dc245d404a807d1bfa457c31485ef0bda17ac316888d29d21f943dd83ab045a148c0758131189a1c542ec86e32946156c2b784350ac2068489181490efa1ffc6298ab90b8e15dc61890fb252a2d2a075c22d02ca08fc954963506fa078459381390292138c28787ff05aa2ae2060d7a90cfe03ac29080c1014e486c86f926c818300443df80eb046a106411f85212ce2030412285551baa61fc7a582d92f3a629c8af844d056a080436998bf0d9e42b433983950c3e16a4a94979b0c611b4e09886d905f91b3e00884190f7e03ac11a8521047e0304122863f2ce261fc7a582d92626629c8af844d317e04ec85683951b321b4c2d481990b16394a2aac2b10aa90306c53948b047651ec06082b1025a1c52290c0110f7e03ac11a915f089a08fc28a80c70192148409d86cf284a0194a3d9519215a356c38a852d23ee43141bb86d28d9f1454290813b01d603243df82350832457c22681151c4a0afc17e971f04022dbc8fb81ba857f004422686cf318e1d2a100c8f5198a080415f4235878608d2290c0eb0f7e10648af823f00fa02548c280c1048a148415c8235102114869ec863b0ce65ca430f8c092a5208b43ff87690a41204611f841900fa03ac04a9185018214543df915f048a20442aa86730e2e187c36748118f7e08fc20c807d01d602548c280c1048a457c94984050d9f0044226870b318e54a43188dd481830304a4583c3057503ae00887bf0832457c226823f268a1b3c28a963b027201f40448811018241ac1e180eb2ae64a4cbf081770a0a22bc318c7ff0c61204673888110bee4a4c122870b04e6105c47a48119ce208fc40846cf8f7e10647389345047e0ac436794731023155412246cf847e04cc09e906b0d9d1efe11f98dc8833106433f479995ba2e423b4d75d0e761cf40ec8be68db31c440988e248cff08fcc6e867e883300448af844d047e0db41b998dd2f5210143698419048a1c4436c8139027a02c43a0d8d722e91b6600898c711a51066008915f06da0dcc11f98dd2f52005c369858b0a4e113420c94b1054a08eca11826921d205dc8ba8231033a011409946d38e961ffc6168fb10a423d0c318c22d2eba14846ac863107762e82367c23f276e2972345d2d1015652d49f18edb26f119fe203811307f9106611f801728f508d611f8113080e05941e08c0b22be0f1c47a971f0402)) (q (ReplayFast.packedGroup 6 0x4494044e580221b02265c01118991316008896288ff00449e441018022040223cc0110f65112e0088d00885f0044410440b80224db21f8c01124e10f9e008961c871b004472e435580224f0219ec011241d0cae00895e6862b00448a8430380225a0a16ac011245d0afe00893aa856700447a742a780225ada152c01122a50a7e00895f6852b0044a9c421d8022500a106c0112159080e00891d0840300449b941e1802245d20dfc011114506ee008918c833300448b44171802244fa0a6c01120f5037e008907c817f0044304402580220092011c0230032037c1e28011001e02fc26a8229029a11343e38755164a47440b88b8f152a2f54588914723de4d6c116855f16f6035c2eb842911760ee49938423177d05c600780bf09aa08a40a6817115061ce41a283a123cd05c605f877f269a003c26a8229029a1d541a883fd072e276c4569147045a1cc42af98e2829b1d545428ba102e22dfa06fc84d0047006401180df001e02fc1148177029a605c0ec83a50ffe05940cc945521c1066600788ed0b921f1c3aa8731247615145518201180a065c4628b9d13f1065e00885150bae149cb3b40df8022003c00c80bf0f8e1604011822902ee05343aa8a85152a239c53e877f0b8e0eec43884e301be1cc491d8737045a149c2eb854515122cd427496771519037e3e3800f04522a1453e916f119620ac464887b118e44143aa8581077621c427185c70efe23a4472965d2a8e54d43bb8773180a1a3c34c869104f21934a65871507861ab4540829d053e0c8c31b80d7037e038406f84790bd204e420593e31b4616820bbc17706aa29f20bbc581302e472455d414d90de2a72011c177001e61ec0088019031a171c00780bf0f8e1d540ed819706a2078c48680230fce301434a873314aa2d0411685452c3a149c2eb87451bc2438a011c019017e06340ed819703c6003c3e386e5029a08b4011942b033221ec6678585160d06660b280bf119253ca011c5810f8e532c1d5920d004623220cbc22903c62cf20c6c00f0ced05de05f800f0cee05ce3aa81718efe05da05fc0bf17d6003c1f840bf801e02fc58a9874817f076c0f180bf109a2d3a05fc011001e08a43e985c70b02113405f8b4f17462e44b3583c520be22c48e88bd711122c2a05fc4d51ed1006600c808f8be22f3200cc171017e05c404787550efe05dc0ed818d03c62f1c5a1814d045a004411487bd0b0e13548838b9716e205cc44a83b931a600645ad418d970a135460a414d8e6e148c2e387bd0b0e045428f83e717e24c2c8b2852509c605340c8818d243223c452a84c50d320e320bbc3a110fd05c600780c1951613540ec8aa4811f1b943f3808e817f078c5e5408f8dca053c20340758b9a2b7a00cc0191191008e0b98019906e203443d8351032d003e03a897d001e005cbd4809324d208a405f801929c60f0c20280232cb62c8c09d951521be0acc15281988047004400780750786101404980172f52023c05f88f5004608a44be971924d2145c38487110a2a099402580c10ffe056c26982691a0103062e38799188d02fe4ab8075801e03041fe83ab00ea1eec00b97a9012649a40a4971922be0f0405f8ac100f2056411687ff0126170c2bb817117ce2fac5bd932302ee138c287930f0d722f520bbc011164604ec01292712e922f545ce8bbe82e315dc2e1852302ee2de45a58b9f17d24a54c69877f0eb2231c0b8865b0a6a104c2259325177905de00885c3265e47f439b89f08183003c049971902ca08a405f4075801e024cb8c8407080a05941e080be80b32eec5f08be517a2170c9978b9c802f003c04997192b4a059439a800f2b4a059400b9707003e023c02c809322825c6493483fb0fce4a2406080bf0de20cf403a40c187f6003c0b28017003e023c02c809322825c64934817d2c32530c9de8074811f08a400882db001e024cb8c80bf011e005c934814929c60f0c1cb84050f7603040dd81e1027a1c3c3888ff11ce24fcc02585ef2cb242b4019817723ee0e54933822d0ffe1df42ba96531c7d078602290df30fe2c8c38484d283770b6c00780932e3202fc06083c3080a538c04792c712fa49a400c85152c7604eca8a82b303331c54c2e82be8183003ca71808f012649a416d801904d609a4152832b062a437a047c2db001e005c049926900324504b8c82d5029e007c1e1833d080a01d41bd82a70f721f9a03ac075028605147c487e680eb00440128c4d30d5003e008800f018201d40cc81bb0b16178465083f9011e01440f08b5916c22d945b38b370afe13ec3bf84e527fe445c5aa41e1802203040078075037617842c5819907f250c4047800f018232842f080512dfa07845fe82018baa0eda0f0c1d917e906ee3ff822d033201d400780c116c22d94a848b670d2a1734272915f16aa2cdc3c9830307f906661e183c1075601d400780c103321ffc00880c1001e01d41d583c10786066465085270b164c0c2f09349215a0784353890b0bae06ec63a94f483c300442f0842f001e569410683fb318e1de20ddc0110bae55a42c593030786003cc6390ad0376007c697983b1bda35d20ddc3c3001e5694b1883fb2e8d06666508b6116ca2d9c5aa8b510eba1ad42e3877f0eb2232c9fa889d16b21f6c26580950f922d6a03ac3c7001e01d4047c14f07f901d64c887bb0bba) (q (ReplayFast.packedGroup 6 0x3bc0d480f701ea07dc25d853729da0b1ca5294a70bd617b469f42c785a2445418b826321fe0b1a18bc7071e2e22e2168c717039b4d0c3f4417f814216ac28a914f09764adc84985ed0c4605fc38a41a983ee05941d4914f268614da05cc6870dc5028605080b9001a4f440d4852d01ee03d428a81f70bbe223410788b30bd6188c38a871b0fbe080a083c4d51aad02e628a81f701de132c07490270049028607480ef0a2a07dc05c80a1004a013c29b40a18172145416887150c4602840068212814303bc07480b905a2167428a87170e2a188c33080f7088e08140b281f7004a06a407a85df0a5a028495487d70b1e0cf40e6825b062e041c32b832f0725041e0b280e901de07dc10280250fae145424381e910161fa40dd8023020e036c5494657adc660e405f458f83ee0cf401281a9039a14b42ef87ab02e2168486383170b1e06ec2a642d1817203dc07a80e901de14540fb86570d0a05941038205222a009495494ed101a1b8c05f819902e20b4418b872e901b1984ae246858a2a195c05c86850b7605fa3f6c1eb151105fe07b80f501de14540fb914f06c612ec29b92b702fe17ac0e687df8f5a1b8a342c5150d07453c25b465781d203bc34286830cad1e567d48fad21a238ca05cc51501724dac8139308817303a407781f7040a009418b80b90f2a12cc99287d7318205742c747d782b249a23cac5152cb61454aa180b903ee08143ca4317862e56248f0479581d203bc012858f03765a8a05cc0f501d2446434e862901de14540fb80b90cae16cc250849d0df21e54020840b0126084c0b287c9263a1f5c3edd12709aa648cc79927f0e6e274a3ebc16501ea5ec43df47c9862e5b848f047bf8fd21efa3cac0ef0f291efe3b588fe8f2b02e407485150f2a195c250813c8f2b145425a813c8caf177c99b85b983ee009426587be8173145405c809726ce4c9205cc5150f9216e40fb80b90e02527433093530cae0cf406380e9026d02e628a87c903ee02e419e80c701d204e205cc6290b7a07dc05c93070cad02e628a87c90b7a16e42da85a90bbe43a43ca80c701d202e44c481d28f9316e42d480470f7f013c25c47958b7a16e42d481f704260094131872924de53b40e5472983ee06ec36e91e08caf131422387288c1f183c22786350cad1da619481d903be2e9a362c1d918690c2626a8308832f175ca06850f08f64d5436285db029a065c19896468ec721145558b0914e9016602c822915d21da420787630f2a2d248af8a9106862f941e2939923de417c5bb8bd10dbe0ee463c479580b2005e0de80168ed31d8c02c8769002e2d223b4c84d00b11d8e02c876300b2135400b476389aa078c3b48aaa80b301645d6878b00b213545d6405983da42840f3876303be2d2402c8bd909de4a9a02cc1e703da1e540ef8b490f7e42843e781eb15225f0ca3e8b7723b201623cac1e70f291f1e5b782b88f7f34e40f38be48f6b0f0489447b3a46607c49de85d71c451e661e28202802f005c6024797862a2c5a3c1c5b70b6216f405490db0efb46840ce477b87aa564a3bcc735002f005c0ee8a148eef152c36a47659cf6408c7e247358e6a1d9426a8c3b0ed3005c4f547658e6a2eb48af8b488e6b079c39a8be521de2d223a0c77f073621b239ac79d07d61fb2399d75700491c166d28db304e2361a37ec0e3095a4f8237cc9b718d51946722865118091bde74082771efd1b6670582771c5d0bce1798fdc8dab08b4369c6d32a0108be98e822f2a011b4e8d98283129d08be117894e8d830ef436082791f8261e47d246c19f0a3dd43b68f7e8d77287400789f28d331ffc6c84333a63618b4199460795762a12199cddd03390bce13c8f7e8323432c0c842598192080a0c8c4d5140501de0c9824d293601da045c08b06660bcca698165001e09640c88a828667022c738987f05e605943ef94d281170bcc0a4800f06e608a434c80ab01163cec1b98ecb029e181c0b2800f2b3209bc8f786771c8a1a6c00c408b829e003c17982290d3202ac303808b0665181e3f286068d330dcc1b681650d761bf436082810d3239ec73a83211ced1b067cf8fc51f5e0c840b28caa8d773c8c79082e10d7639a47a983210f051aee445869999a21a6c6654607aae24b1c35e826e8c071a1c05f42f3801e05940a786990c0e022c11483730666180c7918ab318fe0bcc5754333801e08a41b9836d02ca1fe412c8b8516a643045c78c2b23de5cbc34d8d4484b305944b7408b829e1b043bd8711011661f412e813b045221f2045c6c1029e1dec388837306da0594226800f027a022c12c82030666391435d982d03c605dcc3a46c1829e0994c3e86c10d9f04e488a87148d8309941b684050f76003c0b2844d0116080c722801909c608a435d86770b0239ba35dc67730ea4304345c17302ed181e1b68165089a003cab587e52ae211e496386bd22561a2c137922b0c0e3b1a34cce71227a615a008c01110650cc60088330866f004419b40ff802203fa07ec01101f903ee00880fa8d23004452d467f80221c1223ac01108e919d600889068ce7004444f43ad80220eb231bc01123711826008910687f300441fc42e780220b9a2f9c0110d7517c600888148bd30044a1f45e1802258422d0c0112f11161e008966e8a6b004490f45258022330a291c0112eed147e0088bde89df) (ReplayFast.packedGroup 6 0x79c1d2839f19b5205668a81e71779203603680248f6f0c2cad947938c822dd2394ce4704f238c2323cd871b6609fc6e145f39b3e36843c88d9a8bab3a1c0938fd882372cfc61e901322ee304208bc1171c72046c70a447f90ea00921d8c1e70762191c5be43b187d60ec41d983b486cf470487d435d83ce4712189c3131fa9045e08b8728853338f414c8e1e862709fc795429984fe38d2145c4d516ad08e6106839282ef0d7411c816530be0c4cbc6931b0c5a56243a587b7252656641d4828b102a4554ab494d910f205dc1e0959a82ef0b9c0b285d5068a0d6c0bb428b87520104006800b05ce05940fb828b04de5d048328367053217cc1a2835b08fe05de6698b1b02ed17ce2ea956926925e4a2eac5d507510a6614c8e628bab0b9c406883706862cc45498b330baa230c3c98aac86cf17cc31b882086bb0ea4419868f04724c6c173816530be0d9c1ae4833af1a002c0b2959904de0dcc189823906da4194006931b03ee0ea441982e708fe20dc1a18a931186391241bd833173d20ce173834506b611fc5428b1b1575209e5d787df8fbe6092411c1e716e120860a790eb210d203640683f68f2b357c6ae85be8c3336fc6e085be8b2b008c722423982ca56641d4816530be16547f8978d00160c4c020823904c6572cba0837304de41946d88daf0f2a0034004931b0c5a10146878faf25261d2c30c8609027a062440fc7112f45186644b91470abe536450784d50d36295a11cc3a902ca617c2ca8ff12f1a002cba087950c320104a0f813304711e56bc68041263606722cac5ff0b291b468aa81650bae1d2a2cac61906265e340208165229e617c31697510da217f4392979131da0ea4b1d859507f65b7c1318395283e08e22cac16530be0ea4bc680412ea263b4bc8963b0c5a1b4417385951de2343c53b4619af1a01040b2914f30be0c4c2d585bb0b7a0dd440f97510e465e44c76848709721b94add870f0e1a14540b2914f047e0b9c6878ef10c321e5240fc16530be0de47f846038c76180a140cf9f05023c8240ac1652b3248823d9c7b301a1204626a8b928ff3135450543f9a22a04e20cdc19b001e0b6c22683f90ff21ce44cf480d86860b0a3fcc00f03360fe451b47df89aa2eba3c5c4d50f151f6e3ed82f905be375a3edcd9305c6362a3eccddf05da363a3ebd60308f11f2e0cc96ec80c34f7ca0780608f9357fc3f447a395522ea23b1d3eb09ee139c9c18a108237046c7054117823e045a394c8231d6517c6380870b0be11b7e27984e71601133e2ed84ce8da31c9c3a446858d96163a28ec1330a39195ebe185b9a3de09022c7c1992db9110626a81d90651109637284f509da1e7c212427b9a26079c13d4425aaba13b468d41db83b61d8a1f2d08f0c4e1aa20adc15b00490cbe28b954285cf05941cb83e505ce13540d6832f078a457c0e78b8f29ba035c07b85c7170e1104b8688c1081e109435686950da111061f282e709aa0cbc0b2915f29ba06b41e281cf01ea2da407b8b8721fe1fe458f91bb1552008c5c643e582ca06f40ec80cf02ca0b44b98432f8772059419782e709aa2e02197c1bd065d0ee61f583a8865f0594067431787be465420642e782ca0c5c59d82e7304d0c5e0b2980718210b9e0b282d1801e61ea08bceb3022e39fa156c6233249069e0d3967284b31a1c13741a989aa028402c81a90d5a30a48f786b283a718a485741a9a3de028402c82d1035251040e997470a1211ec89a8bc109f63f6a0e9c2ad0142016416881a92882074c5b68259062e1b7c5d484ed05ce413c2bf851317490c5e02c94410a1203dcb49847b088244d47838ba509f60ea4857956485cf171c3bf84ed0bc6496444042598ade05e40c28c07150e2e4c5d4858307721d64276887083a70ab405082d1035251040fb81ad03a615bc603974683a70164a2085c703a622048ab83170fea072c88e80d701ee1b7c173825904f62ee4827812f0b0d0966289805104b2413a18bc05903a622040f585c722ae2a2428988d10dbe0c5c54641d38efe444c3d187d90756074c06b80f71d222dca18bc4ed209d0b9e43391d9176d0ab60508059035213545f58bb1055a16ac2eb8bdd03d62a540bc81cb01ae03dc4339124855b47bc16880a10352510426a8beb00b207dc5bd86b5062e031c1978fed0dbe3c1c284847b180e4d5489a91bf05ce4adc2ad82ac865f177c31490af0d4638040d6908e862f0b4405081a92882135402c831717d65d145bd43178dbe3c1c8579630855b1ca440541a9814206a48f7800f05a20ab436f80590f961acc7f641a9a3de028428480f708f6301c9aa8441267206a42dc856f18890b4605087e684f713ec2768bb684b313b45e742059f0a3f9c13d8e8683570cf40e541a9818e06acb5440a18a2a02840d480c7027106a628a81f7014206a419e813902fe072ca55888d1c1d017699c81390276482402e84ca82ff145409c80c702fd07363f487168353011c020813682ff4ce4c5e40a181ea03a40bf9119014212d431485d70a2a07dc0d4965b027a0104a4e840b04261f240b2931d040a073438184070f7d07360e68718840b05943ed41a9814205fc25a86290a2a377409e417f8a2a07dc0d4817f111a12ec12c94a707c905fe0d4817f01d207dc10282c7867a45720d4c0a10bae14540d484b1111a550c40541a98a2a)))) (q (q (ReplayFast.packedGroup 6 0x35420384cd01451ed61e3838a8ebf450c7fc86f527c91a0e5208a5114f229b45548a6a8b8336ec6de908e81ab05949b582e701a2003c89e85c106e6035476545c181a20594007913d26d60b9c175979101a261fc2e0836b86d610122e0c16526d6113417380a307f643fc101938d05b261a2282c7f92e6508ee98486828147028c1499321063e14143f285c104760ac49498487096a12cc30385958b2a225a303c1632595172e12994da8b83028c28287e5063e18941498705264251e43a587470b961c9425a83bb21b62b9a11dc293014614143f2831f0e0a4c84a3c823b066e1d0c3da85c1090e131401186068b83028c18f8505052651e4990870504760cdc3da86250d52423c2e0800f0e621a3c722875f0cee551c1d596fe8ebf14143f298748033003c00c875e8f6b03443a18fa309890cde312938d251e4314bc8423b8526028c382932128f216ac2de823b21b63a6c25992cb112d08ee19b80a3063e141431286a92b320a4c99080a90e16034cc53803d04ca1ed411d8e250d751d7e5898c50866f003c28287e5066d181e4b481d912791416051831f0c4a0a4c382932128f2167c3538cd90da21414303906307ce292a303c2932642028c18f8505001e1a9c2568ff92eaa4f943038c048a0b0a4c99080a3063e1a9c2568ff9244219f466c85052eaa1c14a3c90db0ebe292c875906327ca181c517475fa6421a9c25985052596292a303c6ef1f06181c7df46d18a0a53d2303c2711e610c7e051860705264c8406884b3096a1c14a3c86d1063e0c6c86d838107f91b46068810906d2224c60496148ceb0c7c44981088c0f0e541498705264251e4051860706361b44385867505620f0c1e085e7046e091435d46d1872a181c18d829326421c14a3c80a30d4e19d61c0837f2189181e14983fc872b0e541684505896a1a9a1cac2932642003c1b4c2db1e6e42f4449429385ce0e54149800f06d2261c28243698526003c1ca80a3003e1f9417381651c8a008c2439791287661fc1b44293872a028c00f87030c0e0fec1738897133e28dc2218739251a0a4c15d8a048c0f0e541738505087b267c39c8a36872b028c00f870f0fca0fec17381650c4a4e3c3a586d122aa4a3c1ca85bb0776181c21e82ea8c0f1e0c44b43bb890e06060078594814739c405183bb0bba54dc0b298650f0a225c3d981808777028ca9b94d307f6375417381650452287c1dd860703ca288c1a28a368c0f393451b43bb8776278a0c0d4d32a6e0b9c0b2985705f60b84a9493bf0fba5042051d53729a6028c0c08872866f121c2ca4181801e0b9c722835906b60d1435d81810c0d028e007953729a6059422683fb05ce39c443f87e5014639143c2835906b61aec3af83370a8a0f9c04b95990cea3e223afd53705ce05943a592f12a510cde06485270bae178419b92892bfe15743af967f0bcd0cde9ce8265320e01fc19b487faa6e21ce4398023090e022a439c00f1c89194632889f2901b140427d880c90e31ffc50647298e52390a437c4532dd200bc447486d886241cc0b4442d885a6342435d06120060cf2248c4910742267a406ca67074a2832248c4912e6207643ae47f58ef21a544cf47e38aca1584296880c80db156c2af806c8f9f1de49cc475d94020e94519475181a2032c25a80a929e91bde314930081bb32f462e80dd18190476754811d1c3d172ebc895768b0f1a04a42455191fe161c2a882770dee1dbc7ba4587964223fa2a8ce770ede3a0218bc135170104260848317092304540f29730888700f4022819c881f1db451b411982323a1a206d11900164c22169c07105a63a22084c109062e04548af94dc875b452c9db8712821304d40844317826a0c5c084c10917010e9e2738490862f0c5c00783a7001e25ba1d3c2e7099a4302196c2e7080d0c5e18b8a2109aa281a18bc1d9140d0a863e7855083631d6c01983a6826b06c40f3840d035a079c87f8b7f062e2e441d78759026a103c1d6832d2ff251f48c987f516d22e1c06b86b92c8625845c288cb014220ac1508efd16a50c5e0f38316875b079c3f08b8c865b079c3a8413583ce10340f3832d17221e143f1817903da281c88e844d10d62e1c09a80f711a2220c44381cb26722e0c32d889d0b5616dc2dd81e10eba0eb43568b8509c2468c22181490b0e172c5c4486b83ce07b450387e32f862da48ec886a8b8715dc2e19207156a220c326865b2c1121ae35b8b830eba1dee44c88a110c222245e2859122ad1d7637289c2865b1f8c0f381ed140e5f0c5b4817921fe2dfc226875d119623344318889026a2e1cb3284ed170a482490380d717120cb40288b82826b05e40f388d1026a2e0a3a8c1ed140d04d694e844d03ce07b40818a07170a03dc284847b03964ce49aa81350049183e377860e89d7079ca38401183f6004226bc7c110e1036608a80d887630ec426b4401957e43f20c3c1870ef50e7e1cf840089831304635432d89d61d42165c32d0595180e0fd860290cf2354226485fa01e113242ec1fd0e4e02fa1c6c7f107192136058885c889711342254525847e35521eac3d50a491ace3598058908b079c1f58d3b06be2d9241ed30d218520ee2d493e687db43ec51c83ed14bd2016c528e1e869b2014524834d156d20e6b938b6c906f36946d982791b8520ce44693d109750d361a68afa9043) (q (ReplayFast.packedGroup 6 0x149c317852b0e8d05b68a78030818705b410580c2844f00c444681b90cc614a2105c0310592453a0dcc5271b4a20dc219889882db030cb64830b0062159444695fb1b5e149c36f816d0ffe34ea0b6c5272c0a1ffc681835115f905a604c8168818700c401c888d047e453c16d84490a4e372c6d78dab1b861c7c21988991b4a14a431986631b7e1db43068659114a1cfa01cc031111a1a3c027852724c618bc0fb852b0a5a158c2ab8837037235ac25380ab1b760094113843f0cd6095c3018d971ec2371a018c0390062082c0b280c30dee055e0dc8d6a8187158c2ab820b01861584235847102ca00e444c8da502da081c12a8d6b0372055c29441b99b660a0c6e140c38062012c293852d0aca188c107976f02d100e6018804b041605940b681f70ac2155c01c88372d5a02ac448812d02621f8c68c8470807315842ab803908e25494235403980621bdc105830b02ca05b42db85b50cd61a941c94031841605942db85b500620c3406182c50aae15840dc846d08e2082c0b2816d1ad622641418da50072370a162c3530415030e06183928373082c018830d03720594316816d03ee16dc2b085630aae3774a4e825508d63504325852901bd06e610581651b66370c41b8283018635aa0abcd410c9500e638686a48063372c01880c3041605940b684491afa36dc30b803910a6200441b80d129560454448823f012e04b46ae94571af1030e0b693f08063082c0b2816d089215842ab80c308e211b43088dcb0062055c38686a5113d00c61a98d7d037200c20abc527045a35cc19d8bdd03ce34c2061c20b0892030c30880318a4e2eac16d8d6b1b9635f46db86170062212c427882d10120b140ab8dab059236bc1a48b9a86a705946d940c38186184402086290a4e15942e995fb041d030e105816502da030a19dc52706761e446bf8b0e86770cec2478df70f22378a19dcd6f0f2235da061c0c306a635fc6c0833b050635da1a9c527161e2f745d5869b073a37a2061c52706a60cec11680c3161d0cee6bf8d810506359c2988d708187149c0f380c31a620e946b7420b8a4e155c451888b0676010498c820b2612026445482e70da61ddc2e9831686a7360c6bb81b91bdd0cee2ab856108e2222c0b6833b0aae158423886231116228c0b6852b0a4e15948a588990cd6369483a874d0d4a1b4c1a985d30aa60e645c443538a4e35fc281888e8677158c2b2914b30ba19ac83a814f1b5e0cec1a948a99b5e35f417d8dca914705b42b0855721264adc311958d08e112fe31192b682db149c29685610aae224428988a3097e011cc2f9093256e188c238809902da1844116832c897f224428885b30b4a12fc454801f1129228e44885110b6616940b288a3097e22a644c97c49147224425681650a263d0441b489f9b4a22666b582771b65225663e87ef1b9922462b0855708da5274235488f845a3542445c04b2df10cb62db85652e6609040e597372a56029c91940358e1e1c2c381888b006a3df47bf832d1f05222e01a82771f723efc1968fba90ff39dc17a82fb1cc11b7e5f38ba106a22a52307c8f92e3d10f626a8be885ff39dc7d2827d1e450bb617486ef1f7e09f479842e99f7209f479540d58cea2b4c0a28f370211006606a80192f221a0435486290c4a183c80382e902120bb41be831a85db006434086a90c52189430783fc85d30b6c174838906fa44344c3800f08790ba617482ff05da3e6a174cf2105d23c92307c11305cd0cb6245860e831b06344cf4305878257042f341efa0e602646ee4019860a0354990979105620c1406a81f70c521aa40a681ef142621fc1fe83c50032003c4cf8a37065a0674c28931b045a1cdc98e432d8c52083c0fb80d501060264bcc823921160c2c11794e90459006606a83052f221a9c314887f041e0ff41e283ab0d5207bc16d832d0e1e1eec509955f03ee0ac40a68897065e04f409c8019211201fc2e2823921160b34185822f07e208b436f854b0aea178c44091131c8a61d4906867690ff035435383052f2218a435481ef03ee0ac40a680410096067443f830d26ba101c387888a90ff012c020819d060a1a9c06a840710fe1c3c49c888b827a225a0f7c1091c224c240069553263a0ff4ad681ee860b0c14173816501aa223c14984052f220f04445488f860a0b9c0b280d52f2243fc445d38d082d0c160b286a701aa4c242ff80411116225c09e9877060a143c20283c32979222e0b29309001a18a4bc886a90cfa0f140d690ff137521fe9909251009e012c3fcc22f045914662ad85890a320fc427047dd810608e23b1c1a5112d1b7602c86b7118a1aca06ac6a710fe00f406980a9015a034409894ed30fa003c6d380d501761a3c15887f90f761f94385870309ba0ff43ee862926d652ac12a8097057208a41e280190b8a037c845830b0dba15d43b186df0bc63b9c44088832226216424a8477036a51945eb8b4522de2e6236fd3eb03c61b7a3b1cd4d0ec6139c2798cba8ec740c481790090eda391236ec0d510fe61f46d387dd0c520ac401e80d301521fe438180d129da52ac1fe87e526d604c405684dd012e629c22383c501be0064a4286dd0bb21ffc3b185c090ff035420387dd0d4e034402380d30e1e2c8a439c5610da11fe606a84068fbb03546d382b12f221f743409159017e011431286748fbb) (ReplayFast.packedGroup 6 0x1c5488a86f10272098c06185d50336261a08cc3a907f6053c3f28155239a012c00282e702ca0e5c3dd84e30232086c33b8987072e171c9e19535117e22242f185811c89086e0a4844d043608b4bae840115ca15dc42d82ee8437056c2c58ad6823308a40bb983705ce06cc0b296d30bd64734009922b016209a4007823d0186098c0cd811882ab00a4019c1550752007c0a782e702ca06340b48695043605dc14383730066453c34a8047084e46cc116421b87520b9c0628ece82d30ea43bc8c0482ab0ea400f8154805305a4014815587520fec1738155018a0baa0aad35b02ca1134173817702aa011c101928c805305a41d487e505ce086c0bb814102ca0dcc01992b70bde08a416c801b30fe121c014421b8752071e14983730c7105a61d487e505ce059438784030436142c1d487e50e1e100c00c83fb05ce3b2c0b481c706e6245a0b4c3a90fca1c3c20182e71d9605a42ff889682d30ea48af81688c730bac17345ff87521f941dd801884370ea43f2870f08060b9c2ff821b0ea63bba2ffc2e702ca142e9c782ea838f12d42508377038d100e00c82e702ca17fc0bb936b2612010409e96910ffe142c31c8e390806049c164450b9a1e142a31cd0cd032a05ca31bc60d10222db43d18bb28c1b07ac65a8a81151a2aa458d43e5a1360f92285c74b02e61bb4a6489f6898f1ab426342ef98e2312c2858c5485c70b9c7d781771f3e0b7c7974205890200920d9c2ef03663fc417182048bc313ac59c452fae664654120444782ca6324bcd90bc816712ec059871487d7132c09c43bf89aa2a1a0adc16102b50e5626a889a863f1e2c5d642fb8e164b4a170c2e702ca19c43d98e70850306643dc4005800a0ea20fac6c5174d063e09e8d0f05910556019837302830b84c5b403382ee0504173400580660b9c0b2831f000a0dcc0629861256e05dc0a0c60d1fe103161b9837505ce0594738829329a6457c9a1911f217a504431c9856800b05941fd81550e9600cc18f96f1221e17dc38e8725000a05dc0c785fd25a207d405595cb089a03142a0853d1e7e48cc24381810bba4b1c84a863702820972062c16507f605543a58033063e5bc488785f70e3a1c940028177031e17f496881f5031a02ac1738ecf018a1a6c3f2802883eb11348af9343228e21ac30490bb0abe5364068418f87f6318c14940c5829e43ac336402983021df444b400582ca1d2c29795cb02ee0fac1738e710eca36b417590d90a8214f40d38289028242e417d828105be0c8470f8f291e5e00a4091848f1092212c429882d107e200c0fa83bf000a07640624141834e09a41bc8165089a00fc805886b004a0504a678573112e117c04585e1088d055618f82e702ca1a941089861229e0a1c1708fb11c663b847d48f99031e055218fc70b003d044e3ed839480670b9c311861f00661b4c87f8113063d0d661ac86688dbf079c3ef46d38fde00cc38387c8872b1f646e8428b96ae0a2ca1b40338c46187c1ca81650bde00cc352d43b05cd198e0078c0901a10e562f786230c3e05941738ecb05b2198c1738ecb06e605941d493430729198e311861d05ce187c765837330ca39c232cd16b186a30cc7a48c388c671e847fe461782ca06b41ed87f100220e4218bc821073e0c5a17dd8cb1cc90b8630b82fb05c23e8230bceef05c63b7a306c20505f63de476c45f385ce08b439e873b0ffe2f9a2e9c5d718d5169e312819924420f743eb45618c4a5d542c7455383da2c32294cfe91fda1bac7ed41a786da0dcc1bc81a68a0707dc0fd953688c70954a39431386263ee2174c2e91cfd021e0f68086887f00640bb808a8867145404544039c1a382417d8e1281ff03fc9bd423384660c6408443499a760e741a4435386a60a2a1ffc1fb04d6163a1dcc3a516ad0d4e0f381ed1405021e50c808714350d2669d83a5175d0cfe2d397b8867702ac919867486730c6c08440c3818628d2164c0c314350b16c458402846708cc77942279ad636cc13e8d8684171a1c33d9536837325040f389ae82db016c012408783be0fac1208a2521fe05b409a81e71412021ca0d88cf108e0ebc19f416d82da5b1c4fb416d83ce28241d78a17069647aa061c0c302da05ce4f284d513cd05b617381e3143205cc50b40c3818605b426a818d077214120b6c3b902da08a4282416d818613540b684d505ce076447b8a3082db0764511416986e60a4a061c3b902ca0e5c0438a0b22be08a450c8a0114121dfc88588c7220a54d4bca8a16810f1e743e0836f2b2100e600c80d11ce100c601c888d006100e6018803902ca453a01cc16d0062013c293926303ee16cc29685a5018606e401c826308c6021c25e80ab004900e601c866b1129030e01c816d006218bc0fb852b0ac2158c0dc822725a614a432587032ec21dac6e6403982da149c018926303ee14ac2b08563229e05940b481b90072089c96984c50c962c9c381837d07fd00e6018914f02ca06e4061804f0a4e498c0fb852d0aae055c25380ab004a10fc01c8dcb1b661e446e14169806205b402785270a5a082c0b48262841700c48a781651b5e158c2b2816d06160ce498d80c30cd6089c6e585f31b861a543c88dd315d105b6293803124c615842ab825704aa5a7423984a5229e05940ab40c3818605940b640398062453c113830d0072370a061c0c30062))) (q (ReplayFast.packedGroup 6 0x429433e821b047e05640c58021090e1934143989f052621bc029823885271b6471a4287894a21b210dc00500421f720edc1c7000a00840068319033a01049698629041e4294041867d0471071e0e382870146086c0078019096a4dac00681f70f0612cc30380470942076c18e95770e4a1e5a0edc1c7050e028c9b5821b0032003c25a8a370966181c11694cb075605240ed87e5031a43ec50f41db838e0a1c051936b04360064a5584b3096a181c00780050ef20afc0ed85590ad60694bb78293293a0ae46f342bf803212d410d81c7050e028c9b587790966181c00780050aca00c4b5a8293057252746f242b9946e193c43881dd0ffe63da149c1c7050e028ca55821b2ede006425684b50ef2003c3c1880d0b824292143c21b001e006425a828588861e0c946976684d300140068235878a0e2a10dc21b045f0014ad2421b8032121c3f285950403001426641fda51a08020edc0470c521d420e3c00528e907163f2802283874b4c387813d0272010405893092852532a0d3c7e5090e060451b419b8fca121c0118896831f0c2c91141698e161c0caec84c4801b0034002837f07f9037615f81a8801b0034062801902d21edc25a973f096618a41168611031e1b443f280dc831f177406ec0dd0032003425684a1018a4dac31485db031e5a4c26d870310e5063e8b0804703fa029c166802481bb031400c800d008e52ac00280dd014e53b494681a907fa5114131870b0fcd037600680c5003212b49b594ab03fa0374063813b059a102a06ec0dd000a2b2206ec00d018a00640b487b7096a5cfc11684b3008e52ac3478005001e4a347a087e70e064b340c783fd2ece067451b83ab031a095403a82b901ba2c0a0c7cebb1d6214c4753400d806a03140cd8019095e001400690a525a619f46b6889f06fe0f92006c18f018a00640b4800d0616066c44680350e161c0c25284af03fa13140d391330a92628c12a813d14c1069e062888d0616202c93e832f14c1066e0628019001a06441858169000a08b46fd822e8323175c4d3418f859e003201ac00507f90036062801902d200148a795b3276e08fc00698ed021237ec002931d10fe00d4c4f400d803203140b493092d220034ad9914f000a0b643fc930900824edc17d92ad081905a698d8727061a5b6c8a7834082ab50a41fe411988fa17b42df85d70e8d042e1c490c4818b00141fe83c51bf6028a061c00527c2401c00783fd05fe0f14207409dadbe44ba019cfe71e6609fc7e0401798ae3e92002c3a9000a007c01980c500660b9ca1d83a9013a001400f81bd038a005a019c00500660ea40bb8165229e001400f814f013a06f41fd82e70186042c0078c090232063411687f50e7a3bec11a8fb1200a0c844f1411982ca488a085c01f029e076c08581452a59042e0b2914f1c2205dc17381b30216174c0b5410b837a0b9c0c686951df6070c2ae848702ca0b9c014889704de06044c396dd222a3b12061c04b075205dc0b2914f03fe00140a7809d037a0fec05d80292466112c00781af028a1f9c0ed8f89031a099c08c4029a45630249de40058752030c0bb8165229e1f9404e81bd07f600143dd810b005260dc0258155001e0b9c0c689871c8a060434d957b1d4240748219053117e1dc4245888927fd0556173800f037a06344c38181090e1a6c90d959c821702741d487e50215030e04e81bd02aa05a4061889682d30ea404e81bd038d030e06183a9013a06f414987e5000a05a421986ce82d30eec79f4155813a0ea43f2815481870ea404e87e501860556007810b83b2077416440c387520064243809d037a02ce3f28594813b0ea41fd800505ce05940aa809d01864d348af914721fe059cc3190bb02d6157c2b2856f009a0994238810b0fca1354059870f031e0d5c5598a4481670ea404e80c302aa05941fd915f269a42ec0b591470aca059c02680050abe15bcc318471021609949ad90ff035a177c1738e71018a50ec1bd887d0a8202cc71284330321042e2ef814f003e3a642eb8e712d4218240d340c3813a0ea40aa8149000a0b9c0b2839705260dec061816b0a4e066c2ee87e5029e007c2eb81a7031a261c722816902161a5445e883131aa1aec9598faf06b60d1454f41c5838a06320cdc3a90452030c17386771c8a1a2cc3a40c38752003c0cd8229031a030c1738165072e287c51b81e50efe1d5439c8e4d1159071634a82e283370ea4007809d05260dec1b9815505ce05942ee87e52eda1ecc39a801f031a28dc66486951c9a0d14c248a22813b0ea40aa83fb02ca5b4c2f7819b064a02720cdd34d22be54b204ec3a902ee05948a7815502921eec04e821b0336198c89e81c5090e008c715421b813a02ec0aa83a9009607fc1fd81650bba1e143f287b3001e5bcc7c482670cee19e408cc3970d2a0a14414810a813b05541d4983702ee05948a782e703660dec1bc8119013a1f9410d8c090e6a1004bae86951fcd086e08c816502aa05ac2e9857502ee60dc17381b306f60de404e914f0976138c3dd867727fe220c882810b87521f9417387bb130e59140b4409d82aa012cc1b83a902ee05948a781490f76066c2a28c092522210c3f3923f2c6a030c04e810b1ac1066e1738397045a10043ff85772ca61dfc5a74119800a0ea40bb8155306e0b9c0d991cd07f6053c3f282290232) (q (ReplayFast.packedGroup 6 0x571c2f5851b0d06084c0aa819d29be614498a40a5800a51a204ec3c110f901d629c85d880e7000400283fd054602acc45907f0bea0e0c1e0823d10fa01cc2ab85591b8a027409d4073800200141fe82a3078221f4c4585f5047a0f141c180ab20fe52a402f8ad700e601d42b18569013b31849f84075800200141fe805f05460f141e0887d311617d411e94a915ae01cc03580ab11b601a400a85ed256e0f1c1c1823f20fe563c9f88f41090e12ac25381150a2a26dcb3386990dba36e430c879519725062039c00d027615f438a8a2e80af4c6c10981090bde0e84ba7903880a73df413c8fb8805709e476c40079c7a06547d74001800a0ff41e28005001a4aa4a9b80530c5a529411f985f05b64c6c1868731000e193412b949d033a036c7228897022a01d404e8eeb1f3e225c08a80050f7606d409f8a7d0452160454281750eae1dcc45880010e520c8c71640018056054c40487fd00e6000421c80571b3a21da04ed00d1e0a3fec7b78e51043e00ac02b8f0880eb225c72280a500c7071434d818c800f001400692a900a61cc404e800f000e01d40758c050fca0eec03140eb81b20bcc13c86f31ef903665768fb880eb001c04e800f00ea1454052cc050d2a19da03ac005001a4aa4029873100c5001e04e8005001a54dc02992a90c5a529439880072b6a01d4289806280eb0034002953700a64aa4c2f862d294a025c1fe8047164604ec069944500ca0abcb4282b3239d001e04e8075000a0034a9b80532552617c18680470a0649e406c8007025a486c03281e90471001e00680052a6e014c98d92a930be18b4a528075013a036412a80db24f2003c08a823f07fa0c3409d84e301d640d47c68f051ff63b048158e5103e600ac09f80a50812114c02a800681d708b42bb80050cee0eac1d287b507822a5c542875909ad036600292a92a6e18b4a52985f061a011c281826300fe08e43fb814c813b001400695372552014cc2f830d0c5a01d43f980a90a061fdc06f4075800a0034a9b80532552617c1fe862d294a4c6c1868731008e140c3a1818d00c6121c2eb80750fe64a3444b80ad2596471c6639851094e15bc18a825509b61ea43f3871514d2027406c97a7140903661d282791eb23dd47568f7306460364504409da55254dc023928d1f7a0e947c08eb71ec60a34c824075800a1ed40c04063831a00141fe83ab01a2003c722822f0fca07142e2869b2a8e61d2029c005001a54dc04e800f00a60ab40754053800a0ff41e2818b000a00349549537008e018c069809d293a2c8c3888075040e0ff4056987f314e003c02988370a060d843f381890bba1eac3d6845d0a32406a0c5c005001a027400780eb8d8208047224075800a0ff400692a92a6e011c03180d3015a02a490d809d001e5294a5380750bd617b436083cf07a60f2c0e582370ade062c7ff987301d5018e04e800f000a00349549537008e140c06e8063055a0642031c005001a140ca9b809d2552011c06e800f00c652740c8c6c11c89018e04e8005001a140ca9b92a9008e03740078e45001a0014a9b809d0a064aa402380dd07fa01d40e1813b00a615140638487106e0714360819100c644cc18e8559000a0034954883707020dfc7a64063840e19b431f863d061606ec29d806320365f942d8839283230034002953700a6175c25b819103d216ec1c941c380a6175c002800d0a0654dc04e92a9008e0374063800f094e04b44db854d1c8a06ec1fe806d00ea095c360409d80a600340029537255203442eb809d0a925efa04ec897001a0014a9b92a9008e140c1e281fc80a700141fe83c5013a003c7228005001a014c04e800f045a1cdc33b409d800a08b40068a3700a61cdc0c640539f82014c7f34075800a4aa4a9b94a50bd6529c35d818d00ea3f7420c8faf04a638f41e1970a80eb001403a827922e23eec22b82491eba51cc1e4970a80eb3ddc3c88f8480a709e47c2400d80ea014c00283fd013a50a49ee83c5038e003444b81c30465062eaad8e4482bf0014a71415582e60d44ab1407580ea00642eb8053038e0034002809d0d02353c0aa86a319b24884b73912f2cda401c37e855f228e261c328987b060a532a0aac09d00ea4b4a061cf7d04ee39fa04ec05304d2001400c8487001a1ed42ca407580a600140e380210032121c00687e50e1e01d411a859480eb00642eb84871a9e12e42148595078a21aa029c09d0032175c0e3800500a65efc990815500e90276029874b0032071c002805302be4c84340818b095e0274061418b838e0014029815f2642062c0aac0b502a9062e029807502bf4c24ad98cfe80eb00140e38019001a4c84113949f1a9e16fc1c283fc80a7532c1d5800f0d1e014c3f2815f078a063451b818b045a01d450f418ba85202d400c85270bae331c30383850ad6426a0afc01900a61a7c381870f0e16071c0028021001a4c840f7815f0082377404182550316175c0b18549198e1d0c8f2856f0c9613120c5c00526421c3c010800d0032202c49a823882bf006434f932103de06748a0985102be1bdc98d880b04c624d401080190e5e1314115823880a7071c0068019000a076c0af816314960c6c9698629041e429498e867d0436014cc50824b23ae062c922818c8317003c8eb8a3680a7006400681c703b6057c0b18a4b06364b4c314820f000a) (ReplayFast.packedGroup 6 0x67207dc07b02ca0904c3290bb112e03ec00282e702ca5bd47698375223e504207dcdc502ca113495b8ff7008e12fc2f580fb037e5eaa03dc3a9028e03940b2800505ce01ec749813f1cd639c417c82df1d4a4e3c746413f827e01ee0b2803d00f6617c8a78155029e1fcc0688029084e17ca0a7c07b02ca617c9b58155000a084401e844d05ce04c4007871b029e03744c34155800a3fba03dc11d003212d4259807b000a0b9cb7a8447190901ee00c800505ce3cf40aa807b0dad04760728005023a3e1a0afc03d014e05b20aac165271d051e0a380bb02a703940028272828f02ec09fc041025f05949848118823b001413a8f34823303940028fe9106a3a22087c1651e7a0cda073c28b03ce2d52072c3a906da033e0028404818b16e489040b78d0e1a42059c4d503ce033c0ec8359187902967dc89d51f7d027e2ae9286813b129c02493a481371894b68407584c608941328207029a0e32035c3471f65017e81083011e05015e5ab834f172500d61dc8c8e8037131400c4017800a0b9c15b800d8c621012003c69f08f100060008007003657a400283fd000a00349cb8007002e377431685ed30b62234a4e801b00025d0415a80b1016a026c04f976729d200c401a80571bfa287202bc5ed2e8202dc4c44035800a4e5c4468a1d0bb212ec28887f50831006e00283fd002e001400685030002006c9cb800700821e6435d8ddd0bda52740079741056a02c4c8a8139083e145c21684188037005c0038001000a00340558131006a622c2f686871bba0314c3e801b079e017a00dc487001e02cc0078c052b7215f2001c0e50006039a00bc00507fa0f0c00380170082527400283fd07560004133800d00ae1cc498c830d078a0e141e38383078201ac35693e3222a625c0ab801b00ea28dc44b818d0132171c00285550ee21d9c04e8c83074a287c0ee8ac309ad0276a308a1f241a551c46388cb220a20aca9a829d05061d7473a832313c501d600287092b49006e00082590036004c88a86872b1e003c09c8189286a1c242ed85090db616fc03a8643099d01ae000800507fa001c00b805700824c6498d8383078a0c34ac7800d0a0601ac058805b2b7e5124012812f028e15bc26c406b800a0ff4003801704aa015c020931926360f04000830d001a01acc4b8063013a39e473a8e6d1cbe0c8c0da8b6a813b02741418f5d1f363b8c19197d4813b3ef47b18f9f036e0c8c5b54063a42e0a6c141924880af00140068001000e0ff400b806b312e563ca4e83c5070a0f1c1c183c1045e063404e871509c60294031800f013228dc02b880b045a1b5406dc14923f9015e00780410a4e16fc2eb941d0b1653a42a5810900ae0d1434d89e3184d018e0038017293a08bc006800507fa0f1403140a5800e005ca4e822f001a0004ac7800507fa01ac1e28385078e0e0c1e0809d0e2a15642d180a50df244c4635941d034e058c0cd40a5a93a1c540528063912e391403183bc814b176c2d1800f01325dc428d409d831a001c00b8041000a0ff41d58001001a44543848139112e28dc04c809d0ab2168c2b584bd21121be4116873706ce1754581409d912e0634c4b809d0a4e162c2df85d72112152ca7480570922042434d8c83068a293a04ec22d10161cdc25d8dcb297101aea4e93e31e8252bc1e2800f0e2a15f46024017800a0ff40038001001a03149cb80ab311601ac02f8383002e1a242fe8005272e00f405586471aca0464069406b800200141fe800d272e622c2fa8007007a02ac1e782a304be01ac06580d3001e025c2438e45038a418a035c001000a0ff41e7800d272e001c062801786363cdc05582d12341001e0008005000e005c0358017000e099400283fd000200140068007272e02ac13785fd0bea17b404e80170c8e35941e383c104ba4c4c11e872b00d2207c09d409d802e00140068007272e09941fe825d07860f043208dc5047901ae9fc83fc802f001400b8001000e0314006939701565d4c02fd07f26b9005e002800d000e00041fe806b014a1aec002800d000e4e5c00083fd311617d42f68299002e017c13f8f230b96091c0718f150cde0274a4a40a585322a6400b805f04fe3c8c0ca824702e63c5404e811c80d74e5c00784430fa1017e7d7824d1e5d001e00283fd00be001c035813d078a029438895a4814b098c37086ba80d700141fe8001078e0f1402f988b0bda011c1078263000e003c11787110276486c2438594800f00047a080a51ac20014006800702e6017c5628503033a012c03586232da6056423a985102920ff41d5899f078e08b458190fb1655001ec4b8195000e38d2052c00102be563c035800507fa02c488a83c5078e043c38887e6800f065400380738506382a035c05f000a0ff413186e1078a287202fc00507fa000404e806b0266017a035c001000a0ff415194a904ae01ca02fc001000a0ff41e2837d112e067498d805f0c46617412b8ef480bf00141fe800100d60a8c1e288972d6a63642d5809d1e82358402f85d713ee02741d5819d2ece05244cf8a3721f60f1c581406b8ab2177c2b5876280bf01cc000800507fa0274099800d00be01ac2be87150f9d01ae0398001000a0ff404e8d6102660034c4b82a32b1e017c3dd851d0fca02941e280db2e8217d411e806b09c2146c341974902a9036e009800b047a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a49f4870f0e1601ac22491df05fe4f8404f826508d2172c01a839d108901ae002806b001e4c6c9908681244201a49f4870b27c20bfc04f82650b962d640f38c88813f001498d800f00d24fa4990868124421c0c38786250146027c082d2b9027101ae002811300d6028c007931b26421a04910806927d21c2c9f082ff0b960412089c0052636003c9908681244201a49f4870f0c4a1aa4113949f0042150c2a089352ce6169c3f44105800a4c6c00793210d02488403493e90e1601acb9980a304ca0d4a051c0052636003c9909733035a008401f886b04820f6c95c976680d7001498d800f26421a04910806927d21c0c312806b012a4f74137809f87fe1fa2035c0052636003c990868124421c0c385870f0c4a1aa4a4f802125c611bc04f97df2572013424e84af01e20874ab682a480d3001498d800f26421a0431280270f76008417f876b06921f2c3b785e527c1018600282e880470014162401f83c204ea007c005001e4c6c00f92210046450c089959914e60c3c3da40238002044a007c005008a4c6c312806100d2003c256801f0d5251e433e806a801f001400781fb26363fe40118466801f0014312931b00c201a4022801f28f2003c33e869d00d71a84891400f800a4c6c011914328f218940308069017e1c9439180a300d61d0c3549887218a009c0a19667001e1dac1a487b10ede17949f240a3a146436a035c0050212189403080bf0e4a4c6c011914328f201a402286a9218a009cb79800f073d01a6002852b0e0a07ec34080be80c30014011931b003e0ac4a3c8705228612b43c98a5925261fdc0b1853d310e01a42f2865f0c7a19840308805048e3294ab88a3a80d31e4c38c825f048a1b0c51d4023800a4c6c00f94790e0a041403580230c4a1aa4259870b0e1e4a4c3fb853d0146189408286a9000201a2051c00502ba058c2fd870528f20114265812f0c9243a423592552b5606140519732825f097c12289e880d311142fd85f70c4a1fdc3f4853d033215cc0348168820b19f434e853e80d71c2c98d8105000201aa082c001000a007c98d98870c4a02fc391870b10ba1c0c3f487810f3623cc1ec85e7046e0d1c122942680d707e494d82450e41008e00282b1096a12cc2fb87030e164c6c00f86252aee4a4c303815d310e041401180a707aa0aec1e1834c804717ec022923304621f1a00fc62503f61a0404d80ab296a1aa425684a1096a007c2b0923300d617dc24387e92aee003c011853d03063912035c005015648cc00f85e910ba1fa49ae83ba803f07ec18180ab008a4c6c919812f09ca17a4391801f000a0c0c022931b0e963c6430b82a5258608343b58187255e01ac29289ef17e62d5c6478c9119160854646401f8e4614ac29e87430212001400f860f1b9d007e055923303f60cc4078801e825f07ec2fb86c70f261d1c94985271e3205744c48b6f0579047688a813a823300143b587e92285044e00287ef18fa450a087c0050ff64f8c0ea40fb800a187c2f4885d071d03960bd900b034503760028674815b00140569396819f001479b8338815b001419d9536807300141fa401fa01604ea00dc005272d005e00280df071606b41f4400da55200161d4801b00720034002817702ca4c24ad982e707520064b4880170be6007c1164005801a05dc17383a9015a0504002836a815b0ea40b2800d229e0014c3091cd0e3602b4309800f06c644f2056c005001a05dc84e85ef02ca039417381b32e9e101201cd7a9075100a6c3f82d8802f5c7c014400d802e003407283a9001e00e200bc00d005203940b2844d002e02b49c6874b1ce24e2c0b085d70752003c8af801b1b8a08341e680e5000a05941e3887921ca06c47c440ad801a039417383a9001e02b4a6998ab2a520ddc17c8d8905c102b61d4800d0036005c01480e505ce059434f80dd2e3e02b420b83c1019e0ea2056c3a9001e0b9c0b284b330ca12d4bcd822d0be64ed400fc1511ddd005e1d485ef001a006c00780dd015a00a4b8f915f03ae26d2006c165003e0ea40068045217644f4c3284870036005c2f780dd01f5006e0148005132229ca00bc3a9001a007c0b290bd02d644f485d986503e2005c0028515003662141b880ce80370ea400f8165001a44f485d98650a2a42f40b581f1008a5bcc00b85d701ca113400282e7003614d49a898aa802f175c0148165089a0b9c2ee85ad022629cc94985430a2a148a006c3a9001a005c00c869f01ba121c06783c50b2900361d48005001a0b9a00fc3a901ca39c400f80190d3e037448b802905ce0fdc1a18229058502b653b802881174a2c611407ba4be040a025c33d241100a61d48029001e0b9c0b2804b0032022c21f8119008e453c0aa80d3227a17cc2a59213130d012e056807b0d3e037402580290192121c07dc00f02ca11343cc859481bb05942268005078e11e2056c2b700f70474014804b0192003c0b2844d05ce617c06e898702a9012e08c80e5000a0594139812f02ee453cad996910c0900a60148153015a00a403d800501f604bc025819d02e6065472440fb80f6001472040ad80f6001405681231c8102b601480051d1100a606880fb00f60594056985f229e1fcc014819c815b0344c3280fb00f600141738165027e48cc9da80ad0152162c2eb9283034a15ac3968c85021e047209fc0fb00f6) (q (ReplayFast.packedGroup 6 0x13bc5dc428b83ce07ac0ef8a9323b22d2a0b7c00102de000414581e703d629fc0f68a03058264645b182f5119a22241788b6105f62d745b285c7280a0bba178c00105ea232c44e828b03ce07ac53f817903da280c178865d05822d9c35a904b22f22d6217dc0010516079c0f68a0303d629fc390842e85eb000414581e705822d9c3aa81ed14060bc432e83b332322b544b087a516c2165c5ae42f180020b440b742c1800205bc14581e721de0b02177d1d916b10a2e000828a85db1c2c386817485d706340c48451037d071e22981c685d3000426a8b6c85cf00f4020801a82bb00040ae400f8712003c11942e580021e143b587e900310b8e0008ba909e22eb216fc85d01bd031600080c4838700042684175838605d4228817680bf017c17a8ae084a7000412040e78002039a017c189022a068c05187150376145c0969089030206fc02a802f08a6094c99e860a855f006c16f800c83eb000414180710e22059400d8517211206fc157802103ea079c5da8453031260f40ef8355065107d600082af05c607d2157c01b090e0aba171c01b01420b84157c48d055e4e040b642e1800213545d342df827a527436742db8ec24a2216cd11904de1d3c01980010fd2335c03481df2eb90b5600082d322424d6c1be831885a7000418b427b8002344c13d81e7177613a45e842d18002195a15fc00112cd026e15f809a859300046a942c580021fba04dc03b0136006a161c0012e650afe00087ef0c5a1ba411496d1052502de6a583df016e00a215ec46d009229ea15cc001104d0ade2208ba6856b000418f42b3800234da158c00122410abe2478283037d003e00780ce84130824156401980320ab6038896b1fd1094e118816905e6094c0b842a3866653a214ec16303010a6e13b8f82800b001414d40a5800a029214cc00508d103ae00280ea81b3001406c4063800a018a149c00505a5014e0028052851b001444f4033800a00ca143c00531410a16002850284ff0014ba540d5800a0352119c0050465089e002822684f300143234275800a0bb2139c0050ebd09a6002989e841700141054267800a1542132c005106d0986002829884bf00141b44209800a082212ac005107508e6002823884a300141564247800a40da122c0050625090e00287be81c70014071423f800a14ca066c005019900860028020847b001445c4235800a205a038c00500e108c60028456845f0014128422d800a392a05ec005017908ae00295008453001447f4225800a625a111c00527d108860029844843f0014bd3421b800a0b5210ac0052099083e00285668403001462141fd800a42120f9c0052a3907c60028fb483df00147d341dd800a527a0edc0051ac9075e00293e083ab00149f241cf800a4f5206fc00501bd071e0028e96838b001474a41c3800a40b20dfc0051f6d06ee0028fbe836f001477141b5800a36ca0d9c0051b6906c60028390834f00141c741a3800a3eea0cdc0051eb906460028f24831b00147dc418b800a39e20c4c0051c69061e0028392830b00141c54183800a3e920c0c0051d5d05de002903282eb001472a4173800a3f0a015c00500563b8a0b8ce3d04f238ba015c02b1dd501ce0398e3c82db3f540028fb9050639fa0b5c6950145055e002815682d33dd413c8fae82cb00142aa41639d6e09e47564161800a3fe20aec4d51749055600281ad07b60e420a9c005264212b4a9b411384820a14b99403b800a4c82014c00526210066002803b27d2008c8a1987d05fa0344014820900320582085c87503c100ee00291430d02008c64b8005228600a48a293e90e32042c01d8fc28217442428b809c8077001401193e9228600a48a2871928861b943478fd12a5e3cd47f68e410c3600eca0386351f66114c178881c805300149f491430d02082401180290d521894055801901a2034c35892be805300148a193e90046044c386802928860982014c00500464fa48a186810212042c10482210d5217bc0144113800a008c9f4914301561a04084810b21be08249c881530d561c64089867482a7001410493910212042c8a1868127d2008c0a9885d000a4fa48a18109004602ac86f889282a761f49ba410b800a054a011c0050d3a1a7c9f491430412373c6e684a1095a12d40fd810b02aa4e4415281af004600140fd80ab04460094022823280470554011825c82ab001401193e92286373c6e6810b02ba0552011c00527d212d425684a104121a7c34e8023000a4fa48a181fb1b9e37344c480ab02c6059415291a1035e078492b41658d8e624c3c98aca82170e1c0854163a7220a940d7840b234105868f7816e82bb00149f4914309423c6425a8023095a12cc104869f0d3a05840028f19228607ec9f480ab02c606bc0ae8b6f0195058e0028289228607ec24382a50d8e1e4c7e88e411e6a3f6c7b288191fd90586064832d131214ba0aec00522864fa4055813b0195008e002801927d2450c34e802282ab001408493b702a740f400782e482a33f6c7e884511c81053e0b887e8828f00147274143800a090a0a0c1cf2e6504fe0029536825f11248ef4027800a009a089c61f10b9028e0028fbc813f07dc9349851275e0c2c47e406b8082118c12a85eb041d01a60028ca8806b4b54322851e801f003c000c001000a101a007c0052636003c99086812442) (ReplayFast.packedGroup 6 0x48b54319800260f218bc0012e71070600081c0862b00043cd431380021e32183c00113450b96000892285b700044ac42af800223ea153c0011a350a560008cf884d700045d4426780023352131c0011a5509460008cae848f000457a4241800230da11bc00119f508ce0008d28843b000457e421980022bfa10ac0011725080e0008ba683bb000454341cf80022ec20e4c001124906be0008920830b00043f4417f80021faa0bdc0011365053e0008cac828300045b6411380022cfa05ac001184502be0008c38815b000462040a98002304204fc0011541026642e823280eb0b3c11c404d8eaa1cdc2e6877f29f248e200fc21520a1003e000800f0b5616dc2d885bd015e007c25984a50d3a01d401d80b5035a0e1cb3981af2e660ac40f082a7009a08ca03ac001009e22348a7801f0d3a12cc0578035001e16f42d885b70b56090c05a81ad2ce606bc10683830562020c04c80750cd6202a00fc001006a007c3f4876b0525007e007801f00cb06b4158401f8002019400780350226027c0578049027e06b405681cf02de007c095929702860fbc0d78b6f01660ec200fc00f094e044c05780a9035e007a056c13f0b7616c42db85ab1311027e000800f022601942538049015e00d404f912102fe0724101409f800204fc049813b222a0732032c00f0152012403280a1000222348a791210126027a032c0a9019500d6000800f0b6216dc2d580af006a22340a0801b027e129c03285f50d7a1c5438b97292a421eec20e9595015a00cc0b7828b04d6636416d8237035a073c0a181c107de45aa032c5bd0b6216dc2d5967300ca1b2cb594141815e00d4446800f0966189c34e8065007502be14284b3004102660bd867e806b000401a869d0d7a167400785bd0b761a3405a85fd0bda16c42db85ab035a0e1c4c481af0f7215c404c914f101619fc89040998002006cb998049081610c406787490432448201ac00f0b7a16c42db85ab006a1a7c317862b0c4210ac09f80ad041a59cc03f95dc806b003c2de8199006a1ec4bb08065015e00342538098815f003c01a8065096617c4133828a81331c6c09f82510cd622ac4054035801e019401a84b3027e453c04c97610f5a0b3c0c24099801e019401a84b3027e453c25381990b7a1c542ce87b90cc2202c05f837f2c6501962de85b10b6e16ac3429672806b066400785bd001a00ec25285f10e06013c3dc803504c601a416182b102720194057821d288a468c960403580d20b0c04982b0801f00041578035001e0c4c0a0400f855e053c0ee800f007500d6157803501320506000914f057a1e3484d4099806a053c0ee403585ca00041578627094a091c0a781f7006a0264b728661052a17a41214099800207dc18c83f9048500d615784af0c4e1294123814f0282202c000866b03ee16bc34e87190632090c01a82630132094a0a0d14f055e12bc2528247029e00040fb85af0b6a09043a184c5051619849c88267257263640a042418002152412042af80020c1c8a782af029e091c25182bd0f1a125c2df831503ee18bc14983170e260bfc18cc7af08f10c5e00082950ed50c5600083138f0a1fa2157c14f055e053c1898307048e000400682930e361c5c88a902504b6045a189c0012e66000403487e8860f053c00d4247829e223412384a50035091e446814f048e07760ee801b044e426a123c88d029e00ec00788a6829f091c0a7888d05c9053e123814f0c5e0b920a7c4b3048e129c000814f0e361c543d387e8829f0a1433085e900020a54330814f0ed608f2089c0010962044a123c4b3048e09e415ec5270062202a123c0010966127c25885bf0f1a453c0ed41ff804e091a08dcd47282d022e000808b167e01c4059c3a50611022e0008b3f00022564b999121056e1eec18482c505161fa42c0808b02de0c4c2c6809501664d5c08d8c3709ce39ba08dc0010a2e215cb3d843b057a2cba059c00122425ccc04a858d02de0a2c2c089592dd602cc93d83a30e7205240ff957f186e47c4aab91390c9a046c079815a83ff220c442882f10f60c1c3ba81ff0c9a08ba189c0010516448415b81350cb227b4442887b0b0a308c8e396eb0e725882045c00105161604b999121056e0c4c09a865913da01e42c588852dd6543443d873901150c4e00097332242024c28b866b20e50c46000943c861f000426a8bb2856f000415b430d812a04d2184c00106110c161ce80a2860711bc09a430180021fbc114829325a6088a15cc09902690a2e14583010572079c0f681df03d6285c5a5947d15250a2e15c81df05150bee27492e885170bec15c81e705162d2c261806907c50a2e15c81e716960c0c14582b886070bec15c81e716f204d403484e90afe10f476883b3060612142cd85911af50c0e43088631102232ca028593282d0c060008bd303ce349a145c28b0aa50bfe000876a85fb11ec942813485f7000436f8001175e0b4418842f5848e1c3c14c42f180020d744088351077d0bbe3f0864f0ef655420dec001077d05760d683df23f2094a09ac001026a00040ae9660826b20540f382ef037a04d45df42ef800200e44b38eec8597000487296010fdd0b0600087ef00e104d600081e71dda1fb40f390ef05822e540f38bc1066a04d404391c705962ee40a483ec8583079c8778bc112520d2c1d791eb010e))) (q (ReplayFast.packedGroup 6 0x87202ac34d063100de2298286805f3f242298fd2805b2dcc0f38250804f1acc0f38322802f005c0168027009212cc06880d30d4e2c8c017802c804f0b0401b802d002e009c17681350a2e59e40af93250532522400c4037810e0d6401690f3002d00be3878070805b01e404380bd002e00b40238079251900b609f801702861aac0dd811d00f202740df8191015609840ed827901460344a4b9233095621340db818100aa00b408880e3045e00dc305402d805e047400b807901a2062c0a1864104c2076c13c813f0956525c426818100aa02ac91981b7090e028c0c88615005a02740df818305ee498403b881b0892214420d90630455062e38880708287050c12e816e83134b2c129414f8b5a0c4c11d411d80f20d64043407980f20b0204dc1bd013d01e60a7801700f2003c013809b02ea00640af81348137053c03c800f002e0014992809a80f3053c00b8079023a1c5c38a866b000904760c4813f029e04720c4c079029e005c0af921d1119057e14c9325294d01e60a7813502be422403c802702e9057e09a801704c2091417584552f3a038a0a7c2c1004e145428b8017029e01e400c93f10479053e02490890395026e175813480f304d403c871105d501e60888134802f053c00b80a30312026c0af81350316009c14980792c6a07d438881c7038901e600b802705260ad40bf801701461a54034832d03be01e20afc14f027a053c28b82b5002e028c34b814f0a2606241128195018247641a3409b802e028c006814f0136062c28b8461056a057c88a81308137005c00d90891016175c007914f029e026c2a482b100d206a200bc0170076062c0da9451036a04d40d98110836b062c0a78517036906ce0c5814f0e1a06cc0dac5130d4d06ce0c5870d0495062e09e814e802f0b040d9814f002e06d428b818b026a009c00c908905d906d609b91150e31005e0d9814f0e1e0a6400780168367053c09e868131f9053e0c4814f010d062e252870d0e1e062a0ccc5110269062e28881ff0269057e1a981ba8223062408881a2829f048c0c54017826e005c3138df4828f636411041338e1e05fa098c1331ac2021a095c18d0dd606ea066c823029d01960cc8184805f060c0c4824d032100160af802f05820194142816f019a06cc0da812b026201f40f081c1000a06ec383944b028e52a410f40058d5a1c543c7800483c305e41a241c186920ce40ef8140836b05bc11880650582057c0b794a7027e08bc38881b48367057c01781b3294e22340e08131012a0bd409a41c182de06cca5382308367057c0b780cd0582019409f80ab01a614540d981b5058201940b7815f019a04fc05580d30a2a06cc017828513ea1eec09581e1012a060c06a861f05163d2c0e083d5064906ce09f8147228a1c520afc02f058605e4173803d02de0b04032828504f645b419e815f1ac646149a6858d0366068c22f85a10f5606120d9d1850a22193438a94250366060a19ec17902de021c1a28085026a0cf438881a30caa0a2a19ec18d02420602173c08705820b9c388835885cf08c40b7427b8026029c1a2402f84a605bc066802e849f012c1584249868a0ac20dac1432e7a04ea066c2c100ca0b9c023822f028604fc388973d317d00be03281b50492629c14282c101a6486c055813f019a0994a53831305620d142af856f0ae2093c0988709005d093e591846b2051092644680490397456409f41b58582019412980c701921454158800f1c1e02840b78285027e0cf40e594ed252e050a0d9c2490335019603283548223114c0df40658222094c0888357049e52ac098816f056a06d40d98065014a051c32294731be20f8415840658c3a0194368411182de0d5c12794ab06b604c404a813522120bd430e8111216218fc32097b509be09ea1adc35723260b0a1abd4ab02de53b41ab822e86b30634094818886ab52ac1aa816f06af524c0a14355a95608bc0b7424f8e1652ac0c881a302de093c0c142f5831a068c22781be85db0bb417a43538dce068a14cc46f053204d21a7c51702690d1699c8732860b13b4135415d887604d2073c35f0696039a043c15d068a079c043415d82ba0b0a116c6950609065e12081e7168900d601a819709aa0ac48d682b509aa076404583090a2a0ac409a96012332090408484e9074606320cbc06902260c7415f4035806a01e618481ce806b01a41588581056a171c3e981c1016a022c2438515032e00d44418885026a196c43d966b0b0a04240b7926900f2052418d857900cd065e2c087d327fe138c0e085c7056a0ac416d8113016a00d409a940504821b2496680ed09c611ec9aa8135090e065c033800f074a20940848875021614dc176822c806b070405a875705b6121c2c6809500a20c6c033800f006a11bc2368325249e4bd201ad21d006a4c9215ac05900d20ad40f3954084c72f5c0f38262802f1c5488a800c8003000400b4119800204621a6c0010c6d0d2600085e080af000402b434780021da21a2c0010a0906e600081b88687000441c43418002204219dc0010f990ce600084ea8653000419443378002640a0e6c0010399052e000814a866b000421242438002090a083c001020d0cce0008364866300041da432f80024492196c00121f90c960008fea864700046594321800224b218fc00131e50c7600097748637) (q (ReplayFast.packedGroup 6 0x21e09e8086827304e4043413b8276021a0dfc1bf010d06f60de8086811b02340434221869e021a04bc097010d02060408086843b0c3404340c98192021a10cc515010d085e2878086825b04b404340f981f2021a07ac0f5010d01fe03f808681df03bc04340f181e2021a079c0f3010d03de07b808681d303a404340c7818e021a03ec07d010d0226044808681db03b4043420f8f7a54f20a3c5dd028d03ae34780ea84171f0c3a042098f12120a0a7c5a3029d080e05982ac83ff02cc104417182e2005a0fdc5c5074d07d60fd886a83e71b6400b4155841e08fa008c01102a9062e2d2818a83b706b413f41d5807e0ce209ac4730269073e2358134839711b409a41c7883a04d20e2c421026906fe2898134837b143409a408d811a04d20ddc66b0269025e04b81348373197c09a41b58cca04d20bec465026902060408134810b021409a4091812204d20bdc589026904deb6b82948237091c0f38a8c81c308dc0f38b9881b708640f38a9681530abc0f388e6813f0c1c0f38930812b0b740bd4079873a005a026c2cd04a900fe0f381d9037a00fc05480a100f201340cb813705160b2c2c081e30662027cab382c30b1654340b7407983ce07640de803f0152404c2bb804d032e02cc09b80a125ae0b2c198403f837a0ac409b919903b206f403c9013066200fc2ad828b037a0764026819701660b0c045850924061ab4050877f2cea48b201fc137037a079c0ec82db009a065c161808b250643e49818509007e05641f883ea80f3471c09b40518dca0b12026c04d037a0b0a026c4d5011613540f3804d056a076416d84ed0b921adc0598137056202840288135280a1dec4418bfb0cb605bca8692690b1605243e2831b261501460be80950b1a01440cf87c501b60a2a026c04d0dca01e2026c1b50b92013409a80b3280a2204889886109d210dc26186b90b32121487680e10b3606e408d8515037506f687f8136809b013405041bb85220a5c7eb8f7d2a8a3d7a026c1e7009a034e18780d2809b01341ca877f0d7202cc0f384d503b2153c16d81b900a20ac2026c04d036906e60f382e10651013635c80b3051606142bd87370eaa46c402688c90d1e21ec92d960a809b1ef4026413789aa04da0dbc1050515024e0498086806b079c01a82c2836b06d40ec8330836b079c034830e83673ce468f831683531354158413783b204da0cdc3a5002d04de09b828903ce06a40b78217013a068c6f5819a83530b0c15880930347079c04e8016826f079c1a081d900b9036606c80a2822f045c02cc137010d009e0138058833b1354306419585e6068a061c0c30319058e38580188063527401881350b6e16d46db8dbb089e186208fc053023e058a0c5c5b3057a12da03ac20d211e01d200cc0b3003100be2378135031611bc09a926b1c6e11540174107837e041c73e418b9fa638ec2288fca80e701cc00b418982c2075422782f531523ca20a2c79f054d050e27b8202823b06fc73e82831f99046626a808a80a7014c7ea408b83ce022a082c0b3057d028605081e7061102860e781eb03be07b454a832d010e02845e5810516f643bca3e833b05420cba082c1cf03be0cb40f597c3152902860e781df065a07ac54a97c3039e077c19681eb152a07b404380a128fa0cba050c1cf01422dec1598105026a0bbc145410581420acc27681cf16f607b404381df065a07ac54a80b3037202548de80510a2605242e18bdc8143073c0f6808703be0cb40f58a95037210bc19781190a2a02844fa810509d2476409a410582c204141224119839e077c19681b903d62a540f68087085e0cbc5e5806906760a84be18b7a82230b4c00b40998cc2199c04c80d482172104006410784fa3ca2071c0b30032161c14940d386220cc2059c28b063a02cc3e9836e81a3045416140b58b1a04d2059c2ff0dd21b9418e807983ce00d203ac0bf029a01d200ac015007602cca76807901ea0b22059c11904160f7415d4015827e19f4300803b008a02cc00a8145047102ce01d804500f2082c30084d307ba046203cc13f0cfa0554161405d967a079c05a4039803600e4130813f01564684a7694af30fa0a1402e810b056100e600d8039027e02ac02480d3001e062a01cc18b00720bfc0c28018807300e40378017006601a415894e900f2079c0ec809c80f301e419b403980de07cc08e87450e8603440718039026a02cc0c282c50a2e01a48d382b08167034414282ad0dd20bfc28b97612f025bb201cc06f002e062c0a18019007202cc18e40e3823a03443a1874500de07cc13c82850626175c30381070a7a038c09a83e70846144c41e853481c709e409f801b08a6114407182450c06126c28a89890221041e2eb85470562157c0349421020e061410440d1827e006c05580d12466175c0c4411d823a062e37482c50559057e90482b0823b01bc0f9815f0036047423785170a22034208ec13f003602ac30f87472b2a1c8c08e826e82bf09e400d8313026a114c22880e3048a057c0c58c61035a48a428a82c28317187c3c3874682bf04d4228824500360344096813f003602ac86f806f002e067416a414388a6114407187110489022e0ec808a823b0c540c282ff05590446374814b02fe0ab2082d4b5020902f60078934806b00d4145409d865a0e940894079873a5fb203bc1dd074a) (ReplayFast.packedGroup 6 0x429a026c0a1009600ac15a804d00ea01dc05282fd073a07f47428fdf04ee09d49698f8280ef00ac025804d00ea3364b1e81d30cf608ec01d80ed04dd01d602584bb00360034123888d222a086a026c2b501421a5402684bb001a05b4051817d022e44541ce8076809b0ad4050861d0bca5b4417e803b293a005c03c81fd05363a12025c04b009a01d40dd81b5294a058c12a4075809a012c050802b056a1a5403f8fd50bca0bf403a407f809a02cc15a80f10302012c06380c900ee06bc2f2823b01e602bc07b807e81e3028403c839d012e05ca03ac0a1031a3f5c1ce81fc809b012c05080c90056013408582b50d2a06346dd8dbd1faa0b4c1ce861d0bca167c66c84b5296a03c47eb807501e607f2085c10b293a058c122410b8166028403c811328022204889828b020a03f487f80690682634c06940f181421a547ea85e52d2607f47eb404d8096031c064804d001e042c09d949d02c60a147078255035603c2085c0a1018e0324a76811100f206040f180f701e601fe01288750561013627d82b48097012c15a80a10d2a042c02684b31fba193c145404d8056031c03f810b05ea0134017407fa96a0964123404d8142012c15a869502160b4c1ce8181031201340b794ab0ca63f72026c313018e032403f8207004a083429682cd009a061ca7a935e8097003c01794ed001e00ac0638155005e0284064804b0126057c1ce8181049d057e03f80f1267200940fc821f0bf10556a5a82590e29012e01780a101ca0014169839d0302012c158807d08fd042e085800f0442073ca76821d02bd042e063802b0216025c15a80a1060612cc34a82471fba3f5412c86f5058a08f2085c0c902aa167c259802f039e53b4040810a82ab00ac05082b50d2a031c06482471fba3f5412a82590dea529411e8f07082214840aa80f30475042e10e8248813b05fc11e409980c24b4c061402b8142026409480b3051600ac18094ed013900ae050802b013a53b40628093043a05bc32a810b27a6075a04ec01700f2041404e416781e24f4a04cc129051600ac0508099027604e4062809301ca0014082839d01f90266145809902de04ec078c0930561039638d93d30031026605982b5058a56f2036c0b5043a072a015c02b0bca028430e868f0c9a01b40fb949d022201e404c86a30b1e003c069828b0b8e16041078731034653a4062409980560284036949d00f2179434e82b5016601dc1628fda80ef13ec17e81ae80db18740b186a32da20052015c253050a075406480c7005600e408880af0212024c03f94ed056a097c012959902ce0262015c1d5018e032412982850316188ca4e821304ae053c12e81e91c1e00ac12d813a8057028403c8017050a05c40b48187059a0c2c012802b01e201b483680e5032601da12ec0a1293a01e400782b50d2a3f5412e80f9035d0976a4e813a83ab0a1445384bb00360034a4e914f009e045c0ea825b81e20aa43f8802484a7094ca53825580720b4c05782b5000a0062129c4bb111a006a111c29303a6088a083c061020e113c0eb41c5ada208a2046c08d038a0c0a120c4fd2f6906e60dc82b4845f47dc012421b812e016210ac6270c42091a0fec1130d6e05da0f3c37d027d07960f6818082cf0ac499c8166806b02cc01a401d803a002c00981c303c20342086c1130d6a034a058c0b100b604320f1c4e902ed07760598ebc83b3004c11741d5801a02c408b41c98156032a02ac10501f900d601a8054835f00d41824143806a050a0d4c03505c5015e01a8056834f00d41a141a5806a0cda0d1c035063d066e01a8318830300d41724177806a09aa0b5c035179d052e01a8a80828300d410a413d806a2eaa095c03503b9049e01a81c8823300d40d74113806a050207ec035022502be05082d302d502b605a81a4813704ac051408b812e001201fc0fd047500d601a80a10352079410e819a806b0a2c01f803503ca03e407a80d70142022c2e780b303ce041412094051102220c430865b220a26e4264403583ce028404585cf016613540ec8035015a026c1db82b4813706a40f281d909aa079c04d82b7007e02cc9678219048204e409d84e90126049c08c403583b213540f3809b056e02bc01a4119800a05da057c0a109aa022c2e7803f0166079c37291571102220c4309105145a166c1ee880f02965a94120409b890e0462045c1e303ce022c0ec809a8117079c26a808b0b160764057408b89aa076480984d50116079c0ec82db03ca00fc09e81a30bae149c1ee81fd0f0a55a403e820d0436056c0d388751a4904f62eb8127002e024c260813d000a01c209ec0b3030a088a01fc03f03ce0ba40ea412981ea47b2093c3a50141048609082b509e2138c27f813d024e094c75c8181025238520c0c6eb1d6e52d4756818119363aac147802c8303060412d82711d51094e15a8eb90dde3ad2093c121024e396a119c233073a0e84133423384660e6467440ff8d9a03fa0e7c55f0ade073a128c39b0211093607b813a849706ec15a4217842e0ad2123c57d0e2a0ad211fc0b32d8a028211dc47b022908e638c84c7039d05ce0028172837b05740de84de84430884181423784420ad2118d4e90e62460c145422f81d20d120cfc0b5043a067a115c21d016a4972112c21d027504f60ae84de822b057426d40cb822a032a086c1150219)))) (q (q (ReplayFast.packedGroup 6 0x3400b801b0002005406c800700a6006400880a08033012400d8007012e08ea00bc01b0002005400b819500a603ac37a80511fd1005e00a801b000e000401792350392003200ac00d0036001c00084b3005e00f40e4801b000200540288272802b003400d8007000212cc017803d094212d4063814f006219f471180ca801b000400d80070142005406c824702da00341ce84ff222a08ec07840158036005c04c4011873a03c2000c00701a2005400080b30036004400c805b001e010c17e949d02a1006600a801b0032008c0264019835a000400881f7002a006c0908623029a062c048809d0bbe02cc03a8059017e00640238f4d27c6061c16f818f059e0b5c0848211007e017c0ba401981660a4a008c015000202740598123002201d4087401180020054091801b240601342b69137030900060d680150036000400881f710be219c100812f024607a2008c011003e00040d685df002a006c019804d00320234a4e804b096a1284a55804f0549012e059801b000e13f472c4033802a007c011c0430036230405e4011803e00040d680150036188c30f861d0096188406780d501ba07a425d80450022006c003804d03ce06143198146803f005400d863b00b60a1400f83d10299007e00a80750002007c3118018803f016c142863b00ea02cc00f80af03b6080c14982cf097d007e14280b7035a177c059801b000e02e437180df027e17f40c58535014213f42eb96e1003d00060d68015016606e4085824b004616a4100828b000201d402d80b700e602e40d88fb307ae039c02b4001835a16a410085d7002a092c08581b9003600cc05280bf01620cfc007826d09760004a52803905b100ce00a824b035a080408581b90bfa00cc000818500ca44da019c5fd035a08040ed858f059e0614169807080470054125810b037206b4019802307b660c411a814d0b1e02c40ed8185059e032400c4023802a042c0dc8007004607940a64023802a092c08581b9035a080401181850001008e0d685df226e158c3ad8534800302cc00d804d016e008c05293b7232242a416780008067092c08581b9035a177c00d807500b60a1405b814d00e602e401986e280e70a1405980af03b60b3c00c9093052500ce83b818b027d005e2808006802b001c0aa84ff09e2006c00a80e500e602ac05180170136060c34a949d02fa44549f1863b05561a1c01c81911c1e08ec67480fb05f200ca055c0ab01ca006c0038117222a08ec088411781560394003801b05fa04461198153007101ce00a80e5000e13fc00d84bb038e5024003801b00e6045c09291151d061bac7424015800e13fc00d8015001a179417e803b293a028403c80f0802b001c00d8015027e011ca4e801702e2047c04bc0a70195005600d800709fe179417e8097014203c403c949d29da005408841558036001c6de8dbb02aa058402980c3008e12d406382090195055600d80e502aa05b2072c61d01c905560558007003609140a9c0470195051e120816e8267070c00340998dca0262091c163056903fe07f82b4824340fc15a411d84720ad2088c6e50241009e3728026821706d415a40e381c60ad2007c00f056903c637281a88033006415a402380460ad2072c6e52da103261d682b4818f1b9485240bd839a0ad2058c4e5056902bea5682b4814b131415a409daf960ad204bc6e5225d024614f82b4811b1a7415a407f8e1e0ad203bc709056901d638382b480b71c0415a40598d7e0ad2027c6610569013638b82b48097199c15a40438e160ad201bd0ff01a100ae04881c28037006c003801d85a2034200dc043003a010c023801b001a02cc114870f0589006e0218047009e006c015804d033202cc01b40438036054c02184ad257204c2021c01b0072044200ec01d0086012c026c02b003601cc00382b501421a540918e828097072400340438056006c0038199001e02cc0e4803780e6047414984530e220592015c01b000e12b496992b90e1e077200ec01b003a129425681f304d200ac3868037033100ae00e84ad0085007600684ab04ca006c00380a10222032c03c8313014e388c14e8785034e141c059809c8037006c02081f70039006e0a994af0036089c2548681028e04cc0ff401d803a010c28380b30056001c06885df00960a4c11484a9093226240fa404b8e1e00340c280b11205010e0598300803b001c06594ed003900ae29680070056009402180ab095a0992021c157051a4ae400e402b8b6e004c02d81ab01a1001e0038219056a06fc271828b0c9e02cc05086950dfe22844449400800f010c003804b005629cc15a817f009a14a410a81c4809b00ac003817f009629cc1114043809612ec003802b14e6013403b817f045100ae003804b0056003c25d81392572090a003c04b0042010c05e800f09761a7c34e807f000e1c0c14040438096016401080750272021c0748043058d01d602584bb009a01d403b803a80ff0f7c02c4075809612ec969802900b3016403a40778d024b4c8979663020d0166026804b0056003c02c84bb2dbe041c0b3802e80b302cc15881ff04520a4c03b92b900b101de049949d01c901d615a804b009a13ec04c816c809b012c015804d001e12ec03a803b257204e203ac04d0096003c25d869d0d3e02cc015807504525b7c0468221012e20ca03ad2b90436) (q (ReplayFast.packedGroup 5 0x27c13183b3002e006c05380ef003e046c0bc819f029201140ad802502d60564084820b0141007e0f580068037001c006801a802f003c0168263000e0ecc87f801701c1005687f8014803707ac08d4015801e005407b8263000e00b41d980b301c2005c11b8087043a067200bc75909e615fc26b80a0802b000409c8217231648240bc8034801f001c00a81eb05620b44007401589ce1714059801501ae006c11b821d010e02ec00b85e30033160414540178166006c27385c51102220c430885923fe219421a841300d9005627384770b8a02cc00681031106216400a84950032464c00b401983be001a00bc00106650056059800d0206221442a887b1106441421b857f09ce171400380bb004204c40378093011201f422c886902de0784209848f03be028419890132e5608c4128400d846e0892003c001002e0adc0a080b3001a05dc0db80fd000e034c55481290225001e00381b721de03f2006c015000e05e407b9208800f0ac40598007002e05040068217025a05dc00c890301a5006600082b71552007a006c0010256160c05980070176060415b8017001a00640bb80f7002601a499c803d01fe06ca00cc103110a215444188591102218427985c508ee006c93b849501ae1ab4347813b08b6091a006c0010256160c15b80b3002e050400c81772afe221443d828b001a333c0bd81a4801b00640958583002e0bc400680a08033001c0c080f70026045499c803d01020812006c001002e05043ab82b70b8a02cc00380bb02ee003423b957f25fa4bfc44088830c9a218442c8493092a104c3c8830301160472003c007000202cc00c801702820adc11b857f0206221443d80a1021259ac145401fa3da044a00cc001056e005c050869b016600640038217046e01fc03b81770206006c01c888301ae216409881fb283a01ac20a8063027a044c06280930545001e00082b7010e04e4003800d09e603dc10e82b0803701eca7f4019800202cc0718228802f43fc00ac0550515004e10b824c801b0004006401180f20282007c14b0542036a006c2b709ce05da004c35d02560d440a040078002030c030858702d90006004801b001a003c000830302660ae404280070056079406881e129da12ec419803b06564ae2004c00d001e000400d800905a60bd2004c0a1001a02cc00780010036001c004802f05ea0e7427e8acf0302034400881c3110205e443a91130202044c8c8834131a6034c01483df0ce50026006801b001e001c0048013019612ec000810727a200bc04181c28023010401e8060801b001c00884ff0036003400a8245008e07240294011801a001c00b80490392) (ReplayFast.packedGroup 4 0x144002400f8d6e0012006c001056d001e00080052d7a08b2002c007000200340a18004800f000400682b7001e044c00380d3016600649d688812226004405098d30281004601b8004801f0074002400780d2001a006c1ed0009001e06880058002001c006800501660a2c05081df0b8e0ca4158858100de0874049810309e605bc442835f0caa21548a69734800b001400383df03dd00360088006800b00040028347000200140cd9193000200140068145011e0c8400380d7001e03a407a80ef019a0ecc35c823f119623344318889033605e4009815b033e13a49004013800202ccb9194050455003e0008005068d00360008005001a03dc1a3400d842e001409c813b007a0004190819b068e01f40f040058166001c009800f042e005409c813b0562003404984f31fb600141f98faa802b004c0038c3f000e004c00780f9042e02cc15881c12a62005c08188812226005200bc00101e603b40ae821d016a01b40438135009208bc84c40158516001c24480a0801f004c007800703be065a009c1290166001c00a8017042e03dc0099339007a006c081888103d6444c01081792ece01f40e885bb03c20eac26e801f0129008685b80a902964dec1d9801f8d5a08fa00dc0f7042e001c08a800d0b76120419381aa802f00540078007005a))) (q (ReplayFast.packedGroup 3 0x462c0698009004a00ac75f88070005006e00d802f00464d843b6901e802703f400881f0800b0a2c00b80110ba2006c8d28887113a0014009801d003e0cc407e90e500ba0d2c7d9401f8d5a0a246a5802701ee00840de4005802e17448d28887113a0a240f6801f01fa00143568d4a807307b40064005821a0012013c027000900060008136806f0004066403580020d1a019c00500020cd2018c813000900be00096bd000900b6000972280571abc002402980020c82012d1e30009008e27c800480431f54002401f9c4e001200ec6b50009006e349800480330004060401789ea001200ac0010289004e37d80048023) (q (ReplayFast.packedGroup 2 0xcc0f58019000e035c00081790166019c016920705f6221410e887b00120a2a005c03503d6464c00c4009869600c40564007a1fe00d2002c00b02f20762001c28b020a001c14580130ba2005c8d28887113a220c00280110036049c08c81130ba2005c8d2888510f6220c88288812226160407a8d2d1202) (ReplayFast.packedGroup 1 0x80b300060282000c00d007200d401481eb003205e4002800b01de00042c5815b0341000601a800b01ea00dc07b8015001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36408 : (runProg 6 (evenMask 217) (s36408,get4 s36408 0) p36408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6385 := (m.poolC false [18, 53] [40] 0 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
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
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h24 h48 h78 h88 h92 h93 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36408 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,Z7708,(R u1 Z3 1)⟩,⟨(R u22 Z894 22),(R Z4751 u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R (R Z1674 u80 80) u92 92),(R Z5206 u126 126),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2517 113),Z6706,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z174,Z3758,Z174,Z174⟩,⟨(R u22 Z1114 22),(R Z4907 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u109 Z1931 109),(R Z5350 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R (R Z6977 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z343,Z4098,Z343,Z343⟩,⟨Z1326,Z5022,Z1326,Z1326⟩,⟨(R u48 Z2069 48),(R Z5669 u124 124),(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨Z2867,(R Z7255 u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z554 107),(R Z4306 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1505 93),(R Z5117 u78 78),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u48 (R u43 Z2248 43) 48),Z6218,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨(R u109 Z3143 109),(R (R Z7574 u24 24) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R Z7768 u92 92),(R u65 Z31 65)⟩,⟨Z967,Z4771,Z967,Z967⟩,⟨Z1770,Z5246,Z1770,Z1770⟩,⟨(R u113 Z2551 113),Z6784,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z191,Z3831,Z191,Z191⟩,⟨(R Z1173 u24 24),Z4927,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1979,(R Z5413 u126 126),Z1979,Z1979⟩,⟨(R Z2781 u126 126),Z7032,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4149 u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1361,Z5041,Z1361,Z1361⟩,⟨(R Z2101 u112 112),(R Z5766 u126 126),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2916,(R (R Z7423 u24 24) u88 88),Z2916,Z2916⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4560,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u22 Z1537 22),(R (R Z5136 u78 78) u126 126),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6394,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R Z3234 u47 47),(R (R Z7641 u24 24) u88 88),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,Z7816,(R u65 Z64 65)⟩,⟨Z991,(R Z4823 u124 124),Z991,Z991⟩,⟨(R u107 Z1827 107),Z5276,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),(R (R Z6828 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3879,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1276 u29 29),Z4973,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z1995,(R Z5582 u126 126),Z1995,Z1995⟩,⟨Z2817,Z7141,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4182 u78 78) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1415,(R Z5064 u78 78),Z1415,Z1415⟩,⟨Z2200,Z5792,Z2200,Z2200⟩,⟨Z2971,(R Z7444 u92 92),Z2971,Z2971⟩⟩,⟨⟨(R u16 Z730 16),Z4620,(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u93 Z1599 93),(R Z5164 u78 78),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨Z2329,(R (R Z6476 u24 24) u88 88),Z2329,Z2329⟩,⟨(R u48 Z3267 48),(R (R Z7658 u24 24) u88 88),(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1038 u88 88),Z4867,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1875,(R Z5300 u124 124),Z1875,Z1875⟩,⟨Z2661,Z6908,Z2661,Z2661⟩⟩,⟨⟨Z320,(R Z4040 u124 124),Z320,Z320⟩,⟨Z1310,Z4993,Z1310,Z1310⟩,⟨Z2048,(R Z5622 u124 124),Z2048,Z2048⟩,⟨Z2838,(R (R (R Z7228 u24 24) u88 88) u92 92),Z2838,Z2838⟩⟩,⟨⟨Z500,Z4228,Z500,Z500⟩,⟨Z1432,(R Z5084 u78 78),Z1432,Z1432⟩,⟨(R u107 Z2232 107),(R Z5992 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3044 107),(R (R Z7507 u24 24) u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 Z789 16),(R Z4728 u124 124),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1615,(R (R Z5187 u78 78) u124 124),Z1615,Z1615⟩,⟨(R u48 (R u16 Z2455 16) 48),(R Z6568 u92 92),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,⟨(R u48 Z3283 48),(R (R Z7680 u24 24) u88 88),(R u48 Z3283 48),(R u48 Z3283 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R Z7735 u92 92),(R u65 Z19 65)⟩,⟨Z929,(R Z4756 u78 78),Z929,Z929⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5232 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),Z6714,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z178,Z3762,Z178,Z178⟩,⟨Z1148,(R Z4912 u78 78),Z1148,Z1148⟩,⟨Z1955,Z5373,Z1955,Z1955⟩,⟨(R u113 Z2725 113),(R (R Z6981 u24 24) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z347,(R Z4116 u126 126),Z347,Z347⟩,⟨Z1338,(R Z5027 u126 126),Z1338,Z1338⟩,⟨Z2079,(R (R Z5705 u124 124) u126 126),Z2079,Z2079⟩,⟨Z2874,Z7264,Z2874,Z2874⟩⟩,⟨⟨Z559,Z4384,Z559,Z559⟩,⟨(R u93 Z1510 93),(R Z5121 u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u107 Z2270 107),(R (R Z6304 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7587,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3534,Z7777,(R u1 Z36 1)⟩,⟨Z971,Z4776,Z971,Z971⟩,⟨Z1775,Z5252,Z1775,Z1775⟩,⟨(R u113 Z2555 113),Z6797,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1188,Z4931,Z1188,Z1188⟩,⟨Z1983,(R Z5417 u126 126),Z1983,Z1983⟩,⟨(R (R Z2785 u86 86) u126 126),(R (R Z7070 u24 24) u88 88),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4154 u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1383,Z5046,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5772 u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2930 113),(R (R Z7427 u24 24) u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4574,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),(R Z5150 u78 78),(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,⟨(R u109 Z2316 109),Z6448,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3241,(R (R (R Z7645 u24 24) u88 88) u92 92),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z7832,(R u65 Z68 65)⟩,⟨Z998,(R Z4835 u124 124),Z998,Z998⟩,⟨Z1837,(R Z5283 u126 126),Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R Z6847 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z286,Z3883,Z286,Z286⟩,⟨(R u93 Z1281 93),Z4978,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2018 u47 47),Z5588,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2821,Z7191,Z2821,Z2821⟩⟩,⟨⟨Z459,Z4190,Z459,Z459⟩,⟨Z1419,(R Z5069 u78 78),Z1419,Z1419⟩,⟨Z2204,(R Z5857 u124 124),Z2204,Z2204⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7451 u92 92),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z764,(R Z4644 u126 126),Z764,Z764⟩,⟨Z1603,(R (R Z5169 u78 78) u124 124),Z1603,Z1603⟩,⟨(R u48 (R u45 Z2333 45) 48),(R (R Z6484 u24 24) u88 88),(R u48 (R u45 Z2333 45) 48),(R u48 (R u45 Z2333 45) 48)⟩,⟨Z3271,(R (R Z7667 u24 24) u88 88),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3707,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),Z4879,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1882,(R Z5308 u126 126),Z1882,Z1882⟩,⟨Z2670,Z6942,Z2670,Z2670⟩⟩,⟨⟨Z328,(R Z4051 u78 78),Z328,Z328⟩,⟨Z1314,Z4998,Z1314,Z1314⟩,⟨(R u48 Z2054 48),(R Z5636 u126 126),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z2842,(R (R Z7233 u24 24) u88 88),Z2842,Z2842⟩⟩,⟨⟨(R Z507 u78 78),(R Z4242 u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1439,(R Z5102 u78 78),Z1439,Z1439⟩,⟨(R u107 Z2236 107),Z6044,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3063,(R Z7526 u92 92),Z3063,Z3063⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),Z4735,(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1623,(R (R Z5191 u78 78) u124 124),Z1623,Z1623⟩,⟨(R u49 Z2505 49),Z6586,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R (R Z3313 u112 112) u124 124) u126 126),(R (R Z7684 u24 24) u88 88),(R (R (R Z3313 u112 112) u124 124) u126 126),(R (R (R Z3313 u112 112) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,(R Z7744 u92 92),(R u65 Z23 65)⟩,⟨Z933,(R Z4761 u78 78),Z933,Z933⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5237,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),Z6724,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z182,Z3799,Z182,Z182⟩,⟨Z1162,(R Z4917 u78 78),Z1162,Z1162⟩,⟨Z1964,Z5381,Z1964,Z1964⟩,⟨(R u22 Z2743 22),(R Z6999 u92 92),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z351,(R Z4126 u78 78),Z351,Z351⟩,⟨Z1350,Z5032,Z1350,Z1350⟩,⟨Z2087,Z5755,Z2087,Z2087⟩,⟨Z2883,Z7291,Z2883,Z2883⟩⟩,⟨⟨(R u16 Z577 16),(R Z4464 u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1516 93),(R Z5126 u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2299 45),Z6332,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3176,Z7617,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,Z7785,(R u1 Z40 1)⟩,⟨Z981,(R Z4781 u124 124),Z981,Z981⟩,⟨Z1781,Z5257,Z1781,Z1781⟩,⟨Z2574,(R Z6808 u92 92),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z232 65),Z3863,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1192,Z4936,Z1192,Z1192⟩,⟨Z1987,Z5545,Z1987,Z1987⟩,⟨Z2792,(R (R Z7111 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨Z392,(R Z4162 u78 78),Z392,Z392⟩,⟨Z1401,(R (R Z5054 u124 124) u126 126),Z1401,Z1401⟩,⟨Z2175,(R Z5777 u126 126),Z2175,Z2175⟩,⟨Z2946,(R (R Z7431 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4584 u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1580,(R (R Z5155 u78 78) u126 126),Z1580,Z1580⟩,⟨(R u109 Z2321 109),(R (R (R Z6456 u24 24) u88 88) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3258,(R (R (R Z7650 u24 24) u88 88) u92 92),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z87,Z3639,Z7842,Z87⟩,⟨Z1005,(R Z4846 u124 124),Z1005,Z1005⟩,⟨Z1850,(R Z5289 u124 124),Z1850,Z1850⟩,⟨Z2646,Z6852,Z2646,Z2646⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3976,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1290,Z4983,Z1290,Z1290⟩,⟨Z2032,(R Z5596 u126 126),Z2032,Z2032⟩,⟨Z2828,Z7200,Z2828,Z2828⟩⟩,⟨⟨Z478,Z4202,Z478,Z478⟩,⟨Z1423,(R Z5074 u78 78),Z1423,Z1423⟩,⟨(R u43 Z2213 43),(R Z5862 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2998 u124 124) u126 126),Z7460,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4688 u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1607,(R Z5174 u78 78),Z1607,Z1607⟩,⟨(R u45 Z2337 45),(R Z6496 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3275,(R (R Z7672 u24 24) u88 88),Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z160,Z3713,Z160,Z160⟩,⟨(R u22 Z1100 22),(R Z4898 u124 124),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1887,(R Z5312 u126 126),Z1887,Z1887⟩,⟨Z2677,(R (R Z6959 u24 24) u88 88),Z2677,Z2677⟩⟩,⟨⟨Z332,Z4060,Z332,Z332⟩,⟨Z1318,Z5012,Z1318,Z1318⟩,⟨Z2059,(R Z5648 u126 126),Z2059,Z2059⟩,⟨Z2851,(R (R Z7237 u24 24) u88 88),Z2851,Z2851⟩⟩,⟨⟨(R Z511 u78 78),Z4252,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1496 93),(R Z5107 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2240 107),Z6074,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3072,Z7538,Z3072,Z3072⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4742,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1631 16),Z5196,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2509 113),Z6596,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3319,(R Z7688 u92 92),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R Z7757 u92 92),(R u65 Z27 65)⟩,⟨Z957,(R (R Z4766 u78 78) u126 126),Z957,Z957⟩,⟨Z1755,Z5241,Z1755,Z1755⟩,⟨(R u49 Z2531 49),Z6751,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z187,Z3826,Z187,Z187⟩,⟨Z1166,Z4921,Z1166,Z1166⟩,⟨Z1972,Z5396,Z1972,Z1972⟩,⟨(R u22 Z2752 22),Z7005,(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4138 u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1354 u92 92),Z5036,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2096 u112 112),Z5760,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2891 u88 88),Z7406,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z593,(R Z4506 u126 126),Z593,Z593⟩,⟨(R u22 Z1530 22),(R Z5131 u78 78),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u45 Z2308 45),(R (R Z6356 u24 24) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3182,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3581,Z7792,(R u1 Z44 1)⟩,⟨Z985,(R Z4796 u124 124),Z985,Z985⟩,⟨(R u43 Z1793 43),Z5271,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2588 49),(R (R Z6823 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨(R Z1197 u88 88),Z4966,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1991,Z5550,Z1991,Z1991⟩,⟨Z2807,(R (R Z7115 u24 24) u88 88),Z2807,Z2807⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4174 u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1410 u92 92),(R Z5059 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2193,Z5785,Z2193,Z2193⟩,⟨Z2959,Z7435,Z2959,Z2959⟩⟩,⟨⟨Z688,Z4596,Z688,Z688⟩,⟨Z1590,(R Z5159 u78 78),Z1590,Z1590⟩,⟨(R u109 Z2325 109),(R (R Z6468 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3263,(R (R Z7654 u24 24) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,Z7848,(R u1 Z100 1)⟩,⟨Z1025,Z4862,Z1025,Z1025⟩,⟨Z1859,(R Z5295 u124 124),Z1859,Z1859⟩,⟨Z2652,Z6873,Z2652,Z2652⟩⟩,⟨⟨Z308,Z4010,Z308,Z308⟩,⟨Z1304,(R Z4988 u124 124),Z1304,Z1304⟩,⟨Z2043,(R Z5614 u124 124),Z2043,Z2043⟩,⟨Z2834,(R (R Z7215 u24 24) u88 88),Z2834,Z2834⟩⟩,⟨⟨Z488,Z4214,Z488,Z488⟩,⟨Z1428,(R Z5079 u78 78),Z1428,Z1428⟩,⟨(R u107 Z2227 107),(R (R Z5872 u124 124) u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3018 43),(R (R Z7489 u24 24) u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u48 (R u16 Z781 16) 48),(R Z4716 u126 126),(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨(R u93 Z1611 93),(R Z5179 u78 78),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z6532,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨Z3279,(R (R Z7676 u24 24) u88 88),Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z166,Z3719,Z166,Z166⟩,⟨(R u22 Z1104 22),(R Z4902 u124 124),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1913,(R Z5337 u124 124),Z1913,Z1913⟩,⟨(R u49 Z2694 49),(R (R Z6973 u24 24) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z336,Z4074,Z336,Z336⟩,⟨Z1322,Z5017,Z1322,Z1322⟩,⟨Z2065,Z5664,Z2065,Z2065⟩,⟨(R Z2862 u24 24),Z7246,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R u107 Z545 107),Z4276,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1500 93),(R (R Z5112 u78 78) u124 124),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u43 Z2244 43),(R (R Z6122 u24 24) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3077,(R (R Z7570 u24 24) u88 88),Z3077,Z3077⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4747,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1647 u24 24),Z5201,(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u113 Z2513 113),Z6650,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3351,(R Z7696 u92 92),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3380,Z7721,(R u1 Z8 1)⟩,⟨Z907,(R Z4752 u78 78),Z907,Z907⟩,⟨(R (R Z1675 u80 80) u88 88),Z5207,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z6708,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z175,Z3759,Z175,Z175⟩,⟨(R u22 Z1115 22),(R Z4908 u78 78),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u109 Z1936 109),Z5351,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2718 113),(R (R Z6978 u24 24) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z344,Z4100,Z344,Z344⟩,⟨Z1327,Z5023,Z1327,Z1327⟩,⟨Z2072,(R Z5670 u126 126),Z2072,Z2072⟩,⟨Z2868,(R Z7256 u92 92),Z2868,Z2868⟩⟩,⟨⟨(R u107 Z556 107),(R Z4308 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1506 93),(R Z5118 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u48 (R u43 Z2249 43) 48),Z6226,(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨(R u109 Z3145 109),(R (R Z7575 u24 24) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,Z7772,(R u65 Z32 65)⟩,⟨Z968,Z4772,Z968,Z968⟩,⟨Z1771,Z5248,Z1771,Z1771⟩,⟨(R u113 Z2552 113),Z6786,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z194,Z3837,Z194,Z194⟩,⟨Z1185,Z4928,Z1185,Z1185⟩,⟨Z1980,Z5414,Z1980,Z1980⟩,⟨(R (R Z2782 u86 86) u126 126),Z7033,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4150 u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1362,Z5043,Z1362,Z1362⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5768,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2921 113),(R (R (R Z7424 u24 24) u88 88) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z615 u92 92),Z4562,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1538,(R Z5137 u78 78),Z1538,Z1538⟩,⟨(R u109 Z2313 109),(R (R Z6401 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3235 u47 47),(R (R Z7642 u24 24) u88 88),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,Z7828,(R u65 Z65 65)⟩,⟨Z992,(R Z4824 u126 126),Z992,Z992⟩,⟨(R u107 Z1828 107),Z5278,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2612 113),(R Z6839 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3880,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1278,Z4975,Z1278,Z1278⟩,⟨Z1996,(R (R Z5584 u124 124) u126 126),Z1996,Z1996⟩,⟨Z2818,Z7159,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4184 u78 78) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1416,(R Z5065 u78 78),Z1416,Z1416⟩,⟨Z2201,(R (R Z5814 u124 124) u126 126),Z2201,Z2201⟩,⟨Z2982,(R Z7445 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u16 Z732 16),Z4624,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1600 93),(R Z5165 u78 78),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u48 (R u45 Z2330 45) 48),(R (R Z6478 u24 24) u88 88),(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,⟨Z3268,(R (R Z7659 u24 24) u88 88),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3684,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4868,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1876,(R Z5301 u126 126),Z1876,Z1876⟩,⟨Z2664,Z6913,Z2664,Z2664⟩⟩,⟨⟨Z321,(R Z4044 u126 126),Z321,Z321⟩,⟨Z1311,Z4994,Z1311,Z1311⟩,⟨Z2049,(R Z5623 u126 126),Z2049,Z2049⟩,⟨Z2839,(R (R Z7229 u24 24) u88 88),Z2839,Z2839⟩⟩,⟨⟨Z501,Z4230,Z501,Z501⟩,⟨Z1433,(R (R Z5085 u78 78) u124 124),Z1433,Z1433⟩,⟨(R u107 Z2233 107),Z5994,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3045 107),(R (R Z7508 u24 24) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u48 (R u16 Z790 16) 48),(R Z4732 u126 126),(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨Z1616,(R (R Z5188 u78 78) u126 126),Z1616,Z1616⟩,⟨(R u48 (R Z2456 u47 47) 48),Z6574,(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,⟨(R u48 Z3284 48),(R (R Z7681 u24 24) u88 88),(R u48 Z3284 48),(R u48 Z3284 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3418,(R Z7736 u92 92),(R u65 Z20 65)⟩,⟨(R Z930 u86 86),(R Z4758 u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5233 u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z6719 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z179,Z3763,Z179,Z179⟩,⟨Z1159,(R Z4913 u78 78),Z1159,Z1159⟩,⟨Z1956,Z5376,Z1956,Z1956⟩,⟨(R u113 Z2726 113),Z6988,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z348,Z4118,Z348,Z348⟩,⟨Z1341,Z5028,Z1341,Z1341⟩,⟨Z2081,(R Z5706 u124 124),Z2081,Z2081⟩,⟨Z2877,Z7270,Z2877,Z2877⟩⟩,⟨⟨Z565,Z4422,Z565,Z565⟩,⟨(R u93 Z1513 93),(R Z5123 u78 78),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u107 Z2272 107),Z6308,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3169,(R Z7596 u92 92),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,Z7778,(R u1 Z37 1)⟩,⟨Z972,Z4777,Z972,Z972⟩,⟨Z1776,Z5254,Z1776,Z1776⟩,⟨(R u113 Z2556 113),Z6801,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1189,Z4933,Z1189,Z1189⟩,⟨Z1984,Z5515,Z1984,Z1984⟩,⟨(R (R Z2786 u86 86) u126 126),(R (R Z7083 u24 24) u88 88),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z380,(R Z4156 u78 78),Z380,Z380⟩,⟨Z1385,(R Z5051 u124 124),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5773,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2934 113),(R (R Z7428 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4576,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,(R Z5151 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2317 109),(R (R Z6450 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3244,(R (R (R Z7646 u24 24) u88 88) u92 92),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,Z7835,(R u65 Z69 65)⟩,⟨Z999,(R Z4836 u126 126),Z999,Z999⟩,⟨Z1838,Z5284,Z1838,Z1838⟩,⟨Z2626,Z6849,Z2626,Z2626⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3884,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1283,Z4979,Z1283,Z1283⟩,⟨(R Z2020 u47 47),Z5590,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2822,(R Z7192 u92 92),Z2822,Z2822⟩⟩,⟨⟨Z472,Z4192,Z472,Z472⟩,⟨Z1420,(R (R Z5070 u78 78) u124 124),Z1420,Z1420⟩,⟨Z2205,(R Z5858 u126 126),Z2205,Z2205⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7452 u92 92),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R Z772 u80 80),Z4648,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1604,(R (R Z5170 u78 78) u126 126),Z1604,Z1604⟩,⟨(R u45 Z2334 45),(R (R Z6486 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u48 Z3272 48),(R (R Z7668 u24 24) u88 88),(R u48 Z3272 48),(R u48 Z3272 48)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),(R Z4880 u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1884,Z5309,Z1884,Z1884⟩,⟨Z2673,Z6945,Z2673,Z2673⟩⟩,⟨⟨Z329,(R Z4052 u78 78),Z329,Z329⟩,⟨Z1315,(R Z4999 u124 124),Z1315,Z1315⟩,⟨Z2055,(R Z5640 u124 124),Z2055,Z2055⟩,⟨Z2843,(R (R Z7234 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R Z508 u78 78),(R Z4244 u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1493 93),(R Z5103 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2237 107),(R (R Z6054 u24 24) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3065,(R Z7527 u92 92),Z3065,Z3065⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),Z4738,(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1625,(R (R Z5192 u78 78) u126 126),Z1625,Z1625⟩,⟨(R u113 Z2506 113),Z6588,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3314 u112 112) u126 126),(R (R Z7685 u24 24) u88 88),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R Z7745 u92 92),(R u65 Z24 65)⟩,⟨(R Z934 u86 86),(R Z4762 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1731,Z5238,Z1731,Z1731⟩,⟨(R u49 Z2528 49),Z6729,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z184,Z3800,Z184,Z184⟩,⟨Z1163,(R (R Z4918 u78 78) u124 124),Z1163,Z1163⟩,⟨Z1965,Z5382,Z1965,Z1965⟩,⟨Z2748,(R Z7000 u92 92),Z2748,Z2748⟩⟩,⟨⟨Z352,(R Z4128 u78 78),Z352,Z352⟩,⟨Z1351,(R Z5033 u124 124),Z1351,Z1351⟩,⟨Z2088,Z5757,Z2088,Z2088⟩,⟨(R Z2888 u88 88),Z7292,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z579,Z4480,Z579,Z579⟩,⟨(R u93 Z1517 93),(R Z5128 u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2300 45),Z6344,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3179,Z7622,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3570,Z7786,(R u1 Z41 1)⟩,⟨Z982,(R Z4782 u126 126),Z982,Z982⟩,⟨Z1782,Z5268,Z1782,Z1782⟩,⟨Z2575,(R (R (R Z6819 u24 24) u88 88) u92 92),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1193,Z4940,Z1193,Z1193⟩,⟨Z1988,Z5547,Z1988,Z1988⟩,⟨Z2795,(R (R Z7112 u24 24) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4164 u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1407 u92 92),(R Z5055 u124 124),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2176,Z5778,Z2176,Z2176⟩,⟨Z2947,(R (R Z7432 u24 24) u88 88),Z2947,Z2947⟩⟩,⟨⟨(R u16 Z682 16),Z4586,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1581,(R Z5156 u78 78),Z1581,Z1581⟩,⟨(R u109 Z2322 109),(R (R Z6458 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3260,(R (R (R Z7651 u24 24) u88 88) u92 92),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z7844,Z88⟩,⟨Z1009,Z4859,Z1009,Z1009⟩,⟨Z1853,(R Z5290 u126 126),Z1853,Z1853⟩,⟨Z2647,Z6854,Z2647,Z2647⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z3980 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u93 Z1292 93),Z4984,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2034,Z5597,Z2034,Z2034⟩,⟨Z2830,Z7201,Z2830,Z2830⟩⟩,⟨⟨Z480,Z4204,Z480,Z480⟩,⟨Z1425,(R Z5075 u78 78),Z1425,Z1425⟩,⟨(R u43 Z2222 43),(R (R Z5869 u124 124) u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2999,Z7464,Z2999,Z2999⟩⟩,⟨⟨Z776,Z4690,Z776,Z776⟩,⟨Z1608,(R (R Z5175 u78 78) u124 124),Z1608,Z1608⟩,⟨(R u45 Z2338 45),Z6498,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u48 Z3276 48),(R (R Z7673 u24 24) u88 88),(R u48 Z3276 48),(R u48 Z3276 48)⟩⟩⟩,⟨⟨⟨Z162,Z3715,Z162,Z162⟩,⟨(R u22 Z1101 22),(R Z4899 u126 126),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1888,Z5330,Z1888,Z1888⟩,⟨(R Z2678 u124 124),Z6964,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z333,Z4068,Z333,Z333⟩,⟨Z1319,Z5013,Z1319,Z1319⟩,⟨(R u48 Z2060 48),(R (R Z5650 u124 124) u126 126),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2852,(R Z7238 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u43 Z522 43),Z4262,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1497 93),(R Z5108 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2241 107),Z6086,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3073,(R (R Z7567 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4743,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u16 Z1637 16),Z5198,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2510 113),Z6600,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3322,(R Z7689 u92 92),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,(R Z7759 u92 92),(R u65 Z28 65)⟩,⟨Z958,(R Z4767 u78 78),Z958,Z958⟩,⟨Z1756,Z5243,Z1756,Z1756⟩,⟨(R u49 Z2532 49),Z6755,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z188,Z3827,Z188,Z188⟩,⟨Z1167,Z4923,Z1167,Z1167⟩,⟨Z1973,Z5399,Z1973,Z1973⟩,⟨(R u22 Z2754 22),Z7008,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z357,(R Z4140 u78 78),Z357,Z357⟩,⟨(R Z1355 u92 92),Z5038,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2097 u112 112),Z5761,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R Z2892 u88 88),Z7409,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z606,Z4554,Z606,Z606⟩,⟨Z1532,(R Z5132 u78 78),Z1532,Z1532⟩,⟨(R u45 Z2309 45),Z6366,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3184,(R (R Z7634 u24 24) u88 88),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3582,Z7793,(R u1 Z45 1)⟩,⟨Z986,(R Z4797 u126 126),Z986,Z986⟩,⟨(R u107 Z1815 107),Z5273,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R Z1198 u88 88),Z4967,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1992,Z5552,Z1992,Z1992⟩,⟨Z2809,(R (R Z7116 u24 24) u88 88),Z2809,Z2809⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4176 u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1411 u92 92),(R Z5060 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2196,(R (R Z5786 u124 124) u126 126),Z2196,Z2196⟩,⟨Z2962,Z7440,Z2962,Z2962⟩⟩,⟨⟨Z696,Z4608,Z696,Z696⟩,⟨Z1591,(R Z5161 u78 78),Z1591,Z1591⟩,⟨(R u109 Z2326 109),(R (R Z6470 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3264,(R (R Z7655 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3674,Z7849,(R u65 Z115 65)⟩,⟨Z1031,Z4864,Z1031,Z1031⟩,⟨Z1862,(R Z5296 u126 126),Z1862,Z1862⟩,⟨Z2653,(R (R Z6889 u24 24) u88 88),Z2653,Z2653⟩⟩,⟨⟨Z309,Z4012,Z309,Z309⟩,⟨Z1307,(R Z4989 u126 126),Z1307,Z1307⟩,⟨Z2044,(R Z5615 u126 126),Z2044,Z2044⟩,⟨Z2835,(R Z7217 u92 92),Z2835,Z2835⟩⟩,⟨⟨Z489,Z4216,Z489,Z489⟩,⟨Z1429,(R Z5080 u78 78),Z1429,Z1429⟩,⟨(R u107 Z2228 107),Z5972,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3037 107),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z4718,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨(R u93 Z1612 93),(R (R Z5180 u78 78) u124 124),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6534 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u48 Z3280 48),(R (R Z7677 u24 24) u88 88),(R u48 Z3280 48),(R u48 Z3280 48)⟩⟩⟩,⟨⟨⟨Z167,Z3722,Z167,Z167⟩,⟨(R u22 Z1105 22),(R Z4903 u126 126),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u109 Z1918 109),(R Z5338 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2708 113),(R (R Z6974 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z340,Z4082,Z340,Z340⟩,⟨Z1323,(R Z5018 u124 124),Z1323,Z1323⟩,⟨(R u48 Z2066 48),Z5665,(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨(R Z2864 u24 24),Z7247,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u107 Z547 107),Z4280,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1501 93),(R (R Z5113 u78 78) u126 126),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u43 Z2245 43),(R (R Z6124 u24 24) u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3078,(R (R Z7571 u24 24) u88 88),Z3078,Z3078⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4748 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1655,Z5202,Z1655,Z1655⟩,⟨(R u113 Z2514 113),Z6694,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3352,Z7701,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3382,Z7728,(R u1 Z12 1)⟩,⟨Z923,(R Z4754 u78 78),Z923,Z923⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),Z5225,(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2519 113),Z6710,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z176,Z3760,Z176,Z176⟩,⟨(R u22 Z1120 22),(R Z4909 u78 78),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z1939,Z5353,Z1939,Z1939⟩,⟨(R u113 Z2719 113),(R (R Z6979 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z345,(R Z4112 u124 124),Z345,Z345⟩,⟨Z1332,Z5025,Z1332,Z1332⟩,⟨Z2076,Z5671,Z2076,Z2076⟩,⟨Z2869,Z7261,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z557 107),Z4310,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1507 93),(R Z5119 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u43 Z2250 43),Z6230,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7576 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,Z7774,(R u65 Z34 65)⟩,⟨Z969,Z4774,Z969,Z969⟩,⟨Z1772,Z5249,Z1772,Z1772⟩,⟨(R u113 Z2553 113),Z6788,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3843,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1186,Z4929,Z1186,Z1186⟩,⟨Z1981,(R (R Z5415 u124 124) u126 126),Z1981,Z1981⟩,⟨(R Z2783 u86 86),Z7036,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z366,(R Z4151 u78 78),Z366,Z366⟩,⟨Z1365,(R Z5044 u124 124),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5770,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2924 113),(R (R Z7425 u24 24) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4564,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u22 Z1539 22),(R Z5148 u78 78),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u109 Z2314 109),(R (R Z6402 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3236 u47 47),(R (R (R Z7643 u24 24) u88 88) u92 92),(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,Z7829,(R u65 Z66 65)⟩,⟨Z993,Z4828,Z993,Z993⟩,⟨(R u107 Z1830 107),Z5279,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2614 113),(R Z6843 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z269,Z3881,Z269,Z269⟩,⟨(R Z1279 u29 29),(R Z4976 u124 124),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2002,(R Z5585 u124 124),Z2002,Z2002⟩,⟨Z2819,Z7168,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z440 65),(R Z4186 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1417,(R Z5066 u78 78),Z1417,Z1417⟩,⟨Z2202,(R Z5816 u126 126),Z2202,Z2202⟩,⟨Z2992,(R Z7448 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R Z750 u47 47),Z4636,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1601 93),(R Z5166 u78 78),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u48 (R u45 Z2331 45) 48),(R (R Z6480 u24 24) u88 88),(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,⟨Z3269,(R (R Z7663 u24 24) u88 88),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4872,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1879,Z5302,Z1879,Z1879⟩,⟨Z2666,(R (R Z6934 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨Z324,(R Z4049 u78 78),Z324,Z324⟩,⟨Z1312,Z4995,Z1312,Z1312⟩,⟨Z2050,(R Z5629 u124 124),Z2050,Z2050⟩,⟨Z2840,(R (R Z7231 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z505,Z4232,Z505,Z505⟩,⟨Z1434,(R (R Z5086 u78 78) u126 126),Z1434,Z1434⟩,⟨(R u107 Z2234 107),Z6012,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3047 u124 124),(R (R Z7511 u24 24) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u48 (R u16 Z792 16) 48),(R Z4733 u78 78),(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨Z1617,(R Z5189 u78 78),Z1617,Z1617⟩,⟨(R u49 Z2490 49),Z6582,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3299,(R (R Z7682 u24 24) u88 88),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R Z7737 u92 92),(R u65 Z21 65)⟩,⟨(R Z931 u86 86),(R Z4759 u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5234,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6721 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z180,Z3769,Z180,Z180⟩,⟨Z1160,(R Z4914 u78 78),Z1160,Z1160⟩,⟨Z1959,(R Z5379 u124 124),Z1959,Z1959⟩,⟨Z2731,Z6991,Z2731,Z2731⟩⟩,⟨⟨Z349,(R Z4122 u78 78),Z349,Z349⟩,⟨Z1342,Z5029,Z1342,Z1342⟩,⟨Z2082,(R Z5707 u126 126),Z2082,Z2082⟩,⟨Z2878,Z7281,Z2878,Z2878⟩⟩,⟨⟨(R u16 Z566 16),Z4448,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1514 93),(R (R Z5124 u78 78) u124 124),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u107 Z2277 107),(R Z6310 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3171,Z7601,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,Z7781,(R u1 Z38 1)⟩,⟨Z979,Z4778,Z979,Z979⟩,⟨Z1777,(R Z5255 u124 124),Z1777,Z1777⟩,⟨(R u113 Z2557 113),Z6802,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1190,(R Z4934 u124 124),Z1190,Z1190⟩,⟨Z1985,Z5543,Z1985,Z1985⟩,⟨Z2787,(R (R Z7095 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z383,(R Z4158 u78 78),Z383,Z383⟩,⟨Z1397,(R Z5052 u126 126),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5775,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2937 113),(R (R Z7429 u24 24) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4580 u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1577,(R Z5153 u78 78),Z1577,Z1577⟩,⟨(R u109 Z2319 109),(R (R Z6452 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3246,(R (R (R Z7647 u24 24) u88 88) u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,Z7839,(R u65 Z70 65)⟩,⟨Z1003,Z4839,Z1003,Z1003⟩,⟨Z1843,Z5286,Z1843,Z1843⟩,⟨Z2628,Z6850,Z2628,Z2628⟩⟩,⟨⟨(R Z295 u78 78),Z3885,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1286 93),Z4981,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2021 u47 47),Z5594,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2823,Z7193,Z2823,Z2823⟩⟩,⟨⟨Z474,Z4198,Z474,Z474⟩,⟨Z1421,(R (R Z5071 u78 78) u126 126),Z1421,Z1421⟩,⟨Z2206,(R (R Z5860 u124 124) u126 126),Z2206,Z2206⟩,⟨(R Z2996 u124 124),Z7456,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4680,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1605,(R Z5171 u78 78),Z1605,Z1605⟩,⟨(R u45 Z2335 45),(R (R Z6490 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3273,(R (R Z7669 u24 24) u88 88),Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z139,Z3710,Z139,Z139⟩,⟨(R u93 Z1088 93),(R Z4886 u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1885,(R (R Z5310 u124 124) u126 126),Z1885,Z1885⟩,⟨(R Z2675 u124 124),(R (R Z6947 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z330,Z4054,Z330,Z330⟩,⟨Z1316,(R Z5000 u126 126),Z1316,Z1316⟩,⟨(R u48 Z2057 48),(R Z5641 u126 126),(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨Z2845,(R (R Z7235 u24 24) u88 88),Z2845,Z2845⟩⟩,⟨⟨Z509,(R Z4246 u126 126),Z509,Z509⟩,⟨(R u93 Z1494 93),(R Z5105 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2238 107),(R (R Z6056 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3067,Z7534,Z3067,Z3067⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),Z4739,(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨Z1626,Z5194,Z1626,Z1626⟩,⟨(R u113 Z2507 113),Z6592,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3315 u112 112) u124 124),(R (R Z7686 u24 24) u88 88),(R (R Z3315 u112 112) u124 124),(R (R Z3315 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R Z7746 u92 92),(R u65 Z25 65)⟩,⟨Z936,(R Z4764 u78 78),Z936,Z936⟩,⟨Z1742,Z5239,Z1742,Z1742⟩,⟨(R u49 Z2529 49),(R (R Z6736 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z185,Z3823,Z185,Z185⟩,⟨Z1164,(R (R Z4919 u78 78) u126 126),Z1164,Z1164⟩,⟨Z1967,Z5393,Z1967,Z1967⟩,⟨(R u22 Z2749 22),Z7002,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z353,(R Z4134 u78 78),Z353,Z353⟩,⟨Z1352,(R Z5034 u126 126),Z1352,Z1352⟩,⟨Z2091,(R Z5758 u124 124),Z2091,Z2091⟩,⟨(R Z2889 u88 88),(R (R Z7399 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u16 Z582 16),Z4492,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1518 93),(R Z5129 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2301 45),Z6348,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3180,Z7626,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z7787,(R u1 Z42 1)⟩,⟨Z983,Z4783,Z983,Z983⟩,⟨Z1784,Z5269,Z1784,Z1784⟩,⟨(R u49 Z2576 49),(R (R Z6820 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1195 u88 88),Z4942,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1989,(R Z5548 u124 124),Z1989,Z1989⟩,⟨Z2796,(R (R Z7113 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R Z401 u80 80),(R Z4166 u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1408 u92 92),(R Z5056 u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2177,(R Z5783 u124 124),Z2177,Z2177⟩,⟨Z2957,(R (R Z7433 u24 24) u88 88),Z2957,Z2957⟩⟩,⟨⟨(R u16 Z683 16),Z4588,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1582,(R Z5157 u78 78),Z1582,Z1582⟩,⟨(R u109 Z2323 109),(R (R Z6460 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3261,(R (R Z7652 u24 24) u88 88),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,Z7845,(R u1 Z89 1)⟩,⟨Z1018,Z4860,Z1018,Z1018⟩,⟨Z1856,Z5291,Z1856,Z1856⟩,⟨Z2648,Z6855,Z2648,Z2648⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3984,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u93 Z1293 93),Z4985,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2038,Z5610,Z2038,Z2038⟩,⟨Z2831,Z7213,Z2831,Z2831⟩⟩,⟨⟨Z483,Z4206,Z483,Z483⟩,⟨Z1426,(R Z5076 u78 78),Z1426,Z1426⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5870 u124 124),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u43 Z3005 43),Z7485,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 Z778 16),Z4692,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1609 93),(R (R Z5176 u78 78) u126 126),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u45 Z2339 45),Z6520,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3277,(R (R Z7674 u24 24) u88 88),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z164,Z3716,Z164,Z164⟩,⟨(R u22 Z1102 22),Z4900,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1889,Z5333,Z1889,Z1889⟩,⟨(R Z2679 u124 124),(R (R Z6971 u24 24) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z334,Z4070,Z334,Z334⟩,⟨Z1320,Z5014,Z1320,Z1320⟩,⟨(R u48 Z2063 48),(R Z5651 u124 124),(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨Z2857,Z7239,Z2857,Z2857⟩⟩,⟨⟨(R u43 Z531 43),Z4266,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1498 93),(R Z5109 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2242,Z6092,Z2242,Z2242⟩,⟨Z3074,(R (R (R Z7568 u24 24) u88 88) u92 92),Z3074,Z3074⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4744,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1641 16),Z5199,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2511 113),Z6638,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3326,(R Z7693 u92 92),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3496,(R Z7764 u92 92),(R u65 Z29 65)⟩,⟨Z959,Z4768,Z959,Z959⟩,⟨Z1768,(R Z5244 u124 124),Z1768,Z1768⟩,⟨(R u113 Z2549 113),Z6760,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z189,Z3829,Z189,Z189⟩,⟨(R Z1170 u24 24),Z4924,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1975,Z5402,Z1975,Z1975⟩,⟨Z2763,Z7018,Z2763,Z2763⟩⟩,⟨⟨(R u16 Z358 16),(R Z4142 u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1356 u92 92),(R Z5039 u124 124),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2099 u112 112),Z5762,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2893,(R (R Z7411 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4556,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u22 Z1534 22),(R Z5134 u78 78),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 Z2310 45),Z6385,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3211,(R (R Z7637 u24 24) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3585,Z7796,(R u65 Z62 65)⟩,⟨Z988,Z4814,Z988,Z988⟩,⟨(R u107 Z1818 107),(R Z5274 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3876,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1199 u88 88),Z4969,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1993,Z5571,Z1993,Z1993⟩,⟨Z2815,(R (R Z7117 u24 24) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4178 u78 78) u124 124),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1412,(R Z5061 u78 78),Z1412,Z1412⟩,⟨Z2197,(R Z5787 u124 124),Z2197,Z2197⟩,⟨Z2965,Z7442,Z2965,Z2965⟩⟩,⟨⟨Z724,(R Z4612 u124 124),Z724,Z724⟩,⟨Z1592,(R (R Z5162 u78 78) u124 124),Z1592,Z1592⟩,⟨(R u109 Z2327 109),(R (R Z6472 u24 24) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3265,(R (R Z7656 u24 24) u88 88),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,Z7851,(R u65 Z116 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4865 u124 124),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1869,Z5297,Z1869,Z1869⟩,⟨Z2654,Z6892,Z2654,Z2654⟩⟩,⟨⟨Z310,Z4020,Z310,Z310⟩,⟨Z1308,Z4990,Z1308,Z1308⟩,⟨Z2046,Z5616,Z2046,Z2046⟩,⟨Z2836,Z7223,Z2836,Z2836⟩⟩,⟨⟨Z495,Z4220,Z495,Z495⟩,⟨Z1430,(R Z5081 u78 78),Z1430,Z1430⟩,⟨(R u107 Z2229 107),(R (R Z5982 u24 24) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),(R (R Z7503 u24 24) u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),Z4720,(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨(R u93 Z1613 93),(R (R Z5181 u78 78) u126 126),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6552 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u48 Z3281 48),(R (R Z7678 u24 24) u88 88),(R u48 Z3281 48),(R u48 Z3281 48)⟩⟩⟩,⟨⟨⟨Z172,Z3735,Z172,Z172⟩,⟨(R u22 Z1112 22),(R Z4904 u78 78),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u109 Z1924 109),Z5339,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2712 113),(R (R Z6975 u24 24) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z341,Z4084,Z341,Z341⟩,⟨Z1324,(R Z5019 u126 126),Z1324,Z1324⟩,⟨(R u48 Z2067 48),Z5666,(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨(R Z2865 u24 24),(R Z7248 u92 92),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u107 Z548 107),Z4300,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1503 93),(R Z5114 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u43 Z2246 43),(R (R Z6186 u24 24) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3105,(R (R Z7572 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4749 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z5204,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2515 113),Z6696,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3355,Z7703,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3385,Z7732,(R u1 Z18 1)⟩,⟨Z924,(R Z4755 u78 78),Z924,Z924⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),Z5229,(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2520 113),Z6712,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z177,Z3761,Z177,Z177⟩,⟨(R (R u22 Z1121 22) u24 24),(R Z4911 u78 78),(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z1943,(R Z5360 u124 124),Z1943,Z1943⟩,⟨(R u113 Z2720 113),(R (R Z6980 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z346,(R Z4114 u126 126),Z346,Z346⟩,⟨Z1333,(R Z5026 u124 124),Z1333,Z1333⟩,⟨Z2078,(R Z5685 u126 126),Z2078,Z2078⟩,⟨Z2871,Z7263,Z2871,Z2871⟩⟩,⟨⟨(R u107 Z558 107),Z4382,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1509 93),(R Z5120 u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u43 Z2252 43),(R (R Z6302 u24 24) u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7577 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3528,Z7776,Z35⟩,⟨Z970,Z4775,Z970,Z970⟩,⟨Z1774,Z5250,Z1774,Z1774⟩,⟨(R u113 Z2554 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3848,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1187,Z4930,Z1187,Z1187⟩,⟨Z1982,(R Z5416 u124 124),Z1982,Z1982⟩,⟨(R (R Z2784 u86 86) u126 126),(R (R Z7041 u24 24) u88 88),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4152 u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1371,(R Z5045 u126 126),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5771 u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),(R (R Z7426 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4568,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1546 93),(R Z5149 u78 78),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u109 Z2315 109),(R (R Z6404 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3239,(R (R (R Z7644 u24 24) u88 88) u92 92),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,Z7831,(R u65 Z67 65)⟩,⟨Z997,Z4830,Z997,Z997⟩,⟨Z1833,(R Z5282 u124 124),Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R Z6844 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z277,Z3882,Z277,Z277⟩,⟨(R Z1280 u29 29),(R Z4977 u126 126),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨(R Z2017 u47 47),(R Z5586 u126 126),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2820,(R (R Z7190 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨Z455,(R Z4188 u78 78),Z455,Z455⟩,⟨Z1418,(R Z5067 u78 78),Z1418,Z1418⟩,⟨Z2203,(R Z5832 u124 124),Z2203,Z2203⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7449 u92 92),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z761,(R Z4640 u124 124),Z761,Z761⟩,⟨(R u93 Z1602 93),(R Z5168 u78 78),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u48 (R u45 Z2332 45) 48),(R (R Z6482 u24 24) u88 88),(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,⟨(R u48 Z3270 48),(R (R Z7665 u24 24) u88 88),(R u48 Z3270 48),(R u48 Z3270 48)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,(R Z4874 u126 126),Z1042,Z1042⟩,⟨Z1880,(R Z5307 u124 124),Z1880,Z1880⟩,⟨Z2667,Z6939,Z2667,Z2667⟩⟩,⟨⟨Z325,(R Z4050 u78 78),Z325,Z325⟩,⟨Z1313,Z4996,Z1313,Z1313⟩,⟨(R u48 Z2051 48),(R Z5630 u126 126),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2841,(R (R Z7232 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R Z506 u78 78),Z4240,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1435,(R Z5087 u78 78),Z1435,Z1435⟩,⟨(R u107 Z2235 107),Z6034,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3061,(R Z7522 u92 92),Z3061,Z3061⟩⟩,⟨⟨(R u48 (R u16 Z793 16) 48),Z4734,(R u48 (R u16 Z793 16) 48),(R u48 (R u16 Z793 16) 48)⟩,⟨Z1618,(R (R (R Z5190 u78 78) u124 124) u126 126),Z1618,Z1618⟩,⟨(R u49 Z2496 49),Z6584,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R Z7683 u24 24) u88 88),(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R (R Z3311 u112 112) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R Z7739 u92 92),(R u65 Z22 65)⟩,⟨(R Z932 u86 86),(R Z4760 u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5235,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),Z6722,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z181,Z3794,Z181,Z181⟩,⟨Z1161,(R Z4915 u78 78),Z1161,Z1161⟩,⟨Z1962,(R Z5380 u126 126),Z1962,Z1962⟩,⟨Z2734,(R Z6996 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z350,(R Z4124 u78 78),Z350,Z350⟩,⟨Z1343,Z5030,Z1343,Z1343⟩,⟨Z2085,Z5754,Z2085,Z2085⟩,⟨Z2880,Z7288,Z2880,Z2880⟩⟩,⟨⟨(R u16 Z576 16),(R Z4460 u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1515 93),(R (R Z5125 u78 78) u126 126),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6312 u92 92),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3173,Z7604,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,Z7782,(R u1 Z39 1)⟩,⟨Z980,Z4780,Z980,Z980⟩,⟨Z1780,(R Z5256 u126 126),Z1780,Z1780⟩,⟨(R u113 Z2558 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3861,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1191,(R Z4935 u126 126),Z1191,Z1191⟩,⟨Z1986,Z5544,Z1986,Z1986⟩,⟨Z2789,(R (R Z7109 u24 24) u88 88),Z2789,Z2789⟩⟩,⟨⟨Z386,(R Z4160 u78 78),Z386,Z386⟩,⟨Z1399,Z5053,Z1399,Z1399⟩,⟨Z2155,(R Z5776 u124 124),Z2155,Z2155⟩,⟨Z2942,(R (R Z7430 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4582 u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1579,(R (R Z5154 u78 78) u124 124),Z1579,Z1579⟩,⟨(R u109 Z2320 109),(R (R (R Z6454 u24 24) u88 88) u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3252,(R (R (R Z7648 u24 24) u88 88) u92 92),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,Z7841,(R u65 Z71 65)⟩,⟨Z1004,Z4841,Z1004,Z1004⟩,⟨Z1849,Z5288,Z1849,Z1849⟩,⟨Z2645,Z6851,Z2645,Z2645⟩⟩,⟨⟨(R Z296 u86 86),Z3886,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u93 Z1287 93),Z4982,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2028,(R Z5595 u124 124),Z2028,Z2028⟩,⟨Z2827,Z7198,Z2827,Z2827⟩⟩,⟨⟨Z475,Z4200,Z475,Z475⟩,⟨Z1422,(R Z5072 u78 78),Z1422,Z1422⟩,⟨(R u43 Z2212 43),(R Z5861 u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2997 u126 126),Z7459,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4684 u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,(R Z5172 u78 78),Z1606,Z1606⟩,⟨(R u45 Z2336 45),(R (R Z6492 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u48 Z3274 48),(R (R Z7671 u24 24) u88 88),(R u48 Z3274 48),(R u48 Z3274 48)⟩⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨(R Z1091 u86 86),(R Z4891 u124 124),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1886,(R Z5311 u124 124),Z1886,Z1886⟩,⟨(R Z2676 u124 124),Z6950,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z331,Z4056,Z331,Z331⟩,⟨Z1317,Z5001,Z1317,Z1317⟩,⟨(R u48 Z2058 48),(R Z5647 u124 124),(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨Z2846,(R (R Z7236 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R Z510 u78 78),(R Z4248 u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1495 93),(R Z5106 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2239 107),Z6066,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3070,Z7535,Z3070,Z3070⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4741,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1628 16),Z5195,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2508 113),Z6594,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R (R Z3316 u112 112) u124 124) u126 126),(R (R Z7687 u24 24) u88 88),(R (R (R Z3316 u112 112) u124 124) u126 126),(R (R (R Z3316 u112 112) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R Z7749 u92 92),(R u65 Z26 65)⟩,⟨Z941,(R (R Z4765 u78 78) u124 124),Z941,Z941⟩,⟨Z1754,Z5240,Z1754,Z1754⟩,⟨(R u49 Z2530 49),Z6739,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z186,Z3825,Z186,Z186⟩,⟨Z1165,(R Z4920 u78 78),Z1165,Z1165⟩,⟨Z1970,(R Z5395 u126 126),Z1970,Z1970⟩,⟨(R u22 Z2750 22),Z7004,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z354,(R Z4136 u78 78),Z354,Z354⟩,⟨Z1353,Z5035,Z1353,Z1353⟩,⟨Z2094,(R Z5759 u126 126),Z2094,Z2094⟩,⟨(R Z2890 u88 88),Z7402,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z589,(R Z4502 u124 124),Z589,Z589⟩,⟨Z1519,(R Z5130 u78 78),Z1519,Z1519⟩,⟨(R u45 Z2307 45),(R (R Z6354 u24 24) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3181,Z7629,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,Z7790,(R u1 Z43 1)⟩,⟨Z984,Z4789,Z984,Z984⟩,⟨(R u43 Z1789 43),Z5270,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),(R (R Z6822 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3873,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1196 u88 88),(R Z4949 u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1990,(R Z5549 u126 126),Z1990,Z1990⟩,⟨Z2797,(R (R Z7114 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R Z402 u88 88),(R Z4168 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1409 u92 92),(R Z5057 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2178,(R Z5784 u126 126),Z2178,Z2178⟩,⟨Z2958,(R Z7434 u92 92),Z2958,Z2958⟩⟩,⟨⟨(R u16 Z685 16),Z4592,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1589,(R Z5158 u78 78),Z1589,Z1589⟩,⟨(R u109 Z2324 109),(R (R Z6466 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3262,(R (R Z7653 u24 24) u88 88),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,Z7846,(R u1 Z91 1)⟩,⟨Z1019,Z4861,Z1019,Z1019⟩,⟨Z1858,Z5292,Z1858,Z1858⟩,⟨Z2651,Z6867,Z2651,Z2651⟩⟩,⟨⟨Z300,Z3996,Z300,Z300⟩,⟨(R u93 Z1299 93),Z4987,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,Z5611,Z2041,Z2041⟩,⟨Z2833,Z7214,Z2833,Z2833⟩⟩,⟨⟨Z485,Z4208,Z485,Z485⟩,⟨Z1427,(R Z5078 u78 78),Z1427,Z1427⟩,⟨(R u107 Z2226 107),(R Z5871 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3009 43),Z7488,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4712 u124 124),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1610 93),(R Z5177 u78 78),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 Z2360 109),Z6528,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u48 Z3278 48),(R (R Z7675 u24 24) u88 88),(R u48 Z3278 48),(R u48 Z3278 48)⟩⟩⟩,⟨⟨⟨Z165,Z3718,Z165,Z165⟩,⟨(R u22 Z1103 22),(R (R Z4901 u124 124) u126 126),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u45 Z1892 45),Z5336,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2680 u124 124),(R (R (R Z6972 u24 24) u88 88) u92 92),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z335,Z4072,Z335,Z335⟩,⟨Z1321,Z5015,Z1321,Z1321⟩,⟨(R u48 Z2064 48),(R Z5652 u126 126),(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨Z2861,Z7244,Z2861,Z2861⟩⟩,⟨⟨(R u107 Z542 107),Z4274,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1499 93),(R Z5111 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u48 (R u43 Z2243 43) 48),Z6094,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z3075,(R (R Z7569 u24 24) u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4745,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1644 16),Z5200,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2512 113),Z6646,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,(R Z7695 u92 92),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3498,(R Z7765 u92 92),(R u65 Z30 65)⟩,⟨Z960,Z4770,Z960,Z960⟩,⟨Z1769,(R Z5245 u126 126),Z1769,Z1769⟩,⟨(R u113 Z2550 113),(R (R Z6781 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z190,Z3830,Z190,Z190⟩,⟨(R Z1172 u24 24),Z4925,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1976,(R Z5412 u124 124),Z1976,Z1976⟩,⟨Z2772,Z7026,Z2772,Z2772⟩⟩,⟨⟨Z360,(R Z4144 u78 78),Z360,Z360⟩,⟨(R Z1359 u92 92),(R Z5040 u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2100 u112 112),(R Z5765 u124 124),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u49 Z2902 49),Z7422,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z613 u80 80),Z4558,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u22 Z1536 22),(R (R Z5135 u78 78) u124 124),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u45 Z2311 45),Z6386,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3232 u47 47),(R (R Z7639 u24 24) u88 88),(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3606,Z7813,(R u65 Z63 65)⟩,⟨Z989,Z4816,Z989,Z989⟩,⟨(R u107 Z1819 107),(R Z5275 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z262,Z3878,Z262,Z262⟩,⟨Z1254,Z4972,Z1254,Z1254⟩,⟨Z1994,(R Z5581 u124 124),Z1994,Z1994⟩,⟨Z2816,(R Z7136 u92 92),Z2816,Z2816⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4180 u78 78) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1414,(R Z5063 u78 78),Z1414,Z1414⟩,⟨Z2199,(R Z5788 u126 126),Z2199,Z2199⟩,⟨Z2968,Z7443,Z2968,Z2968⟩⟩,⟨⟨(R u16 Z726 16),(R Z4616 u126 126),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R Z1593 u29 29),(R (R Z5163 u78 78) u126 126),(R Z1593 u29 29),(R Z1593 u29 29)⟩,⟨(R u109 Z2328 109),(R (R Z6474 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3266,(R (R Z7657 u24 24) u88 88),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3677,Z7852,(R u65 Z117 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4866 u126 126),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1873,Z5299,Z1873,Z1873⟩,⟨Z2660,(R (R Z6905 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨Z314,Z4036,Z314,Z314⟩,⟨Z1309,Z4992,Z1309,Z1309⟩,⟨Z2047,Z5617,Z2047,Z2047⟩,⟨Z2837,(R (R Z7227 u24 24) u88 88),Z2837,Z2837⟩⟩,⟨⟨Z499,Z4224,Z499,Z499⟩,⟨Z1431,(R Z5082 u78 78),Z1431,Z1431⟩,⟨(R u107 Z2230 107),(R (R Z5984 u24 24) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3042 107),(R (R Z7506 u24 24) u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R (R Z4724 u124 124) u126 126),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨(R u93 Z1614 93),(R Z5182 u78 78),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6564 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3282,(R (R Z7679 u24 24) u88 88),Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z173,Z3756,Z173,Z173⟩,⟨(R u22 Z1113 22),(R Z4905 u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u109 Z1925 109),(R Z5349 u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2713 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z342,Z4096,Z342,Z342⟩,⟨Z1325,Z5020,Z1325,Z1325⟩,⟨Z2068,Z5668,Z2068,Z2068⟩,⟨(R Z2866 u24 24),(R Z7253 u92 92),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4302 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1504 93),(R Z5115 u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u48 (R u43 Z2247 43) 48),Z6198,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨(R u45 Z3108 45),(R (R Z7573 u24 24) u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z883,Z4750,Z883,Z883⟩,⟨(R (R Z1673 u88 88) u92 92),(R Z5205 u124 124),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u113 Z2516 113),Z6700,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3357,Z7704,Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36408 ok36408)
