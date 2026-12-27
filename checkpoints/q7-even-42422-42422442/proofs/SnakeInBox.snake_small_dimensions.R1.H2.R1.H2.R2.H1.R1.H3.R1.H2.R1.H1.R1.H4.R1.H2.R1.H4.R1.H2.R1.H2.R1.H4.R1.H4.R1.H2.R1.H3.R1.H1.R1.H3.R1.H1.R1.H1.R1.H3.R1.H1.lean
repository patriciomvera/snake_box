import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s19482 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 139650460008506) (lf 155655) (lf 155655)) (node (lf 134702859460787) (lf 9002812838871671652388) (lf 134702859460787) (lf 134702859460787)) (lf 1013431976714764448) (lf 3260741)) (node (node (lf 13892837519) (lf 14161576004) (lf 13892837519) (lf 13892837519)) (node (lf 35738356244511) (lf 16376103028) (lf 35738356244511) (lf 35738356244511)) (lf 16040960235) (lf 1245208)) (node (node (lf 2326548) (lf 882809989965054014) (lf 2326548) (lf 2326548)) (lf 647243) (lf 112434676557187076642734132) (lf 136353267253326)) (node (node (lf 128104447385737) (lf 11007164452) (lf 128104447385737) (lf 128104447385737)) (lf 2023641) (lf 139105067180221) (lf 7822230222052832739358))) (node (node (node (lf 11074084997) (lf 136354475212896) (lf 11074084997) (lf 11074084997)) (node (lf 35737953542169) (lf 101166210285606) (lf 35737953542169) (lf 35737953542169)) (lf 7852564549) (lf 3490133)) (node (node (lf 117110136283283) (lf 846770197561163784) (lf 117110136283283) (lf 117110136283283)) (lf 1441187619047669808) (lf 139104396091621) (lf 138549069316126)) (node (node (lf 105563922088088) (lf 738678309751390228) (lf 105563922088088) (lf 105563922088088)) (lf 8191291231262545068174) (lf 134705544077493) (lf 7379409281792660979736)) (node (node (lf 16040468651) (lf 801737501433020464) (lf 16040468651) (lf 16040468651)) (lf 8120901705) (lf 1148555359906676926) (lf 8264979101420431556638))) (node (node (node (lf 1122313) (lf 9150539925943575281722) (lf 1122313) (lf 1122313)) (node (lf 136902151184553) (lf 8560118009296671146032) (lf 136902151184553) (lf 136902151184553)) (lf 15638257831) (lf 3309929)) (node (node (lf 10671546503) (lf 97867273437234) (lf 10671546503) (lf 10671546503)) (lf 1613893) (lf 17114718439) (lf 1523770)) (node (node (lf 11342766215) (lf 846767999343181844) (lf 11342766215) (lf 11342766215)) (lf 132505178595529) (lf 66528306077753) (lf 102264782405656)) (node (node (lf 62126769446953) (lf 1098979474886524984) (lf 62126769446953) (lf 62126769446953)) (lf 12765696389844098957338) (lf 3490073) (lf 98967321215016))) (node (node (node (lf 13624254603) (lf 9298240000213807661152) (lf 13624254603) (lf 13624254603)) (node (lf 7010609527555859234970) (lf 129754318340146) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 136905372803301) (lf 3219847)) (node (node (lf 7969822190145161576584) (lf 801734201555959850) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 99135754527527676485877828) (lf 1085498367919390896) (lf 138550948364346)) (node (node (lf 57728185999397) (lf 104463537258516) (lf 57728185999397) (lf 57728185999397)) (lf 134704738771141) (lf 8523849851) (lf 8265042148516679974936)) (node (node (lf 31339638579237) (lf 15973220462) (lf 31339638579237) (lf 31339638579237)) (lf 138553499295956) (lf 3424565) (lf 116560312827956)))) (node (node (node (node (lf 1204357) (lf 136352327729216) (lf 1204357) (lf 1204357)) (node (lf 103916265447589) (lf 9002839860469435924516) (lf 103916265447589) (lf 103916265447589)) (lf 942183) (lf 3424585)) (node (node (lf 12013707411) (lf 720654014831771656) (lf 12013707411) (lf 12013707411)) (node (lf 12953575611) (lf 129757942218856) (lf 12953575611) (lf 12953575611)) (lf 16846282987) (lf 113259898847256)) (node (node (lf 105014166282395) (lf 13959790672) (lf 105014166282395) (lf 105014166282395)) (lf 1495254455284219972) (lf 139104664576213) (lf 136354475212896)) (node (node (lf 8560118005452542083208) (lf 828753601639153702) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 2023647) (lf 1139548161054703836) (lf 9371756724247253647390))) (node (node (node (lf 13221601413) (lf 138555109113976) (lf 13221601413) (lf 13221601413)) (node (lf 35737953443865) (lf 96768432144426) (lf 35737953443865) (lf 35737953443865)) (lf 15638241445) (lf 3318163)) (node (node (lf 117110136283269) (lf 855787292420718600) (lf 117110136283269) (lf 117110136283269)) (lf 106115691421881) (lf 138554371817700) (lf 105564391079976)) (node (node (lf 123158188531864) (lf 801728704534691860) (lf 123158188531864) (lf 123158188531864)) (lf 1712209) (lf 9298262528114529304756) (lf 9150296712871999160344)) (node (node (lf 16040583345) (lf 1044931881311469616) (lf 16040583345) (lf 16040583345)) (lf 14564368585) (lf 3187075) (lf 9371783745845017919518))) (node (node (node (lf 110512261111943) (lf 9371954898024021098554) (lf 110512261111943) (lf 110512261111943)) (node (lf 1116998273120764056) (lf 12617908272) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 66528037642313) (lf 3482023)) (node (node (lf 10330428896601853558792) (lf 127554087387240) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 117111478853765) (lf 62129856946281) (lf 1736788)) (node (node (lf 26940786663461) (lf 8707655917696434176020) (lf 26940786663461) (lf 26940786663461)) (lf 131955422773448) (lf 13872496543862660726840) (lf 116558433779736)) (node (node (lf 132504104607913) (lf 134153036365940) (lf 132504104607913) (lf 132504104607913)) (lf 1810587) (lf 3440925) (lf 123156577386536))) (node (node (node (lf 11476885643) (lf 1062965520469164052) (lf 11476885643) (lf 11476885643)) (node (lf 9224218816401005428890) (lf 12617973816) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 128108474212521) (lf 3441021)) (node (node (lf 483355) (lf 11409653802) (lf 483355) (lf 483355)) (lf 128106595147973) (lf 16443662515) (lf 123158187999296)) (node (node (lf 57728185999369) (lf 9003074038853966594068) (lf 57728185999369) (lf 57728185999369)) (lf 9002984002601856041108) (lf 16980599027) (lf 8855392002071987912728)) (node (node (lf 64324987412517) (lf 8560036937906308562980) (lf 64324987412517) (lf 64324987412517)) (lf 778271) (lf 3391803) (lf 138550545711156)))) (node (node (node (node (lf 80273610948740) (lf 138551887888456) (lf 80273610948740) (lf 80273610948740)) (node (lf 134702859460773) (lf 104464611000356) (lf 134702859460773) (lf 134702859460773)) (lf 1990885) (lf 3457357)) (node (node (lf 5704425491) (lf 747685508200841224) (lf 5704425491) (lf 5704425491)) (lf 140200686117023) (lf 15772246187) (lf 139648178307096)) (node (node (lf 8191210140627843104918) (lf 16375709812) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 182526178623556) (lf 139104933028053) (lf 138555109113976)) (node (node (lf 12550758539) (lf 792727003643379754) (lf 12550758539) (lf 12550758539)) (lf 9076798002143725928598) (lf 9335178535360133824700) (lf 116558836432926))) (node (node (node (lf 7231862348606289805445) (lf 7822320309438543102010) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11511308765289616048152) (lf 12617859114) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 16443547845) (lf 3473761)) (node (node (lf 954862087250813060) (lf 765693309909024788) (lf 954862087250813060) (lf 954862087250813060)) (lf 106115557171377) (lf 140203907735787) (lf 1474612)) (node (node (lf 98967322140804) (lf 1098966279941685268) (lf 98967322140804) (lf 98967322140804)) (lf 53331750412361) (lf 8523800679) (lf 7379454317788934766616)) (node (node (lf 12819193999) (lf 11812470832) (lf 12819193999) (lf 12819193999)) (lf 16711950553) (lf 3178761) (lf 9150539910550412492830))) (node (node (node (lf 900803497552822404) (lf 8855337980866691924032) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 34638576115739) (lf 9002839868166017318962) (lf 34638576115739) (lf 34638576115739)) (lf 108807456308923179341512744) (lf 3277173)) (node (node (lf 10330573028832560971784) (lf 765702106002047012) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1026937276696404100) (lf 62129722695729) (lf 2064508)) (node (node (lf 31339370061863) (lf 846774596413046804) (lf 31339370061863) (lf 31339370061863)) (lf 1745107) (lf 136904835801273) (lf 139648178307096)) (node (node (lf 102816485367955) (lf 13154648132) (lf 102816485367955) (lf 102816485367955)) (lf 1728667) (lf 3359007) (lf 9298023796645367906344))) (node (node (node (lf 1155210) (lf 14966620196) (lf 1155210) (lf 1155210)) (node (lf 139100906021045) (lf 8781695115361749106744) (lf 139100906021045) (lf 139100906021045)) (lf 9150666052579048063176) (lf 3359103)) (node (node (lf 12550660251) (lf 11812306992) (lf 12550660251) (lf 12550660251)) (lf 128107668906181) (lf 2007157) (lf 139650862661696)) (node (node (lf 128104447402149) (lf 765702107344224292) (lf 128104447402149) (lf 128104447402149)) (lf 974931) (lf 17114816747) (lf 9371954879332323426328)) (node (node (lf 64325255864341) (lf 6567833613938326896676) (lf 64325255864341) (lf 64325255864341)) (lf 1826975) (lf 3408193) (lf 9150539922645040398388)))) (node (node (node (node (lf 2483200005) (lf 123159530176596) (lf 2483200005) (lf 2483200005)) (node (lf 9002839869819446395028) (lf 6789194543922755797030) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7315726437) (lf 3457359)) (node (node (lf 5704687637) (lf 1044923083607834632) (lf 5704687637) (lf 5704687637)) (lf 17114325151) (lf 8389533805) (lf 109961766567966)) (node (node (lf 106113677910169) (lf 765699907113009166) (lf 106113677910169) (lf 106113677910169)) (lf 100949364644900102929432590) (lf 136905641074869) (lf 6641539518842936737816)) (node (node (lf 7315267627) (lf 882798996190953514) (lf 7315267627) (lf 7315267627)) (lf 5973385241) (lf 14093884496544902398014) (lf 139648580960286))) (node (node (node (lf 9597689991) (lf 8265069188806141919290) (lf 9597689991) (lf 9597689991)) (node (lf 101716973658265) (lf 8560090987698906873904) (lf 101716973658265) (lf 101716973658265)) (lf 7047274535) (lf 3162467)) (node (node (lf 10268893331) (lf 90170692042788) (lf 10268893331) (lf 10268893331)) (lf 869299194305118384) (lf 140203907735759) (lf 131953475846196)) (node (node (lf 125356406513796) (lf 6789140490831622602772) (lf 125356406513796) (lf 125356406513796)) (lf 7583965257) (lf 17114783987) (lf 8855247886883911794712)) (node (node (lf 1450033) (lf 1098976176351641650) (lf 1450033) (lf 1450033)) (lf 16711884953) (lf 3375385) (lf 9371954882630858309662))) (node (node (node (lf 2885804043) (lf 9150512912042392404040) (lf 2885804043) (lf 2885804043)) (node (lf 105016045559987) (lf 12617924658) (lf 105016045559987) (lf 105016045559987)) (lf 136905372803303) (lf 3449251)) (node (node (lf 6789122479188201341064) (lf 1062939681409040420) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 13490512007) (lf 13577312604388730732592) (lf 113262180548666)) (node (node (lf 31339370061861) (lf 101165002326036) (lf 31339370061861) (lf 31339370061861)) (lf 64327135043605) (lf 9187586568371679461560) (lf 8855274908481676066840)) (node (node (lf 133052988022930) (lf 1071986464424575084) (lf 133052988022930) (lf 133052988022930)) (lf 9224371956932425629850) (lf 3162407) (lf 9150666016837537234984))) (node (node (node (lf 10671480971) (lf 1062972119552196658) (lf 10671480971) (lf 10671480971)) (node (lf 138551351550138) (lf 12752224318) (lf 138551351550138) (lf 138551351550138)) (lf 9150666052579047833768) (lf 3506559)) (node (node (lf 19059130388) (lf 1062950676525318200) (lf 19059130388) (lf 19059130388)) (lf 8560262142083443769540) (lf 68727329169461) (lf 136352864600136)) (node (node (lf 97318121808009) (lf 882795697656070180) (lf 97318121808009) (lf 97318121808009)) (lf 974871) (lf 208915598884980) (lf 92369580261406)) (node (node (lf 101716973740181) (lf 96768029491236) (lf 101716973740181) (lf 101716973740181)) (lf 193520556818520) (lf 3522881) (lf 123157785346106))))) (node (node (node (node (node (lf 1161938600137375748) (lf 109964048269376) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 99517816152213) (lf 97867541135396) (lf 99517816152213) (lf 99517816152213)) (lf 1013431976714698912) (lf 3293509)) (node (node (lf 3422724115) (lf 16376291444) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956091) (lf 107764890763326) (lf 69823350956091) (lf 69823350956091)) (lf 16846266603) (lf 102264782405656)) (node (node (lf 1302559) (lf 1062953975060201534) (lf 1302559) (lf 1302559)) (lf 15772278987) (lf 139104933028083) (lf 139651802185806)) (node (node (lf 101716705222793) (lf 765703206855852070) (lf 101716705222793) (lf 101716705222793)) (lf 1777815) (lf 139104664527037) (lf 8855247890182446678046))) (node (node (node (lf 13221568645) (lf 138553498501216) (lf 13221568645) (lf 13221568645)) (node (lf 66524816023605) (lf 104464745218086) (lf 66524816023605) (lf 66524816023605)) (lf 15906709733) (lf 3539285)) (node (node (lf 99516071190661) (lf 96766150443016) (lf 99516071190661) (lf 99516071190661)) (lf 175926223028280) (lf 1135039063399416036) (lf 139648580960286)) (node (node (lf 1008911880453079192) (lf 747685509006147604) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 8781650092566125297806) (lf 9298276040563618513076) (lf 7822131139562495524888)) (node (node (lf 12819243175) (lf 828759099197292592) (lf 12819243175) (lf 12819243175)) (lf 5973286937) (lf 1148553160883421374) (lf 8855274911780210950174))) (node (node (node (lf 40134926082057) (lf 8855446063959214129210) (lf 40134926082057) (lf 40134926082057)) (node (lf 136902151184537) (lf 8707691961886615994416) (lf 136902151184537) (lf 136902151184537)) (lf 16040911047) (lf 3342697)) (node (node (lf 711652314142883974) (lf 101165808320568) (lf 711652314142883974) (lf 711652314142883974)) (lf 5704851525) (lf 17114718415) (lf 1572928)) (node (node (lf 15503532199) (lf 6494019607249497178132) (lf 15503532199) (lf 15503532199)) (lf 132506252353743) (lf 13872496543863466164312) (lf 105563317338136)) (node (node (lf 12953460905) (lf 12349341752) (lf 12953460905) (lf 12953460905)) (lf 1827037) (lf 3522841) (lf 8855247895680004816936))) (node (node (node (lf 10403045515) (lf 9372081032898448162936) (lf 10403045515) (lf 10403045515)) (node (lf 9224227824150620029098) (lf 134152364916786) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 132506789388489) (lf 3375485)) (node (node (lf 7969822190145161560200) (lf 828755799320231978) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 99135164195684672269221896) (lf 1085498367650955440) (lf 139650460008506)) (node (node (lf 31339370061833) (lf 8707908119275567382548) (lf 31339370061833) (lf 31339370061833)) (lf 9003002018649834406084) (lf 8389615675) (lf 9150485864056349065240)) (node (node (lf 31339638579221) (lf 16375873652) (lf 31339638579221) (lf 31339638579221)) (lf 794719) (lf 3506485) (lf 123157382692916)))) (node (node (node (node (lf 1138823) (lf 138551351017536) (lf 1138823) (lf 1138823)) (node (lf 103916265447573) (lf 101166076067876) (lf 103916265447573) (lf 103916265447573)) (lf 1594336947366314084) (lf 3457353)) (node (node (lf 12013756563) (lf 720657313366704136) (lf 12013756563) (lf 12013756563)) (node (lf 106115691405471) (lf 134156257230956) (lf 106115691405471) (lf 106115691405471)) (lf 16040943819) (lf 116558433779736)) (node (node (lf 105014166282391) (lf 15570403432) (lf 105014166282391) (lf 105014166282391)) (lf 182524299526212) (lf 139104664576181) (lf 136355548954736)) (node (node (lf 8560118009301034123400) (lf 1062940782262845478) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 2023623) (lf 1139548161054703804) (lf 102265185058846))) (node (node (node (lf 11074183301) (lf 139654620758136) (lf 11074183301) (lf 11074183301)) (node (lf 66524816023593) (lf 8707664936990316838954) (lf 66524816023593) (lf 66524816023593)) (lf 16443613413) (lf 3375457)) (node (node (lf 810731505810817156) (lf 104462731952136) (lf 810731505810817156) (lf 810731505810817156)) (lf 106115691421873) (lf 138554573168868) (lf 116559507521576)) (node (node (lf 1351717) (lf 828750302298963988) (lf 1351717) (lf 1351717)) (lf 5436465225) (lf 9298276040562678857908) (lf 9297870665461944008728)) (node (node (lf 16040468623) (lf 1062946279820984368) (lf 16040468623) (lf 16040468623)) (lf 16711885013) (lf 3318163) (lf 9150485867354883948574))) (node (node (node (lf 92919001325701) (lf 9298276008120105762874) (lf 92919001325701) (lf 92919001325701)) (node (lf 1116994424494424216) (lf 104465416306736) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 66528037642281) (lf 3506545)) (node (node (lf 10330573011789929414664) (lf 129753110642796) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 125358554284229) (lf 62129856946257) (lf 1835104)) (node (node (lf 31338833174565) (lf 8781442893991406600212) (lf 31338833174565) (lf 31338833174565)) (lf 131956429430990) (lf 13872496542763149099064) (lf 123155503644696)) (node (node (lf 1466419) (lf 1540256) (lf 1466419) (lf 1466419)) (lf 2056415) (lf 3473693) (lf 136350717116456))) (node (node (node (lf 13624500363) (lf 1062972117538930708) (lf 13624500363) (lf 13624500363)) (node (lf 9224227823600260169882) (lf 104465953177656) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 136905372803273) (lf 3473789)) (node (node (lf 3959676955) (lf 801737500090843184) (lf 3959676955) (lf 3959676955)) (lf 128107132035271) (lf 16577880243) (lf 131954281152576)) (node (node (lf 97318121824421) (lf 129752305074196) (lf 97318121824421) (lf 97318121824421)) (lf 9003002017000365523092) (lf 16980599019) (lf 9150539907251877609496)) (node (node (lf 64324987412501) (lf 91270471270436) (lf 64324987412501) (lf 64324987412501)) (lf 1843423) (lf 3506491) (lf 139650057355316)))) (node (node (node (node (lf 1089541) (lf 139651399532616) (lf 1089541) (lf 1089541)) (node (lf 134702859460757) (lf 114360215797796) (lf 134702859460757) (lf 134702859460757)) (lf 1925351) (lf 3490125)) (node (node (lf 3556974613) (lf 765699906710355976) (lf 3556974613) (lf 3556974613)) (lf 12819325087) (lf 9224444023324234301610) (lf 1294366)) (node (node (lf 8191210140627843104910) (lf 720657313769357326) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 100949364644900102929465414) (lf 139104933028021) (lf 139654620758136)) (node (node (lf 15772115115) (lf 801734202898137130) (lf 15772115115) (lf 15772115115)) (lf 6510288981) (lf 1139544861982818492) (lf 123155906297886))) (node (node (node (lf 1006706695) (lf 8265042167208377647162) (lf 1006706695) (lf 1006706695)) (node (lf 106115288703145) (lf 104465013653546) (lf 106115288703145) (lf 106115288703145)) (lf 16443547813) (lf 3490145)) (node (node (lf 1237015) (lf 792714907673296916) (lf 1237015) (lf 1237015)) (lf 106115557171361) (lf 16175194347) (lf 102266661453876)) (node (node (lf 125356406538405) (lf 10738630676) (lf 125356406538405) (lf 125356406538405)) (lf 62127843434569) (lf 16712130803) (lf 98966247473176)) (node (node (lf 16040419471) (lf 828760198708920370) (lf 16040419471) (lf 16040419471)) (lf 15101272217) (lf 3293449) (lf 9298113863140357341214))) (node (node (node (lf 900812293645844612) (lf 8855365002464456196160) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11585104751532957909018) (lf 101167015591986) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 108807751456828358694338600) (lf 3309941)) (node (node (lf 88520954929301) (lf 792723703766319140) (lf 88520954929301) (lf 88520954929301)) (lf 125358554259588) (lf 62129454063665) (lf 2080894)) (node (node (lf 57727649128487) (lf 9002812830075578630164) (lf 57727649128487) (lf 57727649128487)) (lf 1990867) (lf 1121531563521933528) (lf 7379535382582227583000)) (node (node (lf 133603213615283) (lf 13959954512) (lf 133603213615283) (lf 133603213615283)) (lf 2056395) (lf 3408159) (lf 8855392010868080934952))) (node (node (node (lf 9463480452) (lf 1004400585250062384) (lf 9463480452) (lf 9463480452)) (node (lf 139101174472885) (lf 8781713129760258621496) (lf 139101174472885) (lf 139101174472885)) (lf 9150666052579048063144) (lf 3383707)) (node (node (lf 12550627475) (lf 1062947377990434866) (lf 12550627475) (lf 12550627475)) (lf 128106595131529) (lf 68727597867093) (lf 113263120072776)) (node (node (lf 97318121824393) (lf 792723705108496420) (lf 97318121824393) (lf 97318121824393)) (lf 778263) (lf 17114816699) (lf 9150666008041444212760)) (node (node (lf 64324987297813) (lf 6789194542823244169252) (lf 64324987297813) (lf 64324987297813)) (lf 1843297) (lf 3440961) (lf 105565599039546)))) (node (node (node (node (lf 4630683653) (lf 136353669906516) (lf 4630683653) (lf 4630683653)) (node (lf 9002857885867424645268) (lf 8560081975002093977638) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7852597349) (lf 3391829)) (node (node (lf 83418980840614172431630340) (lf 1098966279136378888) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1144019871287689374) (lf 925805) (lf 113260301500446)) (node (node (lf 123705863954585) (lf 792721504877281294) (lf 123705863954585) (lf 123705863954585)) (lf 131405532717199) (lf 139104664461525) (lf 86871619387416)) (node (node (lf 7315218469) (lf 1044928582776586282) (lf 7315218469) (lf 7315218469)) (lf 6510288969) (lf 14093884496544365527102) (lf 7084387480700872769566))) (node (node (node (lf 10134560903) (lf 8855364999165921312826) (lf 10134560903) (lf 10134560903)) (node (lf 136901614280873) (lf 8707664940288851722288) (lf 136901614280873) (lf 136901614280873)) (lf 16040927463) (lf 3195235)) (node (node (lf 10671562903) (lf 91270203670566) (lf 10671562903) (lf 10671562903)) (lf 869299194305118368) (lf 17114734831) (lf 136351522422836)) (node (node (lf 1324114368224616454) (lf 846766899831537684) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 7584096337) (lf 17114783975) (lf 9150395792063801491480)) (node (node (lf 4362477609) (lf 11946688562) (lf 4362477609) (lf 4362477609)) (lf 1007691) (lf 3408153) (lf 9150666011339979096094))) (node (node (node (lf 9597722763) (lf 9298276015816687157320) (lf 9597722763) (lf 9597722763)) (node (lf 103916399648939) (lf 8707908135768241799218) (lf 103916399648939) (lf 103916399648939)) (lf 136904835915977) (lf 3473785)) (node (node (lf 7969714099905612644488) (lf 11007000612) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1035941177416278150) (lf 132507192107241) (lf 123157785346106)) (node (node (lf 26940786647049) (lf 1044938477575929876) (lf 26940786647049) (lf 26940786647049)) (lf 12544308436063486623812) (lf 1121531562716496056) (lf 9150422813661565763608)) (node (node (lf 1089973376486105234) (lf 1099008062188847212) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 15101305045) (lf 3326247) (lf 9298239969427482083368))) (node (node (node (lf 13892706443) (lf 14161428530) (lf 13892706443) (lf 13892706443)) (node (lf 138551150198964) (lf 13154877508) (lf 138551150198964) (lf 138551150198964)) (lf 9150666052578913616040) (lf 3539327)) (node (node (lf 19059130388) (lf 12349177912) (lf 19059130388) (lf 19059130388)) (lf 8560262138234951729288) (lf 112434676557187077582389300) (lf 138551887888456)) (node (node (lf 128104984289445) (lf 1062939682751217700) (lf 128104984289445) (lf 128104984289445)) (lf 1777875) (lf 208915598884972) (lf 6862945487022662680606)) (node (node (lf 134702591025331) (lf 6789203550022498926628) (lf 134702591025331) (lf 134702591025331)) (lf 193520556818512) (lf 3547567) (lf 131953878499386))))) (node (node (node (node (node (lf 1106053) (lf 113262583201856) (lf 1106053) (lf 1106053)) (node (lf 134702322573477) (lf 846777896021721124) (lf 134702322573477) (lf 134702322573477)) (lf 1013431976446263456) (lf 3342661)) (node (node (lf 10134659219) (lf 87970326577160) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956063) (lf 129755123646526) (lf 69823350956063) (lf 69823350956063)) (lf 15906726091) (lf 105563317338136)) (node (node (lf 10551960965571011592206) (lf 12751831102) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 13893197963) (lf 136905641320661) (lf 136353669906516)) (node (node (lf 6789194545579406164104) (lf 792724804620124198) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 2023635) (lf 139104664395965) (lf 9150395795362336374814))) (node (node (node (lf 10000375941) (lf 139653010145376) (lf 10000375941) (lf 10000375941)) (node (lf 66524279119913) (lf 6567833617236861780010) (lf 66524279119913) (lf 66524279119913)) (lf 16443580645) (lf 3359067)) (node (node (lf 117108257235077) (lf 846774595607740424) (lf 117108257235077) (lf 117108257235077)) (lf 175926223028272) (lf 131957302051044) (lf 98967321215016)) (node (node (lf 123158188531870) (lf 765699907515662356) (lf 123158188531870) (lf 123158188531870)) (lf 8781650092566125265038) (lf 9298276040563618382004) (lf 8264852997332330070040)) (node (node (lf 11879637135) (lf 103365905481776) (lf 11879637135) (lf 11879637135)) (lf 8120901657) (lf 9408965512754617893054) (lf 9150422816960100646942))) (node (node (node (lf 79791760605869319544422404) (lf 9150593969139103825978) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 136901614182553) (lf 8781478938181588418608) (lf 136901614182553) (lf 136901614182553)) (lf 9076870068535266164902) (lf 3285391)) (node (node (lf 1253401) (lf 12617777292) (lf 1253401) (lf 1253401)) (lf 11953940565910847266820) (lf 9372026984762366017742) (lf 1638472)) (node (node (lf 126455112851590) (lf 8707628896098669903892) (lf 126455112851590) (lf 126455112851590)) (lf 132506252353737) (lf 13872496543863466164280) (lf 109961363914776)) (node (node (lf 16174686377) (lf 104466222415934) (lf 16174686377) (lf 16174686377)) (lf 1810635) (lf 3375389) (lf 102265856147496))) (node (node (node (lf 11476787339) (lf 116008409989140) (lf 11476787339) (lf 11476787339)) (node (lf 9224227824150620029082) (lf 1062952878501363768) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 136904835899593) (lf 3391869)) (node (node (lf 1269787) (lf 103365502664746) (lf 1269787) (lf 1269787)) (lf 99135754527523827993837576) (lf 1085497268139327664) (lf 109964048269376)) (node (node (lf 57728186064937) (lf 8781695095570539806740) (lf 57728186064937) (lf 57728186064937)) (lf 8117540287063797563540) (lf 8523833403) (lf 9150512885654113337368)) (node (node (lf 64325255864371) (lf 6494001601647080685604) (lf 64325255864371) (lf 64325255864371)) (lf 778319) (lf 3178809) (lf 131953475846196)))) (node (node (node (node (lf 1204359) (lf 139650862661696) (lf 1204359) (lf 1204359)) (node (lf 134702859493557) (lf 1098981674178215972) (lf 134702859493557) (lf 134702859493557)) (lf 1892581) (lf 3375437)) (node (node (lf 7748434236364146507923) (lf 846758102933078024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953575583) (lf 16040943787) (lf 136349643374616)) (node (node (lf 87421577519247) (lf 1099008060846669932) (lf 87421577519247) (lf 87421577519247)) (lf 182526178623562) (lf 134706483601589) (lf 138554572243056)) (node (node (lf 8560118009301034107016) (lf 1098969579281874982) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1630359) (lf 1139548161054572732) (lf 105563719991326))) (node (node (node (lf 13221666949) (lf 139654889193596) (lf 13221666949) (lf 13221666949)) (node (lf 66524816023577) (lf 846777896424374314) (lf 66524816023577) (lf 66524816023577)) (lf 15906676933) (lf 3408225)) (node (node (lf 954862087250813074) (lf 87970863480852) (lf 954862087250813074) (lf 954862087250813074)) (lf 106115691421857) (lf 1957999) (lf 131952670539816)) (node (node (lf 3557105701) (lf 1044923084413141012) (lf 3557105701) (lf 3557105701)) (lf 6510223439) (lf 2023543) (lf 6641584554839210524696)) (node (node (lf 11476983951) (lf 1071953479075741744) (lf 11476983951) (lf 11476983951)) (lf 14564368537) (lf 3326211) (lf 9298059819944828796958))) (node (node (node (lf 110511187370117) (lf 7600959383852160712768) (lf 110511187370117) (lf 110511187370117)) (node (lf 1531963) (lf 134152230699056) (lf 1531963) (lf 1531963)) (lf 66527500509225) (lf 3178869)) (node (node (lf 10330573028832560988180) (lf 134151157153908) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 116561655931012) (lf 62129856946225) (lf 1966192)) (node (node (lf 22542605918217) (lf 96766955749396) (lf 22542605918217) (lf 22542605918217)) (lf 131956429430984) (lf 136905775456441) (lf 136349643374616)) (node (node (lf 1378133375302656018) (lf 1098982773421408318) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 1826971) (lf 3490077) (lf 138549740404776))) (node (node (node (lf 9463480452) (lf 14161182740) (lf 9463480452) (lf 9463480452)) (node (lf 106115557187765) (lf 114361557975096) (lf 106115557187765) (lf 106115557187765)) (lf 136905372803241) (lf 3506557)) (node (node (lf 10671579283) (lf 828759097855115312) (lf 10671579283) (lf 10671579283)) (lf 128107132035269) (lf 16846315699) (lf 136352327729216)) (node (node (lf 101716168335525) (lf 134150351650836) (lf 101716168335525) (lf 101716168335525)) (lf 974937) (lf 16980598971) (lf 9298113859841822457880)) (node (node (lf 31339638464533) (lf 6567806592340562624548) (lf 31339638464533) (lf 31339638464533)) (lf 1827023) (lf 3350935) (lf 9150422829054728552500)))) (node (node (node (node (lf 1409359877) (lf 123159127523406) (lf 1409359877) (lf 1409359877)) (node (lf 134702322458773) (lf 129753378816036) (lf 134702322458773) (lf 134702322458773)) (lf 1990891) (lf 3359055)) (node (node (lf 5704458261) (lf 792721504474628104) (lf 5704458261) (lf 5704458261)) (lf 17114325179) (lf 1941613) (lf 102265185058846)) (node (node (lf 8191210140627843072142) (lf 738678309348737038) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 100948774286038799349235726) (lf 136905641205973) (lf 139654889193596)) (node (node (lf 128655344099466) (lf 828755800662409258) (lf 128655344099466) (lf 128655344099466)) (lf 5973385289) (lf 2089087) (lf 136350046027806))) (node (node (node (lf 2617319431) (lf 8855337977568157040698) (lf 2617319431) (lf 2617319431)) (node (lf 106115288703129) (lf 129753781469226) (lf 106115288703129) (lf 106115288703129)) (lf 15369543845) (lf 3514795)) (node (node (lf 2080579607) (lf 1062930885316018196) (lf 2080579607) (lf 2080579607)) (lf 106115557105825) (lf 140203907735783) (lf 109963242962996)) (node (node (lf 125355601207428) (lf 6272631656766815633428) (lf 125355601207428) (lf 125355601207428)) (lf 62128917192783) (lf 17114800375) (lf 7379508360984463310872)) (node (node (lf 16040386703) (lf 103366039699506) (lf 16040386703) (lf 16040386703)) (lf 16711885001) (lf 3326217) (lf 8855446048566051340318))) (node (node (node (lf 900812294652502150) (lf 9298086860234290741312) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11585104751532957843482) (lf 1062952878098710578) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 108807751488355205487591464) (lf 3408249)) (node (node (lf 101715631349911) (lf 828752500785348644) (lf 101715631349911) (lf 101715631349911)) (lf 5302198343) (lf 13577312605488510795824) (lf 105565599039546)) (node (node (lf 57728185999399) (lf 97866467393556) (lf 57728185999399) (lf 57728185999399)) (lf 1728659) (lf 1121531563521933496) (lf 7822257240352062128152)) (node (node (lf 102266662445202) (lf 1062977066146562152) (lf 102266662445202) (lf 102266662445202)) (lf 1663131) (lf 3490079) (lf 8855446054063609479208))) (node (node (node (lf 1155204) (lf 1004403883784994864) (lf 1155204) (lf 1155204)) (node (lf 105565801365684) (lf 129754720993336) (lf 105565801365684) (lf 105565801365684)) (lf 8855486620552901755048) (lf 3408255)) (node (node (lf 12550627467) (lf 11946524722) (lf 12550627467) (lf 12550627467)) (lf 128107668971721) (lf 68727597867061) (lf 116561655005256)) (node (node (lf 128104447402121) (lf 103365100175396) (lf 128104447402121) (lf 128104447402121)) (lf 974919) (lf 2072701) (lf 9298239960631389061144)) (node (node (lf 11363716797751741415444) (lf 8560081973902582349860) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 1585320401457315920) (lf 3473729) (lf 113262180548666)))) (node (node (node (node (lf 9463472261) (lf 138552693194836) (lf 9463472261) (lf 9463472261)) (node (lf 1515577) (lf 96768163708966) (lf 1515577) (lf 1515577)) (lf 7852630117) (lf 3424597)) (node (node (lf 99516071190675) (lf 10738532360) (lf 99516071190675) (lf 99516071190675)) (lf 1581121) (lf 1024109) (lf 131951999451166)) (node (node (lf 123708011454623) (lf 828750301896310798) (lf 123708011454623) (lf 123708011454623)) (lf 131405532684431) (lf 139104664461493) (lf 6862900447727854010392)) (node (node (lf 7315267621) (lf 1098971778305130538) (lf 7315267621) (lf 7315267621)) (lf 8120967257) (lf 1148555360443678942) (lf 7379535385880762466334))) (node (node (node (lf 11208302727) (lf 8265096210403906191418) (lf 11208302727) (lf 11208302727)) (node (lf 136901614280857) (lf 8781451916583824146480) (lf 136901614280857) (lf 136901614280857)) (lf 16577798375) (lf 3178857)) (node (node (lf 10268893319) (lf 93469226926122) (lf 10268893319) (lf 10268893319)) (lf 869299194036617376) (lf 16175194319) (lf 138550545711156)) (node (node (lf 1324114368224616454) (lf 9002749779680795328532) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 62128917192777) (lf 1144050661371822310) (lf 9297969744653746339864)) (node (node (lf 7583703081) (lf 103366442352696) (lf 7583703081) (lf 7583703081)) (lf 614427) (lf 3424537) (lf 9298239963929923944478))) (node (node (node (lf 10403029131) (lf 9298167932724164952142) (lf 10403029131) (lf 10403029131)) (node (lf 103916399648923) (lf 8781695112063214223410) (lf 103916399648923) (lf 103916399648923)) (lf 136904835915945) (lf 3506553)) (node (node (lf 7969822190145161576596) (lf 11141218342) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1646665) (lf 132507057660081) (lf 131953878499386)) (node (node (lf 57727649128485) (lf 1098981673104474132) (lf 57727649128485) (lf 57727649128485)) (lf 12544182333624451366932) (lf 1121530463204868280) (lf 9297996766251510611992)) (node (node (lf 133053390676114) (lf 15839002732) (lf 133053390676114) (lf 133053390676114)) (lf 16980386013) (lf 3162419) (lf 102266661453876))) (node (node (node (lf 10671480967) (lf 14966734898) (lf 10671480967) (lf 10671480967)) (node (lf 138551351550132) (lf 15570796648) (lf 138551351550132) (lf 138551351550132)) (lf 7315742763) (lf 86871619387416)) (node (node (lf 2326554) (lf 129754989690988) (lf 2326554) (lf 2326554)) (lf 8560262142083443769480) (lf 112434528969722038816768052) (lf 139651399532616)) (node (node (lf 101716168319113) (lf 1071946882005975076) (lf 101716168319113) (lf 101716168319113)) (lf 1827033) (lf 208915598835820) (lf 98966650126366)) (node (node (lf 103915996995749) (lf 846774597486788644) (lf 103915996995749) (lf 103915996995749)) (lf 123709622460577) (lf 3178821) (lf 136351925076026))))) (node (node (node (node (node (lf 1138821) (lf 123158187999296) (lf 1138821) (lf 1138821)) (node (lf 134702322573461) (lf 8560118002699601379364) (lf 134702322573461) (lf 134702322573461)) (lf 843877) (lf 3408201)) (node (node (lf 10403094675) (lf 9396355080) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705567) (lf 134153170223166) (lf 69823216705567) (lf 69823216705567)) (lf 15906726059) (lf 109961363914776)) (node (node (lf 10551960982613777399830) (lf 13154484292) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 128656686538890) (lf 136905641320629) (lf 138552693194836)) (node (node (lf 8560118009301034123428) (lf 801732003874881574) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1728663) (lf 139104127525053) (lf 9297969747952281223198))) (node (node (node (lf 11074117765) (lf 139654083887216) (lf 11074117765) (lf 11074117765)) (node (lf 66524279119897) (lf 6789194546121779052586) (lf 66524279119897) (lf 66524279119897)) (lf 15638241477) (lf 3490139)) (node (node (lf 117110136316053) (lf 101164197019656) (lf 117110136316053) (lf 117110136316053)) (lf 175926222979120) (lf 138554573168874) (lf 1376296)) (node (node (lf 1008911880453079192) (lf 792721505279934484) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 8781650092016033906830) (lf 9150688575524852891828) (lf 8855148807692109463576)) (node (node (lf 16040468647) (lf 882802294725836848) (lf 16040468647) (lf 16040468647)) (lf 15101272277) (lf 3162371) (lf 9297996769550045495326))) (node (node (node (lf 110511187370119) (lf 9298167921729048674362) (lf 110511187370119) (lf 110511187370119)) (node (lf 864792845361676440) (lf 101166881374256) (lf 864792845361676440) (lf 864792845361676440)) (lf 1908841) (lf 3457393)) (node (node (lf 31337759285257) (lf 107762878087236) (lf 31337759285257) (lf 31337759285257)) (lf 125908377215173) (lf 1974385) (lf 1687630)) (node (node (lf 1384489) (lf 8560081965106489327636) (lf 1384489) (lf 1384489)) (lf 123159329751240) (lf 13872496543863466033208) (lf 113259898847256)) (node (node (lf 16174817457) (lf 107764757299268) (lf 16174817457) (lf 16174817457)) (lf 2056413) (lf 3391773) (lf 116559507521576))) (node (node (node (lf 13624270987) (lf 1728652) (lf 13624270987) (lf 13624270987)) (node (lf 9224227824150619963546) (lf 1098981675520393272) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 136904835899561) (lf 3416479)) (node (node (lf 253979) (lf 1062942979943923754) (lf 253979) (lf 253979)) (lf 99135754527527676485861384) (lf 7852679219) (lf 113262583201856)) (node (node (lf 57727649128457) (lf 8781713109969049321492) (lf 57727649128457) (lf 57727649128457)) (lf 9003002018649834406036) (lf 17114833147) (lf 8265096191712208519192)) (node (node (lf 29140480991253) (lf 6789149506826970382372) (lf 29140480991253) (lf 29140480991253)) (lf 1040479) (lf 3359035) (lf 136351522422836)))) (node (node (node (node (lf 1204363) (lf 123158724870216) (lf 1204363) (lf 1204363)) (node (lf 103915996881045) (lf 12617809956) (lf 103915996881045) (lf 103915996881045)) (lf 1925349) (lf 3391821)) (node (node (lf 1220629) (lf 738678308946083848) (lf 1220629) (lf 1220629)) (lf 17114341567) (lf 16846250155) (lf 138548666662936)) (node (node (lf 8191075032088930599054) (lf 15838838892) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 182526178574404) (lf 139104933028069) (lf 139654083887216)) (node (node (lf 1400875) (lf 11141382182) (lf 1400875) (lf 1400875)) (lf 2023575) (lf 1139548160517701820) (lf 109961766567966))) (node (node (node (lf 13221798021) (lf 7600959380553625829434) (lf 13221798021) (lf 13221798021)) (node (lf 66524279021593) (lf 101166478721066) (lf 66524279021593) (lf 66524279021593)) (lf 15906676901) (lf 3440993)) (node (node (lf 954862087049461892) (lf 738671712144752660) (lf 954862087049461892) (lf 954862087049461892)) (lf 106115691389089) (lf 69826572574799) (lf 138549740404776)) (node (node (lf 99517145063557) (lf 1062937482922655764) (lf 99517145063557) (lf 99517145063557)) (lf 7583965263) (lf 8523817079) (lf 92369177608216)) (node (node (lf 16040419495) (lf 1098975076840013872) (lf 16040419495) (lf 16040419495)) (lf 15101272265) (lf 3547567) (lf 9150512888952648220702))) (node (node (node (lf 110512261243017) (lf 7822320312737077985344) (lf 110512261243017) (lf 110512261243017)) (node (lf 34638576115755) (lf 846777896961245234) (lf 34638576115755) (lf 34638576115755)) (lf 108807751488355205487820872) (lf 3195253)) (node (node (lf 10330573028832560988168) (lf 1310860) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 125357748953220) (lf 62129856913457) (lf 2031736)) (node (node (lf 57727112241189) (lf 6789203541226405904404) (lf 57727112241189) (lf 57727112241189)) (lf 696403) (lf 136905641238713) (lf 138548666662936)) (node (node (lf 1378164161628233746) (lf 12751994942) (lf 1378164161628233746) (lf 1378164161628233746)) (lf 2056403) (lf 3522845) (lf 139649252048936))) (node (node (node (lf 9463480452) (lf 14161313828) (lf 9463480452) (lf 9463480452)) (node (lf 139101174472891) (lf 8707908139066776682552) (lf 139101174472891) (lf 139101174472891)) (lf 136904835670185) (lf 3539325)) (node (node (lf 10671579275) (lf 1062946278478807088) (lf 10671579275) (lf 10671579275)) (lf 114912455598217) (lf 9224480056519836713138) (lf 138551351017536)) (node (node (lf 92919941079177) (lf 747687708834709540) (lf 92919941079177) (lf 92919941079177)) (lf 729111) (lf 17114816755) (lf 9298167903037351002136)) (node (node (lf 64325255864357) (lf 93469494558756) (lf 64325255864357) (lf 64325255864357)) (lf 2089183) (lf 3375425) (lf 9371783757939645825076)))) (node (node (node (node (lf 4630585349) (lf 139651802185806) (lf 4630585349) (lf 4630585349)) (node (lf 6936804533563976614036) (lf 134151425392676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 133056612319460) (lf 3408207)) (node (node (lf 46732801155093) (lf 828750301493657608) (lf 46732801155093) (lf 46732801155093)) (lf 140200551866527) (lf 8389533805) (lf 105563719991326)) (node (node (lf 8191210140077751713934) (lf 747685508603494414) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 100949364644900102929465358) (lf 136905641205941) (lf 6198817661073102192664)) (node (node (lf 3288686629) (lf 103365502828586) (lf 3288686629) (lf 3288686629)) (lf 8120901717) (lf 14093884496544902529118) (lf 138549069316126))) (node (node (node (lf 2617368583) (lf 9150485882748046737466) (lf 2617368583) (lf 2617368583)) (node (lf 136902151184565) (lf 134151828045866) (lf 136902151184565) (lf 136902151184565)) (lf 7449944167) (lf 3539297)) (node (node (lf 2080563219) (lf 9933258772) (lf 2080563219) (lf 2080563219)) (lf 106115288670369) (lf 16175194343) (lf 113261777895476)) (node (node (lf 1026919682362613892) (lf 6567779561946705330196) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 6510223433) (lf 16712130791) (lf 7600869289869380583448)) (node (node (lf 1071961176731336846) (lf 855781796473192498) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 14564270233) (lf 3293461) (lf 9298167906335885885470))) (node (node (node (lf 900812294652502148) (lf 9298239982621621616704) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11585104749883086422042) (lf 1098981675117740082) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 108807751488355205353373736) (lf 3424633)) (node (node (lf 101715631349909) (lf 103365100011556) (lf 101715631349909) (lf 101715631349909)) (lf 13893181639) (lf 13577312605488242360368) (lf 109963645616186)) (node (node (lf 57727112241161) (lf 9002839851673342902292) (lf 57727112241161) (lf 57727112241161)) (lf 1744981) (lf 1121531563521802424) (lf 8264979098121896673304)) (node (node (lf 133053390684339) (lf 1071984265401319528) (lf 133053390684339) (lf 133053390684339)) (lf 2056347) (lf 3522847) (lf 9298167911833444024360))) (node (node (node (lf 1171471) (lf 1062965522482430002) (lf 1171471) (lf 1171471)) (node (lf 1135012671898730676) (lf 134152767569976) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 9150634525732254580904) (lf 3473791)) (node (node (lf 837756402512576650) (lf 103366442188856) (lf 837756402512576650) (lf 837756402512576650)) (lf 128107132035209) (lf 66528305913909) (lf 131954818023496)) (node (node (lf 101716705222821) (lf 855774099891798052) (lf 101716705222821) (lf 101716705222821)) (lf 581655) (lf 1711436586065756268) (lf 9298275989428408090648)) (node (node (lf 103916265447603) (lf 8707655926492527198244) (lf 103916265447603) (lf 103916265447603)) (lf 1585320401457315920) (lf 3506497) (lf 116560715481146)))) (node (node (node (node (lf 10000343173) (lf 139652204838996) (lf 10000343173) (lf 10000343173)) (node (lf 35737953542185) (lf 8560118003799113007142) (lf 35737953542185) (lf 35737953542185)) (lf 7315693637) (lf 3473749)) (node (node (lf 117108257235091) (lf 90169080578056) (lf 117108257235091) (lf 117108257235091)) (lf 35738356228145) (lf 139104396091627) (lf 136350046027806)) (node (node (lf 123708011454617) (lf 1098966279539032078) (lf 123708011454617) (lf 123708011454617)) (lf 8781650092566125297862) (lf 139104664330421) (lf 7084261376612771282968)) (node (node (lf 11879669903) (lf 11409817642) (lf 11879669903) (lf 11879669903)) (lf 6510288921) (lf 1148555360443547838) (lf 7822257243650597011486))) (node (node (node (lf 13355835527) (lf 8855392020763685584954) (lf 13355835527) (lf 13355835527)) (node (lf 106115288604825) (lf 97868346441776) (lf 106115288604825) (lf 106115288604825)) (lf 15638257863) (lf 3211625)) (node (node (lf 10671546515) (lf 96767761809456) (lf 10671546515) (lf 10671546515)) (lf 869298094524989600) (lf 17114718443) (lf 139650057355316)) (node (node (lf 161635054706694) (lf 90169885884436) (lf 161635054706694) (lf 161635054706694)) (lf 123709085573321) (lf 2039929) (lf 9371756720948718764056)) (node (node (lf 7583834161) (lf 855785095008075832) (lf 7583834161) (lf 7583834161)) (lf 1007643) (lf 3473689) (lf 9298275992726942973982))) (node (node (node (lf 11476770955) (lf 8855446078252865290324) (lf 11476770955) (lf 11476770955)) (node (lf 103916399583387) (lf 8781713126461723738162) (lf 103916399583387) (lf 103916399583387)) (lf 128108608430249) (lf 3187075)) (node (node (lf 7969822186296669536392) (lf 792727002301202474) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 57729259970569) (lf 1085498367919587504) (lf 136351925076026)) (node (node (lf 31338833158153) (lf 12617678868) (lf 31338833158153) (lf 31338833158153)) (lf 12544308436063486623764) (lf 2056315) (lf 7822284261949826400280)) (node (node (lf 1482805) (lf 1099009161700474990) (lf 1482805) (lf 1482805)) (lf 16980353237) (lf 3309875) (lf 113261777895476))) (node (node (node (lf 13892706439) (lf 1062972119954849848) (lf 13892706439) (lf 13892706439)) (node (lf 1564735) (lf 1099008064067895404) (lf 1564735) (lf 1564735)) (lf 7181262891) (lf 98966247473176)) (node (node (lf 19059130388) (lf 1540236) (lf 19059130388) (lf 19059130388)) (lf 1663051) (lf 112434676543674628493180980) (lf 131955220676686)) (node (node (lf 128105521160357) (lf 1098968479770247204) (lf 128105521160357) (lf 128105521160357)) (lf 1777863) (lf 139105067245757) (lf 7379508364282998194206)) (node (node (lf 103915996995733) (lf 8707664933691781955620) (lf 103915996995733) (lf 103915996995733)) (lf 1013431976714764496) (lf 3195205) (lf 138550948364346))))))
set_option maxRecDepth 524288 in
private def p19482 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f225e8c3bf01f52f3e0f580fa979b03342de85f296db0d445b64bcb869e0e5c04c84f706bd2c861f18b7d16422a5a5e4c4bb0b41191e3248646978f0e0c1c78556978b14dc22c855297870e442a9846b05b52f061f785350b3d2db62888b6c96ff0e645bf4b7986a20f7c5bc4bbf893e2d9a319c6330c6a17dc1534bbd812a03ea572c3e915c92eee1a88b7897732b7c2a38ba5974a1992571c281016a0a8c5718b0e976f024c5b98b4501992ed61438a9b87ce2a6a5d5c3a517552ece5c9854696270f9c5894bb18ac22ebe27a8b8e975b03a45b945098a12105a5bdc3e30ac22dea5d5c0cd159e151a5d4c5c501f92e9e04c84f715f52e9633386549747173431a866c9743158c5cfc4f50af12a6e54d8106973b0eb406e4b8587de2e125cdc34f09e60d7a5ccc3a509e62cb25cbc52f05062c4a570cae105492e5604780fa9727115432a4b918a5e2c225c7c3e3073a2bd22f4c6670bd12e361a782c306b52e2e32a8546971312fc5c3c5390a76105a1b3c3ad06cd19de1f58345075e0ffa2fcc5fb0bf1186633b86490c312e162b3859e9707147c1ef858c97030e2c17d4b7f812a03325bec39d07f12dee2cc8b1d07f12de6053836696ef0e84224854887eb0e6c19e83f496eb11845b8841696c709bc5b14b73812603ea15dc28d05752dc624f856b0b112dbe21481329603039c2b0828715b303ec56c8b00952b0fc41458a9496db0f7c1b34b378bde17dc33986350ba218cc59b8106958f0d4456345d7962e02d431b81070bf6175a5b5c3d70b192da61cf8b17019a18bc2dec6590b792d9e29b8533082d2d961ee8b638ada16325b0c5f70c6a18cc1fc4ae595ca041a570cae10ce12d7e1f88ad785262b5a5aec4b9063d2d6e1f7829102220f5c2cf4b598ae215bc20b4b57804a02ac007807296ab0d4c2b784ee96a70fbc2b982970b492d461a88366969f0d441b14b4d8c6a18ca5a5c08903a92d2607480fa968f03ec5a2caeb0b752d0e07380b515ba041a2dcc5b901992d0605a8b0e967f0fbc14c84bb0b45015e06082d90721015602a800500ad2cf61f782990b3d2cee1ee858c95e711845794b398ba219cc2f782a48abb10ec211855c966f0dbc1fc4b358a0a1454599c4bf0982105a598c5070a2e105a597c4bb0b392cb604a8afb869e2bea595c4250a5112d62b18578896312c425a841696530ee406e4b2787ce2c9a580c3e716012c9e1fc862b0ce62c062e8867116012c561f58b14960f0e641a78b06964b2a44591c2a3164318cc31a85f6963f0ed4235855a963b18ac58dc6730ce12c6604c845696070a145814b17873e0fe258ac3ab07b61002589c5990ce219cc2f782a295fb0fac57e4b118cce1992587c3e9050203ac0834b0d8cd218741af461b8c5a2a42303c6210c6a19b42bc42e785ce186c3338606961715e45518a9095f30ee41218af88c3b196430e4457869e0e4c1af845715212c261f3856115be166433286670ce92c1e1af80cd160b186c33385ba96070f9c2b08adf0cca199c2e986751603041c1bc859895ff0a542cf4afd87622ba257dc0f906bd2be608c80bb01b92bde21d859c95eb15e41fc8aa395461992579c53507de116420b857109621672578c3510a2a122c20b4aef89e215e2576c5030a1e105a2eac6350ba92bae33385c695d30f742004ae78c6618d432e4ae585462b8e2e88ae18ce617ba56fc5610af12b7607d8adb8ba22b6633985c495af02ec54a4ad58a6a2b4e28c8ad18756155a182c30506412b3e32e8acd8c6a1702565c05f032901d62c1842b095101a603483d880e301c40038074959310c429143fd86fe0e041fe4ac787b60d9a562c3b508de1562561c1fb09d20762301c6290c052b062c1827c8ca70d64162465187520e42327c42508e9157626d84748aab15541c0855c81eb03d407980108b4f169c00146458c9e198431f45dd890612a22e1c02b041e04e22d7c65f0bb916ae2d785c28b2716ac329458b8b160f1c2c94601887611d22ecc6010c8a19422d4c08309ce17f42d485dd039d121601381308887197c2ec431d805e10d409b403f807e0c7422182da8907120c24283d8957f13a42198139001207620e6c083039917962ee865f0bc92af60178435059d16de04d85ab8b5616da557c487094900060aa8aaf0002073a55dc4e903b52ae6017843502692ade248806b032912ae21984e903b6002409c44a7894e103c255413b806e04ea55ac6730ba11bfe21384708def10b42c443398dee0ce419586fe8def1bdc19786f28e0b1aec38284f90e212ace01a8aae87fb0fac1fe859d07a60c7a23dc65b0c92182a23cc47b081a11e2178c3eb07621002174c2f105d20e42558ca99022e03be0778010955f10e409e448b891612241ec4aad86060f64244832695570edc07044578c5a1156333861a880f115c203845495530d7407cc0f9154f187432c85c8954b171c551c6670c592a86180830a934f0c14193497992f205dc4d34a9f917205dc45f437386f20dcc2cc432185ae0fac19f8320953b15cc2d045b98ba219cc2dc4a9b8b32175431a867881c703a412940d981c60e0c06c426384be01a40ca426184c60f5c1304a99817e03b408b4a9784460a8a54ac0f102212a4e1c58381009e0bea548c3e307260fe2030c74d101208843f3405d80ba01841ec4a8f81120762546c02500dd) (ReplayFast.packedGroup 6 0xe2f68002996712ec54e4cb189f212d2657c44709ad32b614784c30b4532ae21d8b5899530e3c08b4ca78b3e168c5ef855b0ae215bc21d8425082d32961478b84994710bc650c027027111a6297854688bf117c2348416993f10ac2934c9d88de156a0adc15b148d326e236855499332d445a78589014a325e21682ce992b039c08342db85b60e4230fc09912bd0c461ad861f0621324e550861f06b5324616188c6991f158c2d64c8d89f2322e04c895c991310c41654c87969a0fe2642c0bd00a5320e2b985a499030b5c18f4c7f8c5a307e5758b11183d31f61dd830c98f719b463ccb4d07f531de18085ac98eb0e3c06e4c7388da2fda638c3b908da09142ad4c6f88da09142aa4c2998520d7a636c11700f301e403e80108b2315b4138859086c714d41b14c6b8ace31a629a859c98cf12542c44c6588ce105a631c38f01c1318605d80e098bf130425f8aec98bb12042524187807a061a62dc38b064d0b9e16182e717d92ece5d9835e8c3300a41674313862618642cb4609871e0442171c60905c5316604b84f906bd315e1d48515058e2d3a62ac6110b952cf62b38b3c98a711bc23382ce988f15842978c4698a3146411d8556989f0a64626c5730b3d312e11380cd18930de42a34c47895e165a622cb050191310e5e584f7176531061dd8596987f0efc2cc41918322099a556c3a7155930f61d282270cc930ee2b0852f0b2d30e60788116986f003c0554c35970e1672619c52f0b31302e2788c0a8637122c18d830698630b5418a46258c4a18fa039c0230599016e02d8072985f0ec42024c2d87620ffa615c0b501ce041225ec4bd06452c7658e83f898531154613c62d07f1187e308861e8cf30f0433c4c25817e0042611c52f184315842cc43d587aa0c9a60fcbd10af1307614c8b74983719a42bc4c19888e1562295c431059d149629584110a492e2e1cc84f306be2c1c22a837917152fce180831497d3109c1674be7805e10d409c4ae795ce0fda5bec30106252da65758b7296c32d3c5a880a9059d2d7618483bb0af52d0e01682ce966f109c1654af185ae0be2559c01f00460d92558c08f06d12ab61ed83fe95531414578467386a22fa2333c22117cd0dde1dc837687c70f8c5b4466187c62d8232fc3e9168519661f18b368b5307942d4465787e22ac2324c34f1551190e0758bf28c770fb4556463986822d7231ac3e316f9015e1f880568c53055c559431587ca0c521afc34f06bd0d6e1a7835a87f70f8c1fd459987ce1662082c3e90209166e1f3859a8b2f0f9c2cb431987ca0c62189c3e506250c5e1f28316878318d41e045cd8c6a1732312c6610c4917fe33085fe8c23192430846278cb2195a2f0c6590bc1183e333860e8b5b19cc2d645e78ce6179a2f6c5ed0c8518162f686048b6718a42d9440b8cbe102a2d3c65f0b4d102e31c840a8c4b18ec20543c18c4e0f022d6c6250781000e2d68002976b15940758bb487eb0f8c1fa410787d2041a5e0c39f07ef0f8c1fb4ba98176044257bc3ef15ed2ba61f78ae8895708142554abf840a2afa54ec3ef1539269e1f689a689df0d4c277408d86aa0232201c3eb080510061f5840087ff0fac1ff436b86a20daa1b2c35106c90da61a88368880b0fac202432387da0c8a18fc3ed063d0c961f68324864f0fb419345a587de16922cec3ef0b3916861f785a0822b0fc408a410f87e2043a088c3f10221044e1f881128b3f0fbc2cf45a387de168a5bac56717812d5629c8b5495330fc454c4b178aae15545e2853316e9045e1f88116961b0ed4235855295ef14ec57b40cf889a033a2dfc4f90b7d17462e8867317512bfe27c8afa8c2719b431a86128b7f0d3c2df4af58c4219b232ec0e701f5182e29a82e48b830f8c57a45bf8af2026458643778a6a08f41b1c5570ab6141c57942e587de15cc57f422f87c62c5a067c35100860e94117837706f20dd406785bf0b82192431a860b0cba0b942a582c109e20d8a1fcc3e307f12b3e2b18b8e8cb72d1c06445c78cce171c080437786a20e94117844d159e15241bb865b0cba192431a860b0b820b9406482c1011e0d92567c3a5045e010c22680cf159e152260bc11b01b91996297856109ea199260ac52f0ac20e5c27986658a8e195433386650af1304e32a854298230fa405a8106981f02545a44c0d8a26155a605c08f16a115ae04780dc8ad315ac2b484168c131964304435d869e02545a48aa706b917ee31b8b490b9f17ec2e74c09812a03245a28b48980f0f7433b4c058ace2cba601c56717e13006106821301b92e5e1f38565172d19c633983e70ce216625ffc3eb15d12fc61f784bb17e12cbe1f78b2e97fb159c5fdc3ef0a6a2cba5fcc56501d20a1c593cb2706de0db454d4bf78a262fd611e855497e70e742b28287164d2de61d68b7897e30a642d04bef87e20f2414c811097db0d3c1ae4beb87e20f741d9811b08012fa61b182c709492f9e0498bcd054d2f961f5812108012f8e57585f096db0eac5b64be18ab610fc1c84bdf8a6a155a5eec09901f52bee04c8afa97b315b45ec45d781ce0fa42eb4b798a3e2de25edc0b501990d9e1a883df06cd2f6614a8bc897af18b45eac6670b8e03f25e9c27113952d7616b8b5c8c4318d431046158ce61852068c56d04e2144c2c640c981a20dbc0644ad787d6046c56b4bc987de)) (q (ReplayFast.packedGroup 6 0x1f7e3168aeb0f8303f407486c089d709cc358448d945628042758b8507022ffc13782730ace1684296838516ea0fbc51a82bd043a092c4a987fb091a06545658a33000e003c25d84c307be161405787c111b6079c0f4896c8f831f043f187e515ce1f7a3fdcb8504e628ac5ba8a35057a092c4a984eb04de292c2b385a114521f1409689f9037a12ec3fd4a3594562804275826f04e6159c2d082b10342292c51a8485119d28d651a87c5025a08945054a35945e093c51a4a4b8fba273c51bc24f133d28ae69281c3145528d653581e1142128be51781e113dd28ae50084eb170a0e045ff826f04e60e142b385a107de0af411f82f507be292c5198a290e821fe41d28a2a94672adc246826307b128a6519824f145227bc0f4819d146e160c51a4a4b87be0e0468d8139081e2942515c74101262944499840f0b8628aa519ca33120b292c0cb819914222a1465189049a4b08cc6924ae788960cd41ce8ae70a9134960e182bc94a30f7c2b38b870a3634942c44a2b87f2260431681e70b8d28965528bac94032dd436749ff82f204c24f8ca3f1406067453049ed93da27c451d819713fd27c60cc819b13e127ee00780ae93db28ac512819d13d9254e1c783810262008401580da929f2d3c0574937929e254c50081f1126d254e0f781ed12a5253e528894f03e627ea692c381169e10b45c344eb84de09cc27589ba9a4700940574d2187be128428d85889a3f14ec5ac4d1d80e223fa68dc02b005e0d9268cc3a50199345e17a8d13874e0f6c2004d0f8856148a673cb4f19ce2d4267dc2b3080113ae0eb84ed09d6167a044cb51169e0224673c02d0155339625d85a30b420e0429d83c706ca2d442188b5880530094014836481df163c08a8113018203ba64fcb870b452e262cf8b890b41322e1a084b909c52e2e04a8b8a8007000c2284c1181e2044a3b5c383071a0bea17ac2f5046708cc3584767882a149a2d5c1b3022d163e07680bf0221115e27c845685170a2c08942f585ea1d9c2d5858f047e08cc10e874b1032304405a8d0685eb1dac11f858f0ece0bd41fc862d08aa2f2c3a4476b8b56087405a8cd48ecf16ac120823f043a1dac3b3874d187b02d41f147678482163c41045ab84821b3c10e823f0b1e16ac3b382af1a1d1d9e3b3874905ea13dc04c8d188ecf0a4438d45ab847e163c17a8cfb048208cc10e85ab0566327c27b809919161d9c2d5823f19f60acc68d8c9e8ecf16ac10e8233047e090467d858f0566327c04c84f705ea322c5e586230b9e026417a8ce5104a30f4411826f175a1d9a672cbcb08aa3296316822e993f34343a445ab99f608fc3f885ab047e163c67d82410466087417a84f70132322e5d9896d0a5a2e1429245ab843a08fc2c782f519f61fc427b80991a322f2c22a86550c4616ac04c84f705ea312a3f8c7490e47024c4af458f99f6090411f8233043a1fc415982af023a327c6528ce50e46163c38d87910f320e9404984f719cd1c8e292872301261e4427b895c8e471c8c3b68c8a99cb327c672858f01ce344c3a4876d072e2bea689c0e71a2533960738c9f19ca344e1d28bb7816a2eda5d5c4f117553396672874918870e5c6214ba7872e2e9a683c097160d3296119823f194a1cca66fc3d30b41329611987f1023a337c65287e08b1f0f742c74cdf816a1df2652c095043a08cc11f82410fe20acc64f83a5023a03342dd8aeb0cba1df264fc7e7023a1dac65283dd0e9a336c64f856d10362dfc2dd8aeb175a1ff264fccdb0b1a13c4583881a8b1f2e142b385390b1a327c2c74ca599be1dae04980990ed530960608c248fe308cc11f824119f632943a68d071a1a1fc2683c23f048233ec6528d090e99329611f821d1a0e344c3a48d1d1a2e2ffc1c08ca49a2f341c119823f0482344c3a484f7013233ec68b4d1d813213dc1cb8d189a3702641cb821d09ee08fc68ccce51765345e292896c8c1318242008d1587020e0c5ad4d139a1e341a304c3c9078e0a443048d118522167a687ccfb1a1b024c4994d0b851a0452667c495199d341e6838cfb047e08cc3998d09812a24ca683c2330fc1341624b85630af5340e1d783450809340616189d099ff10542524cfd851e168a188c2c3062133ee11f8233015933e61e0866c8c0f181c1af4cf7832a06cc2b885a499eb12742bd4cf387061002061c085018533c60158cef886604e23b3c8010a5e1d9a608c81909ee1f8a17ac39d05e91d9e3ee8cef0fed16e605a85b918210bd61cb83a50ecd0bae17a82eb072110fe21f843d07211d861c98399072a1d825c9cb9306bd27265408a5903d2283a4dac9b5139133be27b8bb29997332c1fb4cdf8e9a206c66f882899db0b0c5f64ceb95ea2b7a674c4f70d79339e2978bb299cb14bc3a84ce38a5e2092670c3a50c4e16f42a483790199337e27c8b0719b702d43ca4c938586324a4daccdb136933761a1840299b707a44ba4cd9875e10023b6c4f709ea1db266bc7e709e61fa266ac09307c5334e28e858a99a303a407e4ccf895a137a666c5bd16fd332e338862a816317342f540ad816200240564cc9812a0f8a663c2370aa933165798554997332e45484cc389e615e2660c5ad0b8932fe0248010997b15842df46258c4a114a552caa5045d32ee04a822f197318b4575865c996f0f141ff42d380460b4a65ac4bb0b45) (ReplayFast.packedGroup 6 0x276a6e1c4f108d137065a8836b07522af2429c33110a536fe5898db79b6e0a8a633c1bf054922760478b48829b22744c0814d131d03ce2788c66813b02740794dbd876e02940144db59b6a18da6ddcb9516a136e60df8a489b6f17c45758bd09b6b17e40184c8f850a323a6d9c0e715c92e1628f8ac695d30a545748381170936c62788ac6968f2dfc04a8b469b5f10b42158b4e97470f1c597483b893a03f45d1857a8c730c0431c4835954a3342417c82f067a0cc441d482f905e0cd441a4dad890e098a570cd9305491c1e05a874e8c9b2b8461941d18e0e0b0c37d40f381e60742205c40b0c991f6e0df81bb0fb50c861e283208bab03ac2ea4d7f9afe0a8a6bec62709e231222bbc62d15d6039c07e41cd839a020c2bb4b39841a272a2efc071119d16de24e88ca8aef16dc2ef44b98ac233d2184c3091afa15da018c1bf054d00a61648ab30052346c01843fd9672041a18fc3fd09720d0c1e283c7063e0e2c2ce4dab845a1a026d4c5cb0b9e18443378c7c9b4f0c0462a830a9b4b16bc0e64bdb97b62d1432e4da384fa272a171c2e30c5d36862af8b8e8a8b15f415384d10a8931261b78c489b3f06fc6974d7f9afe2b926cec66f0969366e14e8d9a95930a043ff436586ca2b245a84d9b84ee272a6ccc3bb0611365e5d180fc9aff17cc1b78d7e9b2b07041534d9397aa17c26c8cb4715e1363e111822d0e6536361408a969b0308946c042d985860e5c1ad40bd817a0b626c5c42d05950a860dd82a09b13088c07582811b120dbc5724d89850203ac1118a9715ca35fc2f94d8786862ab26c2c223172d360e1d7833f07fd36062258544860f12441834d7f8c4e3122187cd7d061d32ce14a8cb2958f0e9c5634cdd8492270a16bc42d08460be203dc2d700f50ff625c834319ba0ff41ff4d7d858213c46a44d7b812e181a6bcc285104914760dd82a68a1714742858b328cf3159433c8c3288e310fc2384bb3872e2eca6bbc17914e535d6027818a91fb23f4165452b805604da18dc3a7158e14ac69942cf85de2acc16742d985b20c6a67fc41119fd35ce55b83d89a4f121c0ca4c8b8ff20a1c4124be985da2fa25cdc397173530d620784150a452ed636982870d8129ce2198d2694df290c53784cf14e50df61be83d8934f10ac216836a8c730fa44d345e1865a0fda192c5e103e90c0e25c830280ff14bc5da407b80f60c9403f8010860718e464583d30606118c61a4187830e06326b8caa3096935be2928956896312c465a4d6d89e613d43f04187830e01426b5c28f196935a62798ade9acf041403b8326869b10cc291432386460c9c16b834c98472c6c6114d65866e332a3b3c40f0ecd19ce1d486729ac72acc06d4ba5974a15122fac6470be92ed605a8bb4991f0a044004a85950a323c3d44d6196222e7a6afc55f0b4932fe1428ae5077e2c4a63ecc7d0af5117e22f83af067e0b5c17c82fd004632fa6aec4970af9356e1d2822d0a91355e0ca840f027107460e8808c8173103c2098476811b02e40464c75870231d2457c8b5115e06744594c8f8502355a2a5c1bb0f9115162a2836d0a95269e0758c8e842f086c10b84e903b901ee03d89a69ab30a043604cf3852630425c4c113022a0f24679447b8ace167c5c483810a350b862a5847b05c1355e14187989a0f13e46834cf780ca33da173c39505cd2c2e27c8b0a98a30eac6284b0381ce2c0a500c0bb140127fe01089fe9aab0ec45ef4c598732316231cc3ef0c71194605d86509a670e9c69949538766254a304c11d0c1133c610a8cf09aa70f746164c338aca0a0c6194d518ada09c45c14d4f83a62d5269fc3970b7d32e604c8cb8964f15841428b268bab094c2f585e90baa19d469f4a95823e344a328c119152912c629d853916b212c42d0431b86a21942033c3d900ce0c6a5dcc52f177116fe57f83bf0b7d3536147848c9a9729940f28a7e8c0f13e43034d49874e0f6c5a74d47848614d45254d45851e0af26a1c24307722f7a49ec93712ae078449e4d4182f204d2555c76b155534fe0758d3d850e16641bc81069a77065c0cd8a429a7323b447c819911c534de0bd8d2c9a6b0eac1b24d198176090c5944acb8a260ee411e8bde91ef066c5168acb11ed2bc61168d1886830d045784d3387b60d92061c0c3010a00140554c6588ba3192596c3991659122621d8489082d34c61d88535194d34be24c84d4896f12dc25984169a5b10a4693c027026906062148181004204d20bac1751a4d34ae20984a49a5311040a24d278882349601e814495cf007c029484f8736213a542c28505061e2a09ec035027929461c983f68bb711442f685da88030ecc2004a4b8772156a51fcabd059e008c0c6431585aa0cc418a4a35803a016a518c3ab07be14445a74311872a0c424ecc4230856154a4ebc39b06620fda031c08700c60042233c4670ab10bce011842705e60b3a4d6c9d9135a13444eb4a2b8c8e18c247ec42d0862162a037c00900dd235e47e88e50336235a514c24f1461280608c811092a7047c5ff47fb886604ca246c071091a23fa3f2c2f50495017602e8a8c8def28fc52381e503c60784526894d19e227e228dc3df0a361bdc5a7448d89d612342b385a1170a2dd43f286cb023e047434086930d9e089c1d2809317b612fc2dd8a5108aa2f2c36447e596ea1b3c1ce826f07f2))) (q (q (ReplayFast.packedGroup 6 0x264a48cc4951c86267c4b8802102f222f4465c95100d917b6022803300b62462009c7fb19e210cc6778ca1002600bc0108147115a38fc46588c7110a17940b58177083e232445d88c305be10e401a80c7008a16d42f6849b08a1392e1ac89d09a8300846a04e498b0630d42544e478a822652722c41509510d862e182111c8214a450383611a35390e0388e3e9c8308446774e3f917e232c0cc88bc8caf01e432b4e3d95720da2640c3af067e32dc64043738cea174c2b28373161d38ee0948125017630e271cc0950502197a18bc31714a138de29a8e070aa538d607383fd054a0de42f785f116362bac5e885989c6702545f64e3187be2db42888a310b1200b464b4e2f816609fc37a4e09850a175a54dc3db074e14646a48e0916c1184e05a80e7050a2a6a1ddc6130af50c3e2e585cf0c2219bc2bd857d07760c3a713c0fd077e33d260dc61d077e306a068c3dd01a1337e0548e2698b7337c62d4e2d811e0402715c3b1023a1012562c535158938a608e8bfe9c4f028403c4e258a6a313a660c3e7069e03a4607856519812c9e0738b269c470ecc1ee83ff0a2228c45b680a5193a38865f485549c3f2ad464a4e1d8b8a2bac58d862d0b320db41fc4e1b8aca3866074883a9c2f0ee411e80de9c2b02ec1498c389c27039c14280fd0b8a2ad458d8c9506f23082708c0d918ea0bdc5254311893a0c42173c5551bda111c1734c93874213cc6494e0f8096037a706c519177518ce31a822b0c650f062b1834f09e60f0433684b4994f0a3c12183b9194d382e57585f10541317e62f8c6a8917122c6324e09884e154a17ec3b505f937ae05d8dea842b10cc10a4e0581e215cc14b82669bcf0a6404085a507a60f5c193838d022d073e0f281ce99a713cc5c84c9d9a26035c56344ed86aa2a3c27683d885cf31d4631808f00820b9a51bc229012a010c51b4c8789ee089c5d94069956e121c034819496cb144c591c23b19352b96591822e8f6709c45b247878f621e1a3c0c77f05861e023c2c7b10f091e1e57287868f631ecc3df84f90f611ece27a84f70f652b9627987808e0b33a43824479850a039c2b08b13087b0de457242d1887a10fc17482d1075611e25bec4f3096a2bd45cd49fd96fa07940f789fc96fb28140f48a4e8bcb05ec5b745978942334a20dcde7084a350a118c3b9048a32720e7c2310bca073a198c01508360b7c1ac82c50662114a145c11d05150dd630a8b1b16fa0dd42cb4aa395460fda071c56301c5198633082a484330db464341cb896a023c0e584f104312fbe08d80bb17de10026f5c11b076638146f54e0795e615bc6344e0580c60442701c21f1b29380611e8b28862f0c5c3154b1d873a2c746194c3f8bde198432c8b1b06da30fa4d3c52f045a2c4a1cdc22d172d0b8e1cd82d505c50c6e1ed8ab306351bd609481108d5714d42d1468b934e0dac5a883a90c31140621085008bb31a2c35580430de914061ac86530bb2140227ec3590ca6176427e499f8336267a52bc99f03362602506c8ad013623024a8c00b000e014a49dc951127628340f589fc92a3295c4a881e912b9295e0f981e714ad073e27381ce9bff0f5c08b4dfd850a197a642c2910919311608f8400946f3114676459381ba321406c44ff939e28dc4dd409b81060d64273809b0b2613fa6fdcdfb03da079c5294dfb92b207844aa4df9941e257c0f38a58840f081c5474c4d95d618b41fd4aef95de2b1a2d5c29701e2313454e838f0b5504f622185af027a10240e74df78a5e1faa5adc9bf132a093c4d940e1823202ec29a8b5a80c7038406e8039003f007c0314137885204da6b1c28d0579342e05d81191a1534861d680a51ac514ae27481d68a130f7c69085090b11085610a852a9beb2f2c04c8ca98c46173c080406780ce32a25ddc3ad177500a61d48028891f123c0ca4df394ae28340f08a668ce3158414280e707fa0a941bc8670862f185458d83169be30e9411685469b632bac5888db09bdf17143318db1969212d40478db09ae335c45484dcb8a6e14cc20b8aed1b9537b61dc8556940f14a469a852293e707f412d8de903b6003c6ab415393e6281c0a989e6927324e40f58a089677159c59d4c79853a363c03044b7896e137a620c0930cbd192e63c864a86330f7c2b38588815725b453b81ed142d021e04380aa862f0c6418b8375188137ae05d811b022937a6004800704b6065420a81da9bcf090c5254b6387be14445b14de586da2c226f1c0950b71378604a865e9acf02cc1c68d669bbf119422d8b589bbb18b46edcb111a091f963f28248950b323c5424bc9851e2f226ecc39306bd33b61ca8cec97872f145e14c4b874a312a64cc3df19311bde0ef86f69baf14d46b54c5b98b6168a102c20509d214a269ec0eb16362ad42b28d3c9bab0a1440f4c83852a320a6cfc3351b3d374e236855a8ce319c42f74dd1886614a26e7c21d0ab137361c9860690a7050c0c548518a5a155a426c5610af50d561aa835303b1102e20584fa867b0cf44298850867b0cf44264dcb88c21552027c04f076e1dac06f4dc9893a0c326c0caa30af533a66b68ce91039275e24c857a866317fc31f42e386620b8c4eb4853867a214a426c33510992e4e1ce84f717263602631c38118c5064607a81910021371e0f880fa9b8b02541af49db812a19724bfc97f033a) (ReplayFast.packedGroup 6 0x393c4d44013841205dc2f28485119100164cf89810006004c00a80171396107c0008199092a10a42e1801d1c7e230c45685e5018e077c10881fd000a233200ec4290b86005c20f80271a5a3284720817b03be07f44d18927135e2684063849d0135005600180010332295c00a8895110a34dc44c40158302004e03888c88007272c0008199133e000c16e82df002a004c00e8209006612140988021110900ce0bb817d112900764b988b9111e060c00e88ca802b140400a8071117d0056107801480370eb45a7401380060b7c16e80010332267c0098921111624ac456892702f200846bb805500a6164c498803d0772150449181550f95004e4cf898100060b7c24a80131c8600564ff80711109004e00182df05ba272c00081990422004c4d7889b119a05e401088ca8027272c0fe81df0036000c16f82dd083e0114038888502f201540628005893a2832001c9cb000206644cf80af000625cc45f8027090a39040ef820f041226bc493816b1345000e05789cb000211f452b8005004e1214539813503be083c0fe8209081a000c51a816f00b234940b98439006e004c4e0815502ce04fa009c41f0026006c01a813d0bfa15042d380831365004e494892b09ce150421c81550c49000e52b89cb015e0014242820903fa083c0ef8a730006225c00a889a8007295c4e580af000a1214104820f03be29cc001813b02e5000e0578a57000a29cc4e5848503be083c0fe8209000624c400a892a800702bc52b800514e6272c24281df041e08240d2816f0066000402c81a70346005c0fe841f002626e44e089df010605a426484370005004e52b89cb015e0014242820903fa083c0ef841f002a00d45ad89b31b4a17f2002c9cb015e295c20f8495058a004c09889ff02662334002802b110a103445680350bfa110c314814511750b160ef820f0422082445688cd02d6230a00ac541027a222c49484e7002905ce4c4892302d626320b7c91f122624740b5c541027904ee0ab82c4815f272c0008199133e02bc2048439027625cc45f8985004e05b40b78e41134622544d7801503be07c40f28ca1124e0cc44d0413b815e10e420489cb133e05cc09d817702d6262445d80271c82263400a81df03e207946508923130e0cc62088a8e8277267c0578439086e13ea057c1471396107c0008199133e04ec228840712e622fc2278985004e10640b68e41134626bc2a0833108a6249c31f820f015d101e09d845109fa05ac45d8407122d13f64cf813b08a224540d2896e8277051c0b3899f0276011427e816b0a0301c445c44fd80e222ea27dc96f034e25f20b9c173112205ac447417382e605e44b74167883e059a228c147058a00040cc899f0832113c0bc88b9146a2452227c973117e246c010805a8833223c4428889080f009c02d42c588720b7c20f862902cf126c2ed413d8036107c01a850109fa180c24c84090c82113a00ac541083e05a424e849b09f619142034001932e00544ca80011332107c4cf8971092a08240b3817d02ee05fc4498991133616d471f813d1c99059e1048485117900560008999083e059c16e899f12e2125410e82c5083226744cb8015026204cc0158021085224944498aab133607c40b480c70e5910660098433002a04d401388c4858b265c0a380011332107c0b382dd133e25c424a8015008a004c2f289ff02d626744cd88931306150421c8453066222f409ec63f124a009c0574045892a390a01ac01b0ca50056162820f00362492000c16705ba267c4b88435005e2ae409c814703be00d44ca8015112606046a0816f133626444c1841909a210e422889970c7a39040fe84430b5e26744c984e70001005601a8995133e25c40178015133a39044cb4035933e25c40178435027208244cb4015933e25c401784351572051c0b382dd092a00d44c1816b02e226444cd8e3f09a215044cb84070b86190449285b3002a031c2f64035933e25c401784350272077c55c814702ce0b7401a85a9124a005406380450b6204f44c981fd132d04f6041813c8b53267c4b884350b51059e4cf897102ce18122d4c5c3132d107604181ce82cf059c4cf8971083a05ec4cd816b130610e448c841902ee051c24a899711260b7c00b8995058a004c4ce85a90a8200ac22988bd0c7e02be2ff80ae858b083c1088925133a0b14329441d933e25c420e899b1a5a22f220ec99f12e210740158131041e265a20ec9191126267c4b88ab913320b7c00b8925083a22f22d4c9251126265406c80c703e21cd2162c211058a267220ecab91332107c0138a73026226743298997058b07f410489930b5226520b3c9191126267c4b88495132238fc0138997058a34b455c813113362664107820905be059c492899501b2031c39842c5933e25c424a8e3f004e26444cb8e41133a107448c8893028e25442e1820f085210d44cd899905be134405786030c8239347238406815f005c16f82c506ae02bc0078a8c92a3267c4b88919112624942da8605957a26622dac015028e267c4b884951c7e009c4c889971c82267420e89510c06181432085b51c9a265406385a90bda264c16f81fd1336393e2148ca09c9b051c0b6817f1306266c21c82df09a211424a8c015133e25c424a8e3f004e265c720899d083a194c16f849d133610a40bf8139132a077c0fe80c70136)) (q (ReplayFast.packedGroup 6 0x15bc2b380d70ab62cac2ab45db8ace15cc14e82770ade075c13f85510a4e0f1c1d587310c3e1f0c2ed87d28fb3319418e45db87560f1c5a78b510d5a10d44da80d70bb51f4e1e38b51053a0f5c673871b010a1bd23e1c3c70756187c5a8829d07ae031467380850dea28943c947318a2a1ab613f856f16661aaa30fcb4f02aa109c01e45f7849229a22a8c5730d8115362af83c715d62c4407d8c0b0af114f659985a28a4f15cc6ac44e18ade15cc0eb44cb863a10cc503437d8a9e10fc1be893a88fb035c1b2447783c2283a239c5670da1119e2b985671b3511660df86cc883713344264413852631b210cc2a3162608642fb4409815a187a1f0c23b08cd0df6214841686f70dec1be43b7833223942e188b0870f0d1c46c819711cd0d1e0cc819d11a10cde1158778864f0e545c64323866e1c2218dcd8107ed0b6627982d8860f0a1461f42ab87261cc2017c291005d092e1cc8e3283cf0e9c18d41658a6a106a0b0c14f08b1055629a847c800712040014153873237120a7c1fd1bd10436035830681b70eb464c40b9826a38f2045c20104ba022c55d40298052036c0a380b900e2043205cc2090171043606d8029131e0ac44c0814911e1036e6b18ab70556068406d8195038e067c2438b8906460432022c045029e054c0a8815513e901160b2804502b2058450d416593ce27940b289e8829f05240a784088267163c06d801100fa03ba03ac48700e904361a584cb0d99036e003806501dd02e60998131081e001c0ca4029851a163c19381b300ca020403e819f032a004424380b90052036c0ef827a81b70a34193819f017208cc15e402981b60af417a83df005204341a384e0821b00a41a5833900e2242206dcd17057902e61938065032a121c146819f0366036c209840f0b1e0af40f38237017211cc08686cc83cf103c09981e715fa09ea0f3cd13082a104c207852703ce02e668180b909bd079e239810d0fb21f4c3e184f712fe079a086c9ad021a133426789d4821b26ac26489a881b70c9c0328195090e1054209840f051a163c03e80110102123c0cf81b3156e1ab45e4808100fa0af427084df01b60fc41db8383070e04341ec853d08ee092c1768273041a0da41f0453d88d60d1a1dbc3f102220f441db85510a9a153c5e143b788ee14f417540db8176346423b83b7009a036a193c28d07e2044c08a83c907a20f5c6d68a33036e070c0e38b89156e0e3419386ad8696132c35641e7924e25cc0f381f303da26844d78ac31345132e4f089d309962772445c2990986020462d48899bba08ba1eac4c301760a640408de7022e0e2c1ea48858e92175c3c847fb90362ebc3f047cb84860ee408c8c608c6706ec31942df89e213cc16f86c88bc32f5c2f0440387ba100c26a83b3024115ae10e856a8e630254614472d852e03c4172838f0de9194e153864d999a17ca322ce3b19e5190604a810082bb071c0ae463f8c5a2c444eb463d96d218b2145c0f1051518a62e68b488c4b0a445004605954a303a301cb490bff173c6ce42078ac60f9418082068bfb0b0c1ae45f59a6633c46a445ed8af22c4460945938b2624dc0f281e91271179629a8cfc8bb727f46f945b98232021a2dac28d140116ce27884b48b630f741d88be48663088419845af8a6a2cfa2d6c2291b2916a61cc8d7a8b4f146416fc3ad05bd164e49b893d03c6079c5044537872a2bfa280c4f302dd13f646a88e3033623e227dc3a5044e009a09bcd1b026d13961ef8b4e89b709bc25344d587ba0ffa251c02b041e04c223ec3b10aa511ee117809318fd0816219820488b307f412d8d5685130f9418085ad0511114e47688d5032e238a228c235089f029c5ce444382b2287221cc4af06e90c5e19a84af062d10de2fa84d488630a5423d441d87ba10745f2442387662ffa210c0351921107e14d8a85139d10761c08c048833024c643440b845a14bc6df440982962902203c52f044636fa1c4c35901f50cc66e28e330842102a16fc0a706d10b5e1d88dd285a7146456342cd99a61b22162c32f092e158442684af06ea198a144c60d0619081e67c8d04834b0a0c3264183845a2e2a019c285006505ee0d582bc82f302b4499417382d61552039c3b10cee0d142358b1f07b615541c58172806b00d403980d882ef346c677417385f20bf421882d282df039c596416b955a2b1c6a48169805a2fa2083c0e70cba2b6c083416798e211b40e28dcb093e12cc26f415d85120af209fc4e9040d04f629b84590ab504d610887fa81972d140654087838e358a002c3df06a228c42888b6d0aaa2b44213802d071214dc2998087082e15a400240af87be0eac2888b168137071c6a24083981e2d145bf40598a3e0c62029c535076a377c2ad4045943e057450c403d8a6a1aac655859e806f14d46534035805a0b32019c0e70732378a017c11502260e3c1eb8d10804f039c5db401d85ae139200bc0e70b7100565758c0e80270484689400589061622001c42309b6128a000c99f1302000c4e88013000a00040cc89b1005e10d409c81fd1572051c72085c31a8205ec03888851186232446688ad11821504063841c802701c44624005800600040cc899f000a25d44e389a502ee2ae2002c981000a231c54f8ab8800b08246508485086a25e2001c0010332267c4e58003000a26041048013117e) (ReplayFast.packedGroup 6 0x212096c08d05b6375c1e38c4508e6009c41084f508ee11d440c83ad025a07d411281c8825b0f1c62283ad025a07263e481c9010911de31485e288eb03a45d3443f974a12d2200ca0b03c6280a1e7c33b1546341216dc473004e023414783cf05b60cec36642db88020b6a1e7c401079e0b6e1e38c45104215bc2b383c70fc60b6c69f83f5828620621e7c3c701d215bc2b383fb0c5a2bac58880fb096a023c0a18d6d0ace0f1c2b7808f0286148c3f342db811e2d242e7866f17422082168c39315fd023604686c2856f153465242af8132024c3af4165800e30da01ec5ff01f5009e293803d004e1b3201ecdd7007904de1d584ca807b00f42448137087e13ec29b861e826f15cc3418573078e31143fc40858ae20f1c14784bb084a327a01ec48908e615cc2af8baf1bae1ff2013c4890a4e11ec2b983c7007a31140138c410e81009e2b982d108f60f1c01e8c4504fe1aac3a0827f1a6208741e384730ade15cc05a80271a0e0e8c36b86c918ae2cca01ec2d108f614d4263856f0ae20f3c1f78551007a02146a383b90486059420084e11bbe319423a89c304fe26ec5f081e30166041a042c03d08f611cc65c82d101ce14d4263856f0ae215cc1e983cf078e0fbc09b83ab0996153404284170ba618b402982db17c2359c41783fa826f02b46868754810b0b4401e89cb05521aac26385da807b11ec2398cb905a2039c2638573026e00f435582af05660adc52483f5075602142a6854f0c5a29f426983fa87eb02b43918754855f14d42b983ef00a60b6c41887550c7a0fd201ec56f0ae60abc15681d7007904de2b785710ace0f1c6a18d470772090c0b2840109c214a46328137055a296423b8a688aa30b4401b82d108e611ec07384c70ae61d5c049865f16e609fc2e486ab0c3a31642fb447b88f6154430fc5730ff117de41e85db966a02122a8c5270a6f15cc304878a89970df428a855288f7023423d84ca8a4f0234265447b8a4e11cc2b982d101c211ec27c84f1098e0214364447b88f61a0a293c2d1006e15cc23982d1098e157c38e809308f6373427880850f3d0b4604682d1099715cc3f942d185a212262b987dc85a311cc2b785670ae60f5c2af83c705a212243128c45108a1e8427a80e70af219b42e68621179620f45ca814289130b442b9855f087e13d42bc866d0cd2173456686210c4e2f2c24484cb0126312a265c7570c121c72244c43f0ade159c2b983c709f6039c3ab8755172a055a21fc5730dbd0b462b9843f0ff9021629a83cf078e0fbc1d58ad116a22d3c2a98ce7048200b46ef837d010a0b4423a400d8756130429a856f07ae0f1c1f78b33155200345a8446794d60acc53c443f89ea368221dc2910b1e34546734097844e025c27b8956884b36bc1be84de880315bc3558d4702ca12221bec427084a2d3a16dc3d7078e0eac568855b08762aa2006c40d079e0f1c6738b4f001a021416382da869b046c20040c3818618b2069cd8f0a7e17da046c08d0d61030e1d6854c811b159c2b9829d04ee023453c85670ae60a7413b8467069a034c14c8120807b00f4061410b8a6a0ec46aa84250ab5030e52c8a6903c6257a01ec5350ade15c41e783ef015a0eac5688515082e156c21f803d0216030a069c535079e0fbc1dc837d01ae034c6f68a4b087e10945ac437d8ae615bc0eb85350ae2159c1e3837d0996292c2128a070fb237e2265c5730ade075c1be8567078e09142658df886fb0ee429a856f0ae20f3c1f785570aa603541be434d88e6159c2b9829d04ee0d341ab84f90bb50d362b38573053a09dc29385f70a4e0a741a680608a4f0d34233808d08e6159c2b9829d04ee15bc2af83c70a4e29a42b3855f0a6e15e433685cd0aa2176e2928a808aa315bc2b38573078e050c0478b490ff914de2b981f103ca1ff4058cb490162038a293c21d01ae0a8c0a185ef0be221042f38aeb162203a41298bcf09690d3604684730abe088c1518d610be1094627a8b9f0cda19a45668627189508c642f883f144a1da20abc3a706c9050e1d68364811b09fc23985670ae60a7413b856f07ae157c1e385270aa202340a1815717521e5427a8b8f1a7e180c3c98791011e0ecc1b24157853a092463c89bc828702342b38573053a09dc239856f03ae09fc2a885270ae20f5c2af81570a6e0d341248c790246293c37a8251049e0e0c5168143046114de29185370132180a29bc7fb1031148e27a84f910350d362b38573053a09dc239856f0ae20f5c1e383ad06ca027c05280d701a60d3411184f504610d3663687948463299c291834d0856281447b8a6482af149c356808d0ace15cc14e8277049231e45344143878e159c2b78365011e15cc0eb83cf07de13c427a89fd169e339c3ca874d086a0c740428a99033e196c5ac8143008210fc0c5408d88e615442ed808d02ae173c3378cb10d91055e0748bdd175a1d22046c5db08e609fc29383d70abe0f1c04682f10f8502362ed86c90aa2157c23985670ae60a7413b856f03ae09fc2ed85270d5a03a439880bb07ae045c30f808d0a6a13e458580990a6e257440780790a5210943558231009a06d43648b0b01321f244a0888d02ae256a356c11b0d25187e1dc8535078e187c17886ad01ae156c21285568c3f176c239827f0a4e0f5c2af861f0f872ea4398c79116161e4a30fc3b90a6a)))) (q (q (q (ReplayFast.packedGroup 6 0x139202ec4eb04e601745f382b505720acc137819b100203a40958cf109de00ac06180710aaa20ac5d3881f09ca0eb40b287511aae089c69c412b81d2095c095881f174e2f7441585c90c3a0c942788b2d1bb21d444a98824864b15545b7846f19da204a095c25717ce04ac1ef8a3103e605dc41584f1075a1d445a48227064a172212bcbe70132024c40f875107be0eb40bb81f387be0daa0eac8b3033222d20cdc19b09560a1c0ea81190d25075625584eb03aa04743408a250d95075625582870d25067603888b6833709bc360819b033a0464340419d89d609cc02e8be70d02254c12b86cb0d261b243218a310d9d066e074856504e613ac15a82ad012604042e285e7120a09520cbc2871bc1017602e84ea831f326c2c184b680db065c474405f8672234c0cd88de80bb017413782731696017a02ec05d09560ad415982ad031e06744f6887b10fa23d42c3806c833b1224508848903c2119a02ec27304de0acc0ea805d031f37ec200893e80bb09bc13982b3031e075423d85830afe161415a80ad06a2067402e81f2896b078453041f384de09cc159818f03aa11ec2c181f311b506760ea8871096a067443c81e110fd12d643a81e110e511ee2c980ad02ca0f7c693848f0b11063e0c782b90da5063e08c818f095603a42b28693050e11ea0f9c2b504de09cc0f9852b03c227c2255c26f0d8111ee12a85eb0b9a03f20f6c5cd020102ae00389fa80db160402e405f80be02ac2c182b5056622bc46d81ed09a623b202fc27304de02ac2c181f3056a0acc23d81e103da12d4255805f00da002455d8954896b063c0cb84b488f709bc05585850afe160c0f982b5056621bc23d893f142a21c40f1819913e227bc0458d7283e70ad415984d3148d02ae15980ab03e607bc0f8893e83e725640f98a0a89df10a42e144e180e223ea25bc5030a1e11b425b44d394ea067450544cb886632821e5c021026107560eb81d5082a003c0ca43c387860f2c2c444b5896a07b44a1819b129112d669d8a26895725144a1819d1269095e12b8953023202645a485c515d634f43168a910f2511ee4a686f703da07c44fc84ab1499095e1ab8273015a159415a82b3055a0264074896112b225345a482870b8a172423d85e70c3a095c6ec848d82a61d2a23dc357015a159408e809901d225644a68b490b8a17242f3861d04ae054c38d425783de079449f8257033222dc651896a88eb236c0ce890e88e7130429d8c8285cf13c4173406f801e01ba21dc58f03aa13fa206ca0107920d32006c535001a167a0c8c56d04e206421ddc1d309dd0e1657c808f05a10d2e1a5877886cb341419d8c7a86971f142b180e710750ce61c388ee85a317ec54842c783c2079450b42b9855a1232033c38500cd093e11c8e0e846309046328554844b35245a18ac683eb0d0c61741db823602ec70041c981322f740d0caa719d9055e1dc823d181904b62068d2a820b140c27740c3885e170a042cc4d020100f61de83bf07760c32013c55f08e61ac4082803d1116009c5d780850abe11cc06186b1001a04140fa4027801a041435880c308e6009c2af812d144a07d2096c00d020a208201ec00d020a1ac4061802708e6157c01e81f5144a2084042c4fb0f2500f601e80850ae615bc0eb8567001a343c358808d051e030c1e384d30b4610bc216838108762d3c0564085807a0f5c046800d020a1ac41478085018611cc013856f0ace15cc1e381d709a6168c1c0838f0222055c1b285250fca09ec096847a82af03a41e3808f015a03ec2e7866f096a13c41a58b4f086a0b1c4e48339056629b40f78a12825b02b46468499046100f6046803d044a06cc013828f0ade15cc0eb81c8807b0f5c046828f0ace15cc54c811704f60e0c2b9856f03b62ccc00681050d62030c0468473004e03a42b383c7025a0d94673808f09e200f2096c28f015a14943f2893b057210d421481a1038627fc3b580e900aa11d42ec88a91142093c452400d811a0a3c29a8cad01861aac00681050d6211cc013812d01d203ec2e4861d02ae3164512881882af1d24168874a825b024c04c8748820b1ac4046828f0186138408285350d56132c656800d015a1fc2082c08d0c121ac414780c308e6009c07481570986316c03b812d011e03ec2e285cf156a19bc5d0874d19b6041434f4157811a0a3c04280c308e6009c07484d302ae023c0568aad01f6173c33785b31a920b1c1a44157811a182435880c308e6009c096c56f0ace0f1c0ab812c89c31ac40618473004e13e40748b2d0d01134e2b78571170e14f2265c3c705e20ab41598d308913093c517447b9a96295223bc0e91b2e12d216dc3a719cd072653c8a2914b102160e4808d05b60a4406185670ae6071c04287e504f60ae2042c08d05b62cfc1c08084887724ec2c987e5056610ea23ac76115fd0b6e0468dd705b50fd62e2836f1c3d0b6e06186b10d021a4c27d86ce844b159c2b9827a83eb1d345d7874a8393375c046412d8ace04b40e480e909f6206c2918b2c83931d340748ba70e9104b629287e50f621c6c0498957044e1e52061c473004e023416d812d018603a42af8baf05a2375c0e4881a818711cc013808d05b604b46eb80e90fce2b3c31a80c31ad904b61e3808d188a1f8c04682db078e31142b78567025a023c04c8dd707e907261d68085838e) (ReplayFast.packedGroup 6 0x4a41498c1100ee0204273c6cb062e1b1a1fac2851c690fbe34080951bfa1a4a1ddc1bf05d60a74078829306a60e0c059838f0ea215b41cc8667104a1fac66482710a260eec10e822904ce15643e7819318c902461418090870f19d433d8aeb0bf20e1a058c0b10d990246581847901222c02058c6d107de138c27383f50d820a0c1bf80c508ae070405883d51692023c34980bb0236076c59482450d490f562b085c50b9e0f521f7c4e309ce1b041f7868089ff0a1404c8e3489cf139c36843218642360a273c6cd09ce0fd42718ad7037e19c434944e78da21b342718681012a15844eb81ed83da19b2271c03f0da5135e5968c1b02a5123614187dc87eb00fc1fa86d088ff020470a43f58da60fd436641b383661b2a1fac56107ea1b2a175c2eb0f3111be13c89c4888b1ffc20dc79717f2208a198c1bf08ad073e23f84e7073216641518531066102c61418561160611e405880918baa02440e742a581d2303c14185c515d6173c2f385f10cde0954152819910990fbe2b083ee87eb18fc54843ef981e0a0c2e285cf08ae0f5658d866f0836166a1c8c5570c9e156a1bfc4f91bca32f207cc0f919d90d7e675835e860f0c1c6334355964e1d3a175c2eb19761d42175cd791bc21dc212bc25706aa19b41df82ea86ab2cb412b874f0ea219b456f435381e20a4c37a42eb8af2208c155874e84af2d343108a910919093e16a832b0c2a2fca071caeb0bd2038a103c3810146093a0d5c3570aea13e46b7403f807e1b3a085cb05049503be2c780ee811b168c2d0838f1bfd00fe01f810b053a0ddc046410b807e06ac08541fd8ef228dc3c741ab876214d414e85af17462f920d4c35704ad042e085803f053a02360468bfa821700fc08581a90a6a13c40b7860b0a26039c65a827f0e9606ac2e88c9483571c1c6b88740835314d4597856f198a087429a8cb504fe3784592874a8217042c01f411387260e64392410b8a6a32d413f85af0f2632cc6028b25043a0e4c59785710abe12ec703810b06fe15542788b31088a068c26f84e3092a0ca43c580e9165a1c9418d872a821716bc14e812309760d8c59c8e36807f00fc36640d581ce07f201fc113007e042c14e808d035214d41dc81ab07ba354c57e859d07de317c5998d5502aa16241a9824501aa0bac2ae41a98c1614d414e810b011a16740068277035236e20d5c9d9035507f65ee83f515f506ae1ee850f0b11042e5f7823d1596042c6aa860b0a6a0ee42ad85070d261b443608b3309fe31a40e0857118ca1a9a01fc6cd0d96044c01f81ab0d2632e435841ab87260fe4318864703560e4c1fc86370bf206fc1528d590d2506ae11e83b90a6a320c26181bf0d8e0cd426b403f8d96044c0d5803e83671ac40e586d0807f307401f839307f218b457581b3036b03a45ee86b083671acc0e586e0807f14d414e808d0532169460e839307f218dc2fc83ef01e219140d9826b007e06d470186b0836b1abc2df86a48357044c0d583d515960d3c36086c70da203a410341ab85322b2c11e80bb077214d414e80f10ae62d4c322809d08e612fc0d981ab08262cc4702826b014615640fe8e17146a000c02f40e39622038a01fc1ab036a02ec1dc824506aa0e4401f846f1ae9135e29a84ad098212fc26b8b31183113fe1408457854a376c2f841dd8f261df43cb81cb8132115a089c1130d020a740e58121012a0d5c49980ad0ad6272a0e5ce2505321b3400686c1181e2bac2f88d31043a08ec15381c10d4d044e34081130c16072c089860b03b9072e1178cbb0c5a2bac0e541dd8ff238e43c941138a6a313c14e8129053230742cf85a30b1e0f5c2b7811303ba06cc14e812909fe02543ff86cd0ff208bc3168aeb16222f444eb45ab905e210c4178833105e0ccc41c456b8426082c6aa40b781321cca058c28101ce03ec30180b10b8a2bac55a85f1161e0a8c15280b70382073a2b4c3dd18d6159c2898d5502aa162411d855c8397303c3c540e381c6072c5a44251812609422a8cc3b199e2132285c295153a142c3d9454d81ce0a04570453d97c6040229dc12119b114de2b683dd00cd14ae6c980308a530a342064405867e1012293c11d051a02045c445238ac220ea281c49d121d13ee277862c87c7023c1f144ef96222bac71344e5879e1b32269c237010d026e11a809a895f163c03c81148293017415e412f804e31a2022c1490089012e11c812f00960612255cdd50943039c32c8c670d99119e13f846701f5122624c884c88f70e3c1c1823b08da1562200c5350d56167c26084bf0ade1002233c0e50de9110e2d58e0488032cc411842978ae6019e07883f1052e313c0338a9c87530a743964167848a059a1c3c2a30ad62d221bac0e90ac620ea184c4af0ac2125c18083750c1a198c184436b95da2c5a037c06f1a450b1e1638a53140607bc53142c7858e282c0f48a7684d312845188b67005a2c3464b41598ada09a20a4c36b02b205d41c38a47029228821c3c14b08850dae50589f902c6054444f817513d5056e0ac8a0b13f2058c44f415982b6229c0ac88a282b7057c0ad433996ce2c320f9c0930fc1003e0b2800f000e0f7c67381f30752325a192cb570d150ae605685690a1109be1dc813d15da372c6f640ef80f203ba02fc38700bd095e0568d08833700840c08cef0aa904ae1ef8be702ee)) (q (ReplayFast.packedGroup 6 0xce01f80b100720054271823d0066032414e804d0d260a6c04886d1050a2c0c338847909e2058c0a88555115605d45114091816200540648091009a1b42048c4e3016200e400a823d006603243498285018a158408980910f89013611e83b9027a144c026411385ae326c29684f116110326019801509c600e4058803f06ae0a7414d8a850192044c0a384450a262fdc2358461059605340dd8a8715060d6471a414d8f8a2fe43e441479c26138a089c0c9007200cc00a84e30162051c639844509c600540628b270ac202443fc40c9807200fc0198a85002a138c05880c90226055c5fb852d08d61e2c3c9878f0aca0e4c6b2411388361e9a064c29d0aea00cc01c803f05362a14092846e80670054271803901621a4c01980b79c261b42026c3dd16e20daa019c51302ae2fdc1388461177e162a00ac039007e0a7400a804d016e00cc089814c806700fc01c8015009a02dc10e829d006603242d88123039d02de3a881b50f31013601c804d02a60a742d880b7053a16c40918bd282a7025401c804d053a16c4091835717a605e2026c015007200fc0268751029b1c6c10e84790e9d013600a821d007200fc0268033019302c40a68399002a00e40d484f10192054c11d8797197a1df20d4c4d70f2d053601c814d0f2501361cc8095043a2f6c3cc4015816200e401f81b3009a005414e81138b620eec3a54015802a0a742d881131c12095a089c29d0b620ce41294015853a16c409181130f32005438e8725050619844e581b9031e06ec38b4015853a16c409181a916ca095c4e18a91045218b400a877a839f0a7420f41b59c7220020d9c039053a01342d8812317a60d5c056829d0246342405bc0b70e95054e0fe871a82172c9c704874e809b013401f8039021605360e783550e35042e1f982ea809b00fc02686d2818302540d0404d816200e4026807302161a02026c04d0f2637843a5404d850a1e4a01cc0b1007e0304026803881e71f2410f87e281a30a0c3fc404d81a201345f581b481a301340688245043a2fac3658a910c6e17e428e86a681a315b45f583b904de127c259819309260f1458b84f10d962c64358404d8da6086c5b28beb09fe1b2c1c9866103761a9a01cc0c10162013408d803916be366a01cc0bb02360d341e4810f1a060ee411e81db18c200e45738c9b0426272a026c04d0d961f7c548404d8366030401f86d308fe027470a86cb152218ac316861515d62c443688adf00ee02ec36380790146385c020804d0d8a0c5417183bd0711030634080c1029a03440588c0707321b142fe86c081a3354c19483f106ae034407880ad00e215b404a83dd020221942e485cb07b2187430882ff02a603cc186414d829a1a020d0c1a1020109560388906849709f4132414d812a0fe405880c1007e03240a680b10192092c04a83990da2158430386b0849702c459186c5146e1a9a085c095020217242e7861d0cde33b425c8810819302541d88073068a11ac10e855307160bf417c80410582042c064414d812a04042e4861d04aa092a060c0b1007e03040a6834107761d2c1a0c09506822a443168aeb16921b0219cc399100203a41ae82c1058617844098339102d0d06412825784ae0e643f187f901d233041ae81c906020b044078815067311ac1da834084af144c59187f90f920a0c60782291c15053605880c1029a1d2c548862d15d60ce405bc0b704ad0ce61ab851304e2165c2c5849f150204041ac8a7b06720b2a0a6c1cf018202c40a680950fc608841f783f989e232a40a943ef8732025408085c90b7a18740648bed19da0104160880f08d60ed45c08b0c829b0254058851304e2162c2cb849f029a095e1048a90829b025408085c90c3a33b419c880e818303040a6825707772a443168aeb054b33443a04257829a073e548862d15d619020a6c03f0182053412b876f039e211a12bc74b0ac20a943fc414d87de1d42060c03f0182053412b874f01e2208c14e87e9077608847178cd484af095c3a581cb0e65095e0a68561012a0e642d487e307f208262e3862c829b20b40a6873f03961dc20a6c3990b7e1faa060c03f01620a741a980c1053a04a423d89cb04ae11ac2368d2909e201545e382090416053449980950e5d11ee340838f01660e0c23d88230556139c664447b871e02cc1c184d709e211ec2ac821d1992152c32944e789e2373a1ddc221012a36fc15183790c9902c605886cc84ab0b0c409425384aa1dc2058c0b1007e094c1dd850f17d61b4c35884e70d25143e5f580d1150a143c0748531837e2b82287c0d10d8106d63658a910c5a2bac0da86c087770eec01f86cb152218dc2fc86d318ce13fe14186c089cf06fc27f43bb807e094c1dd86d30d962a4431b85f909ce1a4a0e9c56d0a66074c08244e7850a319a1ddce1500ee020427386d2862f1afc18b86b68437385403e8293017609c411e809d0a260644051821b0042385a129c68104a60eec01f83b10d8203a46078b2d0b8a2bac2788b1b0be21b4c14185650546166410e885084ab1ee471c884884a70eec01f82530e962a4431b85f90e821d441418c6684a71b2c30286c0839f03a46078cc10506159459685c50b922bac2f38b1b0c3a17c412a81cf04a50fbe412860510010eee058803f077603440df8681012a1ac4110853d054d0eee1dd83ef053a) (ReplayFast.packedGroup 6 0x2f141ef8b7116da0a7409180f301aa00140448269043a142415c855f0ada10d414d8a85019208643c440f3853a35445fe841e810b2db40478511010a2de463780d501e61e4c6bc8105104903264e6897703d226da042ca31075614445e283df16e22db414e81230f26021406a80891af209a428482b90ada10d414d89cd12ee26dc0f487e2810b0a740918b6d019235445fe814719160a6c4df820b13890126008806b002a01243648085020d00b6142802c810b1b345b6808f06760212083c0d5020d0416073843d1b7d03565b6851107be0eac29a8b7518d6159c18c81370aa616342408af701aa041420b40d584b22d2a024c0d502160544024814116da023c5bc81570d9a0a1418341578f9e1d441148c3c82832de4366871b0ef208bc1148db48093012425082850da5012602487990d9a2db40478163047628c416080a916f20eac1ef85130e361e2c1cf822f0b22314c31684950ab20cec307852d1b32332a024c23b16da02a451883df0756144c13f8a850ada09c42c88daf16c2314c557826104ce080c07a8049028206220a8c0d5021612ac3c8410b8a6a159c0858b6d15a6082c5c1410b95962dd413f888501ab035440c81078f2635e45b6808f0d9a20940df8e3481ab159c40c8b6d1706082c56a406b80d6004414e81251b4501ae008829d024a005403580d502ae1b2206ac0d50d261b240858595020d035636486d30a320eac29a8151178a03520abc23d0772146405385a701b231d40d94151875614542308552829b0cac618412f8a320eac30c8368819b08f428c80cc820f04bc0a38d7901ce10f40834147828e1d2a097cc510a5a041e41188250e96158430940e3897604ba06acb59165d01ae026851901c601ac026801101aa0544083874f1c1220b2083cb270756053206ac01100d601340a880d50a6a0eac0838ac90bae1d3a083c1070d9a0d943a0410781ce08bc2eb82b70c6209fc14086cd0c8e169426184ad1b3e1fd206ac1070e9e041c11786370bf21b3406a85ad0f99041e36681070a6a320c26184ad01aa1d1c39783350c96070469740d5847603520a8c7970e36041e28c83ab073e08bc3168aeb0c1e2c440a886cc81ab0eac29a85190ab2320c25f8d4f18c901ae026851900d60354071c23d0199035606a8d7901ce1b343a580b5037e0ff206ac0d5104614641d5874b0ff20a045a08ae30cbe174c0a3808f06d208740718ac51579035629a85190756320c05884ad09860f8406a40cd978e06ea058cd4f00f32ccc641406b80221e4a016c65d020e2bac1b78c268023005400880790d922fac05880570da61a0427f8b6d146200b404785111aa601ac10e8e20814b07cc3a440798022005403c86c902362c5203cc6d10022013400a8079002202c41d880cd014a1b4c2b086c109fe36c46f786c701d219d401f83711841033600880b1019a023c56385190d02024c35840cd8da61b0427f86cd16920f5422b40b18532003428c816b02a902961a18081196e12f203ccad70da21b240ba807907b619dc6168329068602c435886c50d8e1a04049822107460c04035827f014a01dc61885c70c2d02c61ed867701e2146454d8ac7071e02a4050841280f305d4364807907b60d4407886810d621b34049822100d609fc16284970d8e2134040866f18722a6405285f9071a0b6c1d185ad0c76141436286a7060a117a052c3db18722a6405982db019a13c460f85ba80f303c428c8ac701520284366841300f20e3c61282c50d8e0c1454d4011802a02c400880a50d961b245b6808f02c61b02052c01101621b2c36081590da1004600a8157002202ec3648b6d013e02940d44011853a1b245b68a3100220594016817882af072436586d108fe1b1c196815683931b443658681036b13ec11740238046104a058c015053a06d436480b10da506d60ba81b50da506ee28c80a70b4e08f470b82f30aa906d636585af0d9a1b041b286d083670bcc2ac41a981e2104a0bccc2506a505d671286d282cf027c052807882c70a0c2b28e1d169105662b082831c3a3342072c3c901ca36ea064cb6d146200b4288823b18a61552035cdb716260a8c1bc836d1799015e5b6851107be0d441f880f10ada03242c4848304d219ca008c3f107be03c41a8856d07b22db4518802d0a220eac13881d30b22028464b84831b5e2d9c20b805708b600442ac806b03f205620a6c751105a1b34117833b0c5a2bac3078b110299055e27d83fa8163159c29a83f106a20eac1ef851116da28c428d8bdf0b1a154c5a1820b05d202ec05841538be20a8a0a6cd5d09e2125c0a6857a82a30cec24b831b029b2d745e882c1156103563a5814701aa218442e87d70fb60cbc2d6849b086d051e11487c881ab044c3ea81bb01a9044e0df80d5854e13bc2f840c98ada38c2058c0270a6a313c5a5859d07560d441f88ad10aa6339c5aa824701da122a048c801144a1faa026c6c9002b0054367403f87ca31da01cc3c916d500ce07380e90f490056058803909c600cc00a869301ce0a14358837f0da2301c0e486c4802b138c0588039002a00cc01f804d0aee2a42026c03f050a039c3f1809901aa2f7427885c515d62ad42f88c9503920dbc324880f058211ac5868a9301e60a843e4403f807e1e4c54886370bf206ec153821f0ef900fe01f879702ce1de201fc57503b9))) (q (q (ReplayFast.packedGroup 6 0x1724160837900822cf43138ce107020e2c5bb844705f61b12054c56717e21072046c08d00910286023804d014202a42858ad70ef902a60508ad70f310286023829d0da62ba429b8120809f09c468e4047808e02dc36880a1008e02a42b080490a5e005c06a821d066e1e441cb84f3017a2b7c2f6808f0cda111c310835b0582013c16c878e81ab05643c840a98766011c00b80bb02362b5c02480a9043a037404780bd0fee30cc1418386817b0e5c279835e815305640a687f680b3012404a840a808f1b440238059015202f46ac86c106621b3205ec0e707d2012436986c1063e0f0418086c68153012402384f300b21b4c65980e70d9a12646cb857c80b301640508bef0d25028602381410d01023604a822d160e0de45d9405980b2011c00b8049002213cc3cc83b30176046c4f189cb1802149202cc047105a05043a8404d8092005c6fa86c8808f1b2400bc04d008e005c5bc86b0809b016405e804900b2013402380171b0a2fac34a40598092088c0268047002e2de414e805901ce02346ac8d7f09e209d459d408d80b201340a386e280b31a4c06a8016809b0124023801716f2013402c81570119016602384310da501363498ad7002f043405480a1009202a4116804702ca0a7402c804d002e2b8c3cc4017808e02a40868059053a05940268049074a08b45c2808f0f52323c00b4059808e04140b280590da504360b28d51008d02a6054816b021a06fc0a98740815302a40b5810d008e05945c2808f037e0fd438d416b808e059414e816b009a1d420b5c047020a059402c87508153011c082816507b60e9c28f8b4f170a02a41a883eb01e216442418673192d059635880490446004414e824909c104363668105809236ac023829d0026300c14e8011008e0414360814d0da504161d383db07fe361c009835107d603c42b68d5107b20924038812b021a0412044c0890f09058e28b83e082b3305402440b9894602e20a9c1a5009105365cb8048828706c467b414183060122089c39b0091042e5908048821318d402440118a7e004207dc43306c103d62158e4881e70e641ae40d7850e0dca064c32b1925022629f8786808f011c689406b845a1c6a023c6d100d6046c023808880d701ac368408d850a01242978cbf1b7e0a8c04785f31afa2b1a035c04700d6053404640a180920e6c360408d80d602343a080d700910236023875080d70a74009804902161a041d2822d011a15845dc89a709e209fc563808f014202a4078804918da02cc578806b0b75023602386d280cf0a7408440478da2011c033808d07b62eec2788cb308ee1b02046c067008e0a74046801280cf011c033804902ae050465986c080cf012402380670236009c1ed83a70a7e0a7403d8cb304ee2cbc534853908f9019e01383db0a7e0a74009806704ee09246c78a68817b0a140248223080e2a5c6d9808f0be60dbc56386271b85011e36686d1008e044c08d80898d260224369407b84461df2023c6d10226046c1ed804700f62eec278847680f701246d885f10d62363434940478d82044c05e80fb052a0f6c6de80a71a662eec2868521013a15cc1d380c916660bbc023807b01ea03ca07dc0a707b62eec2868521074e079c064c473052a01e420b838f0326037c10681fb04c102f614e80490a7e044c08d8153017a023c07d40bd87b636f41f58ac7028614e427480bd0191054e02481130a7e046c1ed80fb011e34cc5638143058213c429c804902ae320c26186c502a60b54363415784461ac207dc69301f61ac20a9c6c50d8e11241d0833305c1035e06b8c3282a30df4238414d80921b041cd86d2828f01246c68d890be213c4575889d158d05066d8828102a503ee07380fa82271b443668681009208b4089413797ce17d2064c0f5019103ee02484f5044603ec60f85cf0be2195433785448217012429f829d1b1e042612480ae820f012411684f504a2024c1df8c1f1b22195462440599a260f6c1d3835107d6159c02c851b094a317424181090b41023614c84bb19ca337c046410588a6137427e40f387b60d441f583d9021a09ac13380e383fe080456340d7963637ba06ac3db0699029610580a4819315cc14a824a815f09f453440a5841a2b1a044c0e7050a2c0c2b084f1158e023c56c40858a7a00c2035caeb162238b4577404d8a3e35245c280a907ba016429d8c9680930044367402d8602053200ac381071e039437a4011802a0044016804d00921b24042869300d613c45818088810b033407186d280d705ac64e855480930a741d88be5078e2fec00985b100d61e4402484f116062072024c81d1baa11e40248749164608a43e3406b853a0ec45f283c717f6004c40f404d805a0134008806b0d261b3404280899c461b42042c3db1c1a022436986b101ce2c0c23c80851b8d02261ed8e0d0a6a009c0448b350b39022664e8d54810b0a141ea867080d701340168011053a004a024c0a50cbe1d22016c01100d601240268b6d011e021406b808916f2035401680af01aa1faa044c0d714622db404783ab0a222f141ef8b71053a048c07980d5011209a428482b90ada10d414d8a850192197c39940d7820a2de406a877d015f2de4518851118de0c741d58bc507be2dc45b6829d015e09a406b850907860f4c1eb856d09da0a6c54280c8820b021451883ab0a22) (ReplayFast.packedGroup 6 0x25b4068c4f90eda1dda05fc775017a1dca05bc11d0e321cac69f87288107047433e40159a262ab408e83290e56127404180148167004436140af8846004408d8696815303fc24e8da8800b0014048c05d15f9020e24e830e80973484025403d807a03fa03dcadd1855005e113882a800b005c0028b6316da28c4288824116960c744e4406b80222022033c0111005018e292870515010186062822700c1013e1978308809b0e642df404b851a12ba024c11d1395007e57c85b51a161f2c03e801e808f13e456f40418022202a018c0110f1900b61d68062802f10243644011802e004401680c5009d004600b801100d5005601e80fc802300440168049045a005401881090c6e17e40208c030151010601881090c5a2bac0208cd1005a0124116880109fe2b92018c015008200b4024822d002e019c60187f90d9a03a42954015808200c4084862d15d6011c00a8cd10ffd0056084862f0c4e00b4024822d15ca09fc1d281410d92041400a4047805a012411680410062042431b85f9054e06e43168aeb053a09e40258cd1100202dc3ff4031805a031400b8031009a0dd44114031805a005c024807b109203440184041809200b411680c5002e0a741a980b30082035466480f90d920f7c079404181aa1b4427d8108806308b415185ef104a308c4114011808e010401880108083011c020801101ba0124016822d15ca12340484041808e020c008c017005a031414e8123009200440204083821218bc3138049005a08b4062801700220a741a980dd016637dc1248cc91be21b2427880f307be02ba023c02d053a011c13a8049018a034a033c02d002e020c0898824808f019c00b87e30b2a00b40628017053a041c08580bf021a06fc023410d805a031400b83a8817f1cb43db4067802e1f8c016809300ce01241168017053a338c20c86c907be1e4c0628353070602cc05f8bab19cd042e0168049074a031400b829d0cce02cc1a9879280cf0124016822d018a004403340b7809200b411681090c6e17e415381b90c5e189c3168b110c562c6c29780b7088e356a03dc02d022601ea07cc02d09e2147c15586c8802b00b4024822d15ca09fc084862d15d6031400b829d01f200542cf410589e214342908547171e2ccc2968d5e809b0a743fc872d009903e601680c5002e0a741e383d70dea03ce024802d045a0e0c05983e316a10376084862d15d600b4024822d018a005c14e8cd50216024c0598466809b0a7402640d789be1b32016c02d002e01aa054c459054d023627884f317761b22035c29d024a177a025cdb90d99011e3dc8bd90f6900b6340806b01aa00b40248b1d0d8100b602480f11c2a0a4c03e802d0ada023404e82710322099c0cf81ad0096011a046c02d021218bc3138049073a055c024852f08d213c43588c43011a1b22016c1090c5a2c443158b1b0c2a01241ce80a90da2027470a807708fe02ec2b08adf05be330c36481a905921b1401686c6816f154402440a980920a74149847f016e09f453c80a904460a7c35b86bd1492311c0e286b8816f0124054822304561a92054c0490d621994368406b8d020354369806b006204243168aeb016e1f02035c049008f18cc3534031821218dc2fc804902ae00c4023829d00d602a206ac0170d9502de05d809d05ca081c0d440a9821218b458880490d621b045d086d0811b38541d683df02ce2d42042c3c91a41020e00b87f880f7005c412406b84fa110a02cc98103d226ea027c29d0206013609185de808f300c3664041853a363c66e40178082039c02782850a62013400b86c9009e01040738103008e0a7403586dd180e016420186d70db20ca41618da701f901ae0738bd501ad013606a804c80b30d0c201404f80b206fc020804f0a9a1b0202cc6d30d9a01040818047053a100c19480170d92301c18f86c701ce03f418085cb0c220c2c16186c4809f011c026850b0da5013602686b08083013c0358041010a03cc34a404f808e013c0248041010a01ec020808500d601640248083008e09c400b86c9072e14bc01885f30c4e15242258779047229a202cc0470082021402c83dd053a14ec3c7408380820214041406b8082021434e8041010a023403583b3008e13541a180170d920d3c1f380490d361a5418080dc811b1b340208085008e013400b804f180e1e04054406b808202140238059011a02dc603806a816f1c84089879c811b016436680170d9201040428047009a301c390808d0efd016605b805880d71c9c08987a280b30104042804900b201ac0a640598082021400b86c90b2a1c745428058816f0b7400b86c900820214023804d0586068404a871904e223f453d408d8f6613c40464085808e2fac00b86c900921a041168095010a02da079c1bf02a502de3668047016e03cc60380f902261d1207cc047180e005c36480f9011a13c43d986d681f3011c60380d50ea503ce0238c07009a1ad206ec0e90cf102de02480b701d230cc5ea8674816f02dc00b86c90092037404a822d00e223fc45b820b11f5037634180d5809e011a05bc04d016e044c33f40b7808e005c364804d05861acc054cc0707ba15b403889071912362c2c440a1812a03e2020c04701421b4c0208beb0d25020e026877c8083011c00b8049053a1b2436080a90d0202541168c0f01e6020c60486930d9a)) (q (ReplayFast.packedGroup 6 0xa22027c04d00aa0054027869880ab02cc00b80310d92005411b803b04da013408f82ad00e2015407386c50586028448082870d05015634c80c10cf9013e05980171a261b241618015046e00ec12a403f85ce0c4201ac0b30122005a00ac01701660ec41f9804f006a01ec6178afd002a08dc02a803e80f700d402780b3023e017401f40559c22084c5fa855705ee318a01ac0b3002e0fcc02a8c2f1a26015c19486c900fe158403d84890cc6005401a843904da1b6203fc055002e2bf403f40558166017400b83f300f601fc244801500aa07b203fc3f3000a013400b80b304da00c407986c880f70fcc002804d009e02cc34e801704da00c436e81970d91019e073807a809f02cc00b8d03056601ca026c3f3000a005c05980671c5601340274067816604746818017076238a403884a70b6e02cc00b83b11c521b42027c5270691013600b80b3023a134a01dcc89166e1552018c0a50a3205ca00bc03107e603e400b8711002e1c4c2b0803107e600541368e190dbd00c600b806a803303a4050401787e6005400b82730165005e1f98015006209b400b871506ea1b8a00bc3f3002a00c4038826d002e1b2468980a5152a047400c807f0d1d005e1f98015006209b4038803b0ac202f460a84f31986023c04a821d172219b42e68621064e005c2538502807f129c03880d3121d005e15283b3023e005c68180dc807701c401d870d094e022201dc3f3002a00c41ab80710076047c11a8d0303a2020a01dc3f3002a00c4136835700e21a3c04a807f019622dc105808680630fcc00a801107d61bc4377852f00621b2455683a707b601340528329007e025c0278489092e1b9c334866b067e189c3238067074211242a184d909e202340dc8d49019e00ec06a403f955a0ca41ed83a70ac214bc1a183450dce019c18082d507420c4c256803f019e1aa45dd844d09e217b201fcaad068a02941ed83a7038a10945b084f1042617b46998447147d00c600886ef0ac20d3c1ab80bd1986305427980bf012a198c336821d04fe1a1458d86211bd630ec1938031095a1b940738c81007e1b9a00cc0e307b601340ef83a7155a0d5c47a88fb11b6043c23b89110426148469988b7059e00640e680c7110d043e55684f10a8235245638169121504364998e4b13c5042e28d82248213004442a41078a6a0ec40aa820d0ab5041607380b500a103e6139800481971b241f9811d020a032c07c41058e2a140435140f9812a02f4079c6a1032e1b82065c26d00090156047809505a61b22028c399177a0254065403b95660d4402a8051030e00ec0a8407f8dc201fc35040dd976a1a6206ac18d030a0bb422086fe81a302d40738b46819f1aa434280cf0dc9012604a8048817f0b3437740b786461be2056c4d10d9902a616186e4812f0044375400d998e0032037c1a703461aaa030c4290c01015e1d78404809b08441078dc080932e6c311861d0b9e19a407f83bf198500d604a80e91a0a19b42e680fe802f02ec60b40159a3a0016358801500ae1b2c00b8005006a1b2402686d0806b005c002827b00e2012200bc093018a018436480ad006a0e6406287e5015a024c2928097002e32f4414406180c2089c367406187b60e9c67d84e0802f005c0d5886280af0054008880704fa09d404980c500c22bf40908057015a0672030c0c504920184270406389d609ea023c4111c89005600a86ca807b039c291401b875a2f9c0bb801a802b1b4c0598015007a13ac68e403d92a601ba002c953000900d602e8932802b005401e80630d62047c6178329162a1b24121809901ce01c401a84a7008e022624d890e808f02a4386403580e207d46818035008e07444834047869e158465e8047072a198c01f86f280c72a5403885250e0a244201ec0e7007a148c39e403d807a01c447f827b00c6012643383b107d60f6c09b8b1519f6236c15a88fb03c223c447a847504ba36bc2ee403d8e66035403881371a2623fc46d82b3056a23ec47881ef08ea03d44884015802a254c01e871909d6012201ec03d002901be0318d1300e2017447f403d92a600f4031c6c9015a02640ce403d92a60e9c714867c802b005454a803d00c601bc3be406380c6131c253849b0d92149405b808901a102de26384a70936194413d8cd714fd018e08f8063048601bc3c18d030f0201c4041c035120d01be08f8c2f04861944037827b094e137415f40638106194413d80628107149405b403d952a020c01e406f823e0bc41e482430176194457c87cb081a043c13d806f033606c446b40838da2131c25386c9013213e424c8083048625ac5458a7519e204fc25a8a14810714944b4806f121900f654a86c9023e00f404182430a521ef4681807108421eb2041c6c90a4a020c05bc08900e22442041c65104f620a427b8a80807b2a543648099023e158465e8047017a0db41ca86630cda2c6c2e6859904fe020c6178329093a00f2041c11f081a1eec68187aa802b005436480ad016e02fc253808313ba034e24d849d0ee902fe03888ff116e09ec04c873d0e32158408e828b19ea340c0fa80770cc61cd41278736816f1b240568525016e034c25380bf0e7a1cec39c849b09e60346038890c817f129c04c80d1017e126c4b440d38a4a02b43648d0301a61cf439d87351ad22bd416c40d58d92149405680d38132) (q (ReplayFast.packedGroup 6 0x6d43a140018022004c13680010075004e000800d00062002000c0110ac200cc000826d00261bb2000c00d0fe6000400c8119002900660da800d0d05004e00083ab002603c400c80bb047a027405385a70046037a00cc013000a09b409485de8027000400b800d0fe6146411b8b230aaa118423580cd0a3208dc568852d075602e45e38683073e08bc5bd862d04fe2bac58880e5109a044408b8495056a00bc02d8025025d000600c80010d9209b42b083930b8213cc4044001803209e400686c9007e0464548862d15d62c4442681010002023c0098d0a807f0e4c2b08a910b8218b42798aeb0c821d6a00cc01700321b0c11e85b88033003400c86c9152218b457586410e8500ee001880c801b09340068278806f0114692815a806308441078bf5178e060470b400d801a000c369400d801a2fe4349402f88ea23c2013c8f100da236a006c027046a093405d8119001a1b24548862d162221340008d0b051a12bc0d680a30051009e41a8680802f001400b8823004e000c00b80051049009e00b8041002e007670d801c802f1b4400880170d86006613686c0802f005c36180270d9a006401780cd0d920e4c1e7402f9a0a19b45a68bf9045e1c6a00cc6cd005e033400c402f91121a02013c0030d9a009c066802e804f22243a84019870a1b2200bc003002e0064366826d1002158401886de8033000c366880d1012158401840178d9e0e74272401581761142006c0bb089d000e008800d002e00dc001400d8092000c1bb803b003209e442b80150fa206f40248003047a0ee429a8c83001a12b426185170212156419a864b195d006613c80490a6a000c11e83b91906003426185170ab21194213833d0b4e00fc1c9884e802b005429a80030772058c13c800d8a6a01e428380b08007015c00c8dd70006015c00c823715aa1b24136804d001a009c2f284ad0a6a0a3c2cf8cad000a0144021875d009e1d62028c0530b55010e1c983f70c5a2bac021804f13b61e9a027c34b037a013a021c9db0f45000e0218057009a003400c80050e96179426084bf046e2b54364826d000a2cc4411834b0d9a12640de85e517be15541da800300c2014415a806f1386262c0a5897a80a3001452189f702be04143c9404380ae006411b8ad500861d3c017c02f0d91010e02b80190a6a0a3c2cf823715aa1b24026800d005e1e5c3e6805301d602d4408804300a100be02a861a801b015c00c8535051e167c1eb85e5097e130411b826d009a00bc02983910706045c0a18b3100320ad414785e5001a000c030807100bd00be147817b005d015e00288070e8606d4405404f94a228ac697404980922022026c04d009e006202acb111a0a1b32027c28f0801013613c860b0029012629f80158022005400b880a802b004400b8015101100fe24e83f70c5a183c5888c7c802b005401f4041802200ea01fc011002e00ee0028806806b023c0538b7d0d91005e368801704da0dd436f401784da005a018c499006100ce24e80319b0218d2013c0050ff10076002826d0ff1006600c868d003209b43478015000a0dd43ab401984da006400e80050e121b7c1cf80e919a2178457587010c5a2f0405b81c70605007600c8711003209b4002870b0e12222436f401984da1b4400bc00506ea1b6c00ac4fb0c69004e0d68028800b02cc002805d0bbd001600286cd093601c400284a7121d00160028027002a00cc07380310032004c00e86c9069e09cc1368005063e005c01a875b0eca1ddc01d87628067005400c8013003a1b241a7827304da0014304831f0f4a00cc3df80170f5e1eac01dc563093a0cac14440318032004c00e86c9069e09cc1368005063e025401880e702de034403f80ff09e208742e28d55002e216c41b863910b100c600a801900260074364826d000a1824019801701421eaa00cc013003a1b241398005002e006401a831f0e9e1a24064868680330064073807f1732204200ec03b0025006630480490d41005e00e8d0280270014009803104f2301c2b4806a8027001401882790ace301c00b86c9006209e40028c0700260c7c00880190206039c20e83b309aa0ca407e85cb0c2220140548aa0803300440578c030e3d004e0088005002609e42b38c07002e1b2436a80190dc9004e062800504e2004c3648049008100ee0028d13074e0f6c15a84bb179235ac2128d1e80270f6c14b8012802b00141d88015020d00d608f809a804f009c0188bc904e9007633b83c7000a0d141d782b5055a167c258838b08c60072018ccb30009005e1d3851f021500561b18af3041a07dc5aa400587e600140598017046e00ec0188d130d9230bc1948015006a0134351807f0e2a00fc348403b87e6001401880b304da005c68986c9069e30bc1948015006a013435187150dfa1b8c073849d00ae158c144870280630fcc002803b0166047c00a801700621b240d080950d2100ee05982b3023e005401a804d002e015402786a30e2a1bf438786910d7e024c033807706421c0c19783010075015605982ad0566005401a804d002e09b4038804f094e1a8c413849b176a240a027c0730df900561f98015000900ee0808c551b91005600a8035002e02cc11b803100761b241a78055009e340403d407f81ce028203dc0e7185e0ca403d84a700e2140c37d407b83ea1bec3798561093a) (ReplayFast.packedGroup 6 0x1a3a01c42ef8003056a001c00040038bbe0014004400191e206e423a8031121e23fc000802900062f9c488800d0016241c09c8411085227cc48588f503ca23ec01d816d006a221a005c0290056002a006c029000204c4251800b829e007a004c011001a0492003c5df00e2347415988fb000e002c68e8001027200242ef805d008e030c014807103b200b2005c42f000f001c03880270bbe01c415a88fe800f121c2ef80711a3a0acc02e8075095210bc47f80290032096c163400399e200040018015000e08146e880290026132c0238024800f005400b800b003a00045f38cf11a6a0f2400d8003002608747208021099604d4014846d03162afc007821d000d005600e80030026087472080210002132c09a802919e2160c00a8abf001e12440114015802a16142bf85830006004c00084cb19e22afc10e8029001e00bc12f83d910f2078c43540158b06007409a8015096e002a017c87703c621a200ec003002633c400e8029006625aa012c02f1169001e0b880248007001c24a80130002132c0148cf108662afc00140079c82001c0b080130002132c6788029005b23d40f188b6802700042658e41004204d4009802d02da05fc443800117ce243c4858907006b04ec46e403191d20664487402d8002132c47d402380462bb2012c1af006e035a00dc02d026a00d401240138b06004c018801b006b160c1e3801700320ab403a8abf04d500c60168025026900b62c184a6804b160c00e803104820092009c3c90026160c00dc04701f5004e00d8e410012001c016825f01ee0064146805d00260522016c001099634e41598e3e80370004265801b0082001400a812304be38fa00dc001005a0f2400d84cb0ece098c0208005024a38fa016c3c900022f9c265813519e234d401e802d048a09040208035000a00e201ac041000a137c01f8034808303c400a403f87ae0f341e883c904be28ca01cc123007100b60458e41004200042658135005233c469c818b04c606bc20a8037005a374201ec54f08da34e4005825f002900ee0be83ca801b0034374403980520044157892d125e02b44934037806e00e45218a3b03c6252201cc0390076078c4a584c9128d00ee52084c9148900e651e84c9147100de01b84cd09a2259452e81e314e100de537803703c6258c2678966806f296c2678a5e806b049c71f402d831e1b32014c0010d61007e47a88b703d62442001c01f11c2078c0018942803f07540cc81e311d5002e00f800a802704d40b682f504823904004800719e2000455b8195091e00a461a8585025603dc1bd400f9a7223cc0f1802c8017003c00589dc801f004c007800b00020acc00f8a75006625ac67885c3151610440f28a8f14c100ce00081f11516132c487402f83c623ca016c1d51289004e00586cd0112003c0098001099632842078411046610a4366849b001629d454582311512150435d401f89361b32007c00b00e200b2005c4a70002003c364800b01862f9c02e85830219002e00786c90002136c67f81d7094e13ac2c185870b0204b401784871a4e12946a6800b00ca02ac216859305620aa417a8145036e131400f83ed00d100be038800109b633fc0eb84a709d6160c019400f80e2129c2c385830b02003c06d8673090e00bc00084db19fe075c01984ea801f129c2c38583005e000426d8cff03ae13ac00783251a4e00ce16382b1004d00be0618dc0805b00bc15a88ce804b057400c402388ba214a00fc88311020d64436400d816600cc00686510d810036019800d0c4a0f5c5e48033001a007c11a86b1047e08740708c850d9a1b3c35386d1089613d421f401f8066046405d800d05220454312801f0d6200dc01686c8803f00cc006862501da038464281190ca200d406c8025004200ea006c0330ca20464006801f043a08fc020803f00860e7431a862d0c5e1154313802317961b2401c8469100100e61ef83ad09e20d9c5a5809f007a0162011c043043a19443f7846909e216d401180388087090c32886de807f0104019800d0ca2010c01f8800808700cc3288041003e090c00681190176212c3f681cb0d9200ec04285b48083007c00680410d6200cc3288119017600dc36489cb07be34841548133087501060198119017616d41e48041008618d43178627073a0034019801f043a37dc2a385b50792046405d804b19d1010e019801f0486003408c80bb0b6a0f243f38041806e012c364401f806616e400f400d803e0034019403f8ffe2ec43ee403b851a03ba01ac6cf006a1b4200fc28d0066007c11f81c302320af200fc28d006600ec00f86a70d9a046405d8a010b1e04541e48077010201f432b8d210d920c5c04c8b930d9d00f610a831d0056253a01dc033046a046400082ba803f007c019c681045e00cc0498208806700cc358403781320b42019c0011a3900c60008ac0804b000410b40238002018a00ec00101e90066000827a802f000413e4015800209d2009c0010909000e1db83468003004400082730d85000636880130006001400088248027000402080010039003611a85b88003004400180010de2000c006800104da1b8a000c03d0022004c000826d0f19004e00880130002003400b803d0ac21e6c11a80330f4a0ee40668031027a1b241c985c109e22c8c3bd81c7006d004e008801904da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19482 : (runProg 6 (evenMask 217) (s19482,get4 s19482 0) p19482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h72 h78 h87 h91 h102 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4001 u8 8) u27 27) u72 72) u91 91)
  have u81 := (R (R (R (R Z4002 u8 8) u27 27) u72 72) u91 91)
  have u33 := (R (R (R (R Z4003 u8 8) u27 27) u72 72) u91 91)
  have u97 := (R (R (R (R Z4004 u8 8) u27 27) u72 72) u91 91)
  have u14 := (R (R (R (R (R Z4756 u8 8) u27 27) u72 72) u78 78) u91 91)
  have u38 := (R (R (R (R (R Z4841 u8 8) u27 27) u72 72) u91 91) u102 102)
  have u6 := (R u38 (R u22 (R u14 Z267 14) 22) 38)
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have good : Claims4 f s19482 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5662 u27 27) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1340,Z7442,Z1340,Z1340⟩,(R Z2484 u128 128),Z3637⟩,⟨⟨(R u87 Z346 87),(R (R Z6650 u64 64) u128 128),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1575,(R (R (R Z7796 u30 30) u64 64) u128 128),Z1575,Z1575⟩,(R u113 Z2708 113),(R (R (R (R Z4739 u8 8) u27 27) u72 72) u91 91)⟩,⟨⟨(R (R (R (R u14 (R Z697 u6 6) 14) u16 16) u30 30) u46 46),(R Z7009 u6 6),(R (R (R (R u14 (R Z697 u6 6) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z697 u6 6) 14) u16 16) u30 30) u46 46)⟩,(R u45 (R u38 Z1892 38) 45),Z2972,(R (R Z4886 u8 8) u72 72)⟩,⟨⟨Z1031,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1031,Z1031⟩,(R u107 Z2229 107),Z3193,Z5241⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5699 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1425,(R (R Z7530 u64 64) u128 128),Z1425,Z1425⟩,(R u49 Z2530 49),Z3713⟩,⟨⟨Z495,(R Z6809 u30 30),Z495,Z495⟩,(R (R Z1647 u30 30) u64 64),Z2771,(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z7173 u16 16),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,Z2044,Z2992,Z4928⟩,⟨⟨(R u87 Z1178 87),(R Z7332 u16 16),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u43 Z2250 43),(R Z3261 u128 128),Z5263⟩⟩,⟨⟨⟨Z141,Z5740,Z141,Z141⟩,⟨Z1457,Z7647,Z1457,Z1457⟩,(R u113 Z2605 113),Z3799⟩,⟨⟨(R u107 Z556 107),(R (R Z6921 u6 6) u16 16),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1731,(R u87 Z2831 87),(R (R (R (R Z4838 u8 8) u27 27) u72 72) u91 91)⟩,⟨⟨(R u87 Z968 87),(R Z7206 u30 30),(R u87 Z968 87),(R u87 Z968 87)⟩,Z2081,Z3067,(R (R Z4991 u27 27) u91 91)⟩,⟨⟨Z1219,(R Z7360 u16 16),Z1219,Z1219⟩,(R (R u45 Z2312 45) u46 46),Z3437,(R (R Z5340 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1513,(R (R Z7729 u64 64) u128 128),Z1513,Z1513⟩,Z2665,Z3868⟩,⟨⟨Z616,(R Z6960 u6 6),Z616,Z616⟩,Z1858,(R Z2890 u128 128),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z1004,(R (R Z7271 u64 64) u128 128),Z1004,Z1004⟩,Z2195,(R u45 Z3108 45),Z5024⟩,⟨⟨Z1309,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1309,Z1309⟩,(R (R Z2381 u78 78) u102 102),Z3566,(R (R Z5592 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5669 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1344,Z7451,Z1344,Z1344⟩,(R u49 Z2496 49),Z3654⟩,⟨⟨(R u65 Z440 65),(R Z6732 u16 16),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1600 87),(R (R Z7845 u64 64) u128 128),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u113 Z2718 113),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z753,(R (R (R Z7026 u6 6) u64 64) u128 128),Z753,Z753⟩,(R (R u38 Z1964 38) u46 46),Z2978,(R (R Z4895 u8 8) u72 72)⟩,⟨⟨Z1039,(R Z7310 u16 16),Z1039,Z1039⟩,(R u107 Z2236 107),(R Z3205 u128 128),Z5246⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5705 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1430,(R (R Z7577 u64 64) u128 128),Z1430,Z1430⟩,(R u113 Z2552 113),Z3756⟩,⟨⟨Z505,(R Z6848 u30 30),Z505,Z505⟩,Z1652,(R (R Z2785 u86 86) u102 102),(R (R Z4789 u8 8) u72 72)⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z7177 u16 16),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,Z2049,Z2997,Z4934⟩,⟨⟨(R u87 Z1183 87),(R Z7338 u16 16),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u107 Z2270 107),Z3318,Z5267⟩⟩,⟨⟨⟨Z177,Z5746,Z177,Z177⟩,⟨(R Z1462 u91 91),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z1462 u91 91),(R Z1462 u91 91)⟩,Z2645,Z3830⟩,⟨⟨(R Z586 u16 16),(R (R Z6927 u6 6) u16 16),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1772,Z2841,(R (R (R (R Z4843 u8 8) u27 27) u72 72) u91 91)⟩,⟨⟨Z990,Z7234,Z990,Z990⟩,(R (R Z2098 u72 72) u102 102),(R Z3077 u64 64),(R (R Z4996 u27 27) u91 91)⟩,⟨⟨Z1245,(R (R Z7368 u16 16) u30 30),Z1245,Z1245⟩,(R u109 Z2317 109),Z3454,(R (R Z5358 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6218,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1517,(R (R (R Z7740 u30 30) u64 64) u128 128),Z1517,Z1517⟩,Z2670,Z3876⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R (R Z6970 u6 6) u64 64) u128 128),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,Z1866,(R u113 Z2928 113),(R (R Z4863 u8 8) u72 72)⟩,⟨⟨Z1009,Z7288,Z1009,Z1009⟩,Z2205,(R u109 Z3137 109),Z5043⟩,⟨⟨Z1316,Z7406,Z1316,Z1316⟩,(R u45 (R u43 Z2395 43) 45),Z3591,(R (R Z5596 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5678 u27 27) u91 91),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1351,(R (R Z7467 u64 64) u128 128),Z1351,Z1351⟩,(R u113 Z2508 113),Z3675⟩,⟨⟨(R u14 Z466 14),(R Z6765 u16 16),(R u14 Z466 14),(R u14 Z466 14)⟩,Z1608,(R u113 Z2726 113),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨Z773,(R (R (R Z7036 u6 6) u64 64) u128 128),Z773,Z773⟩,(R (R u38 (R Z1969 u6 6) 38) u46 46),Z2984,(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R u87 Z1082 87),(R Z7320 u16 16),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u107 Z2241 107),Z3209,(R (R Z5252 u27 27) u91 91)⟩⟩,⟨⟨⟨Z87,Z5719,Z87,Z87⟩,⟨(R Z1437 u27 27),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z1437 u27 27),(R Z1437 u27 27)⟩,(R u113 Z2556 113),Z3761⟩,⟨⟨(R Z511 u78 78),(R Z6904 u6 6),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1662,Z2815,(R (R (R (R Z4826 u8 8) u27 27) u72 72) u91 91)⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R Z7186 u16 16),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,Z2054,(R u43 Z3016 43),Z4943⟩,⟨⟨(R u87 Z1188 87),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u107 Z2274 107),Z3351,Z5300⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5757,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1478,Z7695,Z1478,Z1478⟩,Z2651,Z3847⟩,⟨⟨(R Z591 u16 16),(R Z6933 u6 6),(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z1781 u97 97),Z2853,(R (R (R (R Z4847 u8 8) u27 27) u72 72) u91 91)⟩,⟨⟨Z994,(R Z7239 u30 30),Z994,Z994⟩,(R u109 (R u107 Z2129 107) 109),Z3098,(R (R Z5001 u27 27) u91 91)⟩,⟨⟨Z1286,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1286,Z1286⟩,(R u109 Z2324 109),Z3460,Z5380⟩⟩,⟨⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R Z6348 u64 64) u128 128),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1552,Z7760,Z1552,Z1552⟩,Z2675,Z3880⟩,⟨⟨(R u109 Z660 109),(R (R (R Z6981 u6 6) u64 64) u128 128),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1877,Z2946,(R (R Z4867 u8 8) u72 72)⟩,⟨⟨Z1019,(R Z7294 u16 16),Z1019,Z1019⟩,(R u43 Z2217 43),(R u109 Z3145 109),Z5050⟩,⟨⟨Z1323,Z7423,Z1323,Z1323⟩,(R u109 (R u107 Z2421 107) 109),Z3615,Z5640⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5693 u27 27) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1357,Z7502,Z1357,Z1357⟩,(R u49 Z2523 49),Z3684⟩,⟨⟨(R u14 Z478 14),(R Z6774 u16 16),(R u14 Z478 14),(R u14 Z478 14)⟩,(R u87 Z1618 87),(R u22 Z2749 22),(R (R Z4775 u8 8) u72 72)⟩,⟨⟨Z809,(R Z7055 u16 16),Z809,Z809⟩,Z2021,Z2988,Z4924⟩,⟨⟨(R u22 Z1099 22),(R Z7325 u16 16),(R u22 Z1099 22),(R u22 Z1099 22)⟩,(R u43 Z2246 43),(R Z3234 u64 64),(R (R Z5257 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5733,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1453,Z7638,Z1453,Z1453⟩,(R u49 Z2579 49),Z3765⟩,⟨⟨(R u107 Z542 107),(R (R Z6917 u6 6) u16 16),(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z1673 u128 128),Z2821,(R (R Z4834 u8 8) u72 72)⟩,⟨⟨(R (R Z934 u81 81) u86 86),Z7192,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,(R u38 Z2061 38),(R u107 Z3037 107),Z4987⟩,⟨⟨Z1201,(R Z7351 u16 16),Z1201,Z1201⟩,(R u107 Z2278 107),Z3432,Z5306⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5799,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1493,(R (R (R Z7704 u30 30) u64 64) u128 128),Z1493,Z1493⟩,Z2659,Z3861⟩,⟨⟨Z612,(R Z6942 u6 6),Z612,Z612⟩,(R u107 Z1819 107),(R Z2866 u64 64),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z1000,(R (R Z7256 u64 64) u128 128),Z1000,Z1000⟩,Z2175,Z3102,Z5008⟩,⟨⟨(R (R Z1304 u81 81) u91 91),(R Z7392 u16 16),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,(R u109 Z2328 109),Z3498,Z5412⟩⟩,⟨⟨⟨(R u87 Z340 87),Z6520,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1569 u78 78) u86 86),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R Z1569 u78 78) u86 86),(R (R Z1569 u78 78) u86 86)⟩,Z2679,Z3885⟩,⟨⟨(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46),(R Z6997 u6 6),(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46)⟩,Z1884,Z2965,(R (R Z4873 u8 8) u72 72)⟩,⟨⟨Z1027,(R Z7300 u16 16),Z1027,Z1027⟩,(R u43 Z2224 43),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z5196 u27 27) u91 91)⟩,⟨⟨Z1336,(R (R Z7433 u64 64) u128 128),Z1336,Z1336⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3619,(R (R Z5658 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5663 u27 27) u91 91),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1341,(R (R Z7443 u64 64) u128 128),Z1341,Z1341⟩,(R Z2485 u128 128),Z3639⟩,⟨⟨(R u1 Z414 1),(R (R Z6710 u64 64) u128 128),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1576,(R (R Z7802 u64 64) u128 128),Z1576,Z1576⟩,(R u113 Z2712 113),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z724,(R Z7012 u6 6),Z724,Z724⟩,(R u109 Z1930 109),Z2973,(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z1032,(R Z7307 u16 16),Z1032,Z1032⟩,(R u107 Z2230 107),Z3202,Z5243⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5700 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1426,(R (R Z7545 u64 64) u128 128),Z1426,Z1426⟩,(R u113 Z2549 113),Z3715⟩,⟨⟨Z499,(R (R Z6828 u64 64) u128 128),Z499,Z499⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z2782 u86 86),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R Z826 u78 78),(R Z7174 u16 16),(R Z826 u78 78),(R Z826 u78 78)⟩,Z2046,Z2994,Z4931⟩,⟨⟨(R u87 Z1179 87),(R Z7333 u16 16),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u43 Z2251 43),(R Z3262 u128 128),Z5264⟩⟩,⟨⟨⟨Z161,Z5743,Z161,Z161⟩,⟨Z1458,Z7648,Z1458,Z1458⟩,(R u113 Z2613 113),Z3800⟩,⟨⟨(R Z559 u91 91),(R (R Z6922 u6 6) u16 16),(R Z559 u91 91),(R Z559 u91 91)⟩,(R u38 Z1742 38),(R u87 Z2833 87),(R (R (R (R Z4839 u8 8) u27 27) u72 72) u91 91)⟩,⟨⟨(R u87 Z969 87),Z7215,(R u87 Z969 87),(R u87 Z969 87)⟩,Z2083,(R Z3073 u64 64),(R (R Z4992 u27 27) u91 91)⟩,⟨⟨(R u87 Z1232 87),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u109 Z2313 109),Z3439,Z5348⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5872,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1514,(R (R Z7732 u64 64) u128 128),Z1514,Z1514⟩,Z2666,Z3873⟩,⟨⟨Z617,(R Z6961 u6 6),Z617,Z617⟩,Z1859,(R Z2891 u128 128),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z1006,Z7283,Z1006,Z1006⟩,Z2202,(R u45 Z3115 45),Z5026⟩,⟨⟨Z1310,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1310,Z1310⟩,(R u45 (R u43 Z2383 43) 45),Z3569,(R (R Z5593 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5670 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1345,(R (R Z7452 u64 64) u128 128),Z1345,Z1345⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3656⟩,⟨⟨(R u65 Z449 65),(R Z6748 u16 16),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1601,(R (R Z7851 u64 64) u128 128),Z1601,Z1601⟩,(R u113 Z2719 113),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z756,(R (R (R Z7030 u6 6) u64 64) u128 128),Z756,Z756⟩,(R (R u38 (R Z1965 u6 6) 38) u46 46),Z2979,(R (R Z4898 u8 8) u72 72)⟩,⟨⟨Z1040,(R Z7316 u16 16),Z1040,Z1040⟩,(R u107 Z2238 107),(R Z3206 u128 128),(R (R Z5247 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5706 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1431,Z7584,Z1431,Z1431⟩,(R u113 Z2553 113),Z3758⟩,⟨⟨(R Z506 u78 78),(R (R Z6862 u64 64) u128 128),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1653,(R (R Z2786 u86 86) u102 102),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨Z883,(R Z7178 u16 16),Z883,Z883⟩,(R u38 Z2050 38),Z2998,Z4935⟩,⟨⟨(R u87 Z1184 87),(R Z7339 u16 16),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u107 Z2271 107),Z3326,Z5282⟩⟩,⟨⟨⟨Z181,Z5750,Z181,Z181⟩,⟨(R Z1463 u91 91),(R (R Z7666 u64 64) u128 128),(R Z1463 u91 91),(R Z1463 u91 91)⟩,Z2646,Z3831⟩,⟨⟨(R Z587 u16 16),(R (R Z6928 u6 6) u16 16),(R Z587 u16 16),(R Z587 u16 16)⟩,(R (R Z1778 u97 97) u102 102),Z2843,(R (R (R (R Z4844 u8 8) u27 27) u72 72) u91 91)⟩,⟨⟨Z991,Z7235,Z991,Z991⟩,(R (R Z2099 u72 72) u102 102),(R Z3078 u64 64),(R (R Z4997 u27 27) u91 91)⟩,⟨⟨Z1254,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z1254,Z1254⟩,(R u109 Z2320 109),Z3455,(R (R Z5360 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6220,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1518,(R (R Z7747 u64 64) u128 128),Z1518,Z1518⟩,Z2671,Z3877⟩,⟨⟨(R u45 Z634 45),(R Z6971 u6 6),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1869,(R u113 Z2934 113),(R (R Z4864 u8 8) u72 72)⟩,⟨⟨Z1016,(R (R Z7289 u64 64) u128 128),Z1016,Z1016⟩,Z2206,(R u109 Z3139 109),Z5044⟩,⟨⟨Z1317,(R (R Z7410 u64 64) u128 128),Z1317,Z1317⟩,(R u109 (R u107 Z2409 107) 109),Z3595,(R (R Z5597 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5679 u27 27) u91 91),Z35,Z35⟩,⟨Z1352,(R (R Z7478 u64 64) u128 128),Z1352,Z1352⟩,(R u113 Z2511 113),Z3677⟩,⟨⟨(R u14 Z471 14),(R Z6766 u16 16),(R u14 Z471 14),(R u14 Z471 14)⟩,(R u87 Z1612 87),Z2731,(R (R (R (R Z4772 u8 8) u27 27) u72 72) u91 91)⟩,⟨⟨Z774,(R Z7037 u16 16),Z774,Z774⟩,Z2017,Z2985,(R (R Z4902 u8 8) u72 72)⟩,⟨⟨(R u87 Z1083 87),(R Z7321 u16 16),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u43 Z2243 43),(R Z3210 u128 128),(R (R Z5253 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5720,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1450,(R (R Z7611 u64 64) u128 128),Z1450,Z1450⟩,(R u113 Z2557 113),Z3762⟩,⟨⟨Z512,(R Z6905 u6 6),Z512,Z512⟩,Z1663,(R u87 Z2817 87),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R (R (R Z7187 u16 16) u64 64) u128 128),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,Z2055,(R u107 Z3028 107),(R (R Z4979 u27 27) u91 91)⟩,⟨⟨(R u87 Z1190 87),(R Z7343 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u107 Z2275 107),Z3357,Z5301⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5770,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1489 u30 30),(R (R Z7696 u64 64) u128 128),(R Z1489 u30 30),(R Z1489 u30 30)⟩,Z2652,Z3848⟩,⟨⟨Z592,(R Z6934 u6 6),Z592,Z592⟩,(R (R Z1782 u97 97) u102 102),Z2859,(R (R (R (R Z4848 u8 8) u27 27) u72 72) u91 91)⟩,⟨⟨Z996,Z7246,Z996,Z996⟩,(R u109 (R u107 Z2140 107) 109),(R Z3099 u128 128),Z5003⟩,⟨⟨Z1287,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1287,Z1287⟩,(R u109 Z2325 109),Z3462,Z5404⟩⟩,⟨⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z6452,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1558,Z7763,Z1558,Z1558⟩,Z2676,Z3881⟩,⟨⟨(R u109 Z663 109),(R Z6988 u6 6),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1879,Z2958,(R (R Z4869 u8 8) u72 72)⟩,⟨⟨Z1021,(R Z7295 u16 16),Z1021,Z1021⟩,(R u43 Z2221 43),(R u109 Z3147 109),Z5051⟩,⟨⟨Z1327,Z7424,Z1327,Z1327⟩,Z2435,Z3616,(R (R Z5653 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5695 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1359,Z7507,Z1359,Z1359⟩,(R u49 Z2524 49),Z3708⟩,⟨⟨Z483,(R Z6777 u16 16),Z483,Z483⟩,(R Z1621 u91 91),(R u38 (R u22 Z2750 22) 38),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨Z810,(R Z7056 u16 16),Z810,Z810⟩,Z2038,Z2989,(R (R Z4925 u27 27) u91 91)⟩,⟨⟨(R u22 Z1102 22),(R Z7327 u16 16),(R u22 Z1102 22),(R u22 Z1102 22)⟩,(R u43 Z2247 43),(R Z3235 u64 64),Z5258⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5734,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1454,Z7639,Z1454,Z1454⟩,(R u113 Z2602 113),Z3767⟩,⟨⟨(R u107 Z545 107),(R (R Z6918 u6 6) u16 16),(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1674 u128 128),(R u87 Z2822 87),(R (R Z4835 u8 8) u72 72)⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R Z7193 u30 30),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,(R u38 Z2063 38),(R u107 Z3042 107),Z4988⟩,⟨⟨(R u22 Z1212 22),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u22 Z1212 22),(R u22 Z1212 22)⟩,(R u45 Z2309 45),Z3433,Z5307⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5814,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1497,Z7723,Z1497,Z1497⟩,Z2662,Z3862⟩,⟨⟨Z613,(R (R (R Z6945 u6 6) u64 64) u128 128),Z613,Z613⟩,(R Z1833 u97 97),Z2867,(R (R Z4854 u8 8) u72 72)⟩,⟨⟨Z1001,(R Z7260 u30 30),Z1001,Z1001⟩,(R Z2176 u46 46),(R Z3103 u128 128),Z5009⟩,⟨⟨(R Z1305 u81 81),(R Z7393 u16 16),(R Z1305 u81 81),(R Z1305 u81 81)⟩,(R u109 Z2356 109),Z3506,Z5413⟩⟩,⟨⟨⟨(R u87 Z342 87),(R (R Z6530 u64 64) u128 128),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1570 u78 78) u86 86),(R (R (R Z7781 u30 30) u64 64) u128 128),(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,Z2680,Z3886⟩,⟨⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R (R Z7000 u6 6) u64 64) u128 128),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46)⟩,Z1887,Z2968,(R (R Z4874 u8 8) u72 72)⟩,⟨⟨Z1028,(R Z7303 u16 16),Z1028,Z1028⟩,(R u107 Z2226 107),(R (R (R Z3182 u30 30) u46 46) u64 64),Z5197⟩,⟨⟨Z1337,Z7434,Z1337,Z1337⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3620,(R (R Z5659 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5665 u27 27) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1342,(R Z7444 u30 30),Z1342,Z1342⟩,(R Z2486 u128 128),Z3641⟩,⟨⟨(R u65 Z434 65),(R (R Z6715 u6 6) u16 16),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1582,(R (R Z7814 u64 64) u128 128),Z1582,Z1582⟩,(R u113 Z2713 113),(R (R Z4741 u8 8) u72 72)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z7015 u6 6) u64 64) u128 128),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u109 Z1931 109),Z2975,(R (R Z4891 u8 8) u72 72)⟩,⟨⟨Z1036,(R Z7308 u16 16),Z1036,Z1036⟩,(R u107 Z2233 107),Z3203,Z5244⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5701 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1428,Z7567,Z1428,Z1428⟩,(R u113 Z2550 113),Z3733⟩,⟨⟨Z500,(R Z6830 u30 30),Z500,Z500⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z2783 u86 86) u102 102),(R (R Z4786 u8 8) u72 72)⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z7175 u16 16),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,Z2047,Z2995,Z4932⟩,⟨⟨(R u87 Z1180 87),(R (R Z7334 u16 16) u30 30),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u43 Z2252 43),Z3263,Z5265⟩⟩,⟨⟨⟨Z165,Z5744,Z165,Z165⟩,⟨Z1459,Z7649,Z1459,Z1459⟩,Z2626,Z3823⟩,⟨⟨Z565,(R (R (R Z6923 u6 6) u16 16) u30 30),Z565,Z565⟩,(R Z1755 u33 33),Z2834,(R (R (R (R Z4840 u8 8) u27 27) u72 72) u91 91)⟩,⟨⟨(R (R Z986 u81 81) u91 91),Z7223,(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,Z2092,(R Z3074 u64 64),(R (R Z4993 u27 27) u91 91)⟩,⟨⟨(R u87 Z1234 87),(R (R Z7362 u16 16) u30 30),(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u109 Z2315 109),Z3451,(R (R Z5352 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6034 u6 6),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1515,(R Z7737 u30 30),Z1515,Z1515⟩,Z2668,Z3874⟩,⟨⟨Z618,(R (R Z6962 u6 6) u30 30),Z618,Z618⟩,Z1861,(R Z2892 u128 128),(R (R Z4859 u8 8) u72 72)⟩,⟨⟨Z1007,Z7284,Z1007,Z1007⟩,Z2203,(R u45 Z3121 45),Z5039⟩,⟨⟨Z1311,Z7399,Z1311,Z1311⟩,(R u45 (R u43 Z2393 43) 45),Z3581,(R (R Z5594 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5671 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1346,(R Z7459 u30 30),Z1346,Z1346⟩,(R u113 Z2506 113),Z3671⟩,⟨⟨Z455,(R Z6755 u30 30),Z455,Z455⟩,(R u87 Z1606 87),(R u113 Z2720 113),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨Z761,(R Z7032 u6 6),Z761,Z761⟩,(R (R u38 (R Z1967 u6 6) 38) u46 46),Z2982,(R (R Z4899 u8 8) u72 72)⟩,⟨⟨Z1041,(R Z7318 u16 16),Z1041,Z1041⟩,(R u107 Z2239 107),(R Z3207 u128 128),(R (R Z5248 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5707 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1432,(R Z7588 u30 30),Z1432,Z1432⟩,(R u113 Z2554 113),Z3759⟩,⟨⟨(R Z508 u78 78),(R (R Z6901 u6 6) u16 16),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1654,Z2787,(R (R Z4795 u8 8) u72 72)⟩,⟨⟨(R u22 Z894 22),(R Z7183 u16 16),(R u22 Z894 22),(R u22 Z894 22)⟩,(R u38 Z2051 38),Z2999,Z4939⟩,⟨⟨(R u87 Z1186 87),(R Z7340 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u107 Z2272 107),Z3327,Z5283⟩⟩,⟨⟨⟨Z182,Z5754,Z182,Z182⟩,⟨Z1466,(R (R Z7687 u64 64) u128 128),Z1466,Z1466⟩,Z2648,Z3842⟩,⟨⟨(R Z588 u16 16),(R (R Z6930 u6 6) u16 16),(R Z588 u16 16),(R Z588 u16 16)⟩,(R (R Z1779 u97 97) u102 102),Z2844,(R (R (R (R Z4845 u8 8) u27 27) u72 72) u91 91)⟩,⟨⟨Z992,(R (R Z7237 u64 64) u128 128),Z992,Z992⟩,(R (R Z2101 u72 72) u102 102),Z3087,(R (R Z4999 u27 27) u91 91)⟩,⟨⟨(R (R Z1275 u17 17) u27 27),(R Z7375 u16 16),(R (R Z1275 u17 17) u27 27),(R (R Z1275 u17 17) u27 27)⟩,(R u109 Z2321 109),Z3456,(R (R Z5361 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R Z6230 u64 64) u128 128),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1546,(R (R Z7758 u64 64) u128 128),Z1546,Z1546⟩,Z2672,Z3878⟩,⟨⟨(R u109 Z657 109),(R Z6972 u6 6),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1875,(R u113 Z2937 113),(R (R Z4865 u8 8) u72 72)⟩,⟨⟨Z1017,(R (R Z7292 u64 64) u128 128),Z1017,Z1017⟩,(R u43 Z2213 43),(R u109 Z3141 109),Z5045⟩,⟨⟨Z1321,Z7412,Z1321,Z1321⟩,(R u109 (R u107 Z2419 107) 109),Z3613,Z5605⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5688 u27 27) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1353,(R (R Z7485 u64 64) u128 128),Z1353,Z1353⟩,(R u113 Z2515 113),Z3680⟩,⟨⟨(R u14 Z472 14),(R Z6767 u16 16),(R u14 Z472 14),(R u14 Z472 14)⟩,(R u87 Z1613 87),Z2734,(R (R Z4773 u8 8) u72 72)⟩,⟨⟨Z775,(R Z7053 u16 16),Z775,Z775⟩,Z2018,Z2986,(R (R Z4903 u8 8) u72 72)⟩,⟨⟨(R (R Z1093 u81 81) u86 86),(R Z7322 u16 16),(R (R Z1093 u81 81) u86 86),(R (R Z1093 u81 81) u86 86)⟩,(R u43 Z2244 43),Z3211,(R (R Z5255 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5721,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1451,(R (R Z7629 u64 64) u128 128),Z1451,Z1451⟩,(R u113 Z2558 113),Z3763⟩,⟨⟨(R u43 Z519 43),(R Z6913 u6 6),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1665,Z2818,(R (R Z4829 u8 8) u72 72)⟩,⟨⟨(R (R Z932 u81 81) u86 86),Z7189,(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,Z2057,(R u107 Z3031 107),Z4982⟩,⟨⟨(R u87 Z1193 87),(R (R Z7344 u16 16) u30 30),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u107 Z2276 107),Z3359,Z5303⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5772,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1490 u30 30),(R Z7701 u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,Z2653,Z3859⟩,⟨⟨Z597,(R Z6936 u6 6),Z597,Z597⟩,(R u43 Z1789 43),(R Z2864 u64 64),(R (R Z4849 u8 8) u72 72)⟩,⟨⟨Z998,(R (R Z7247 u64 64) u128 128),Z998,Z998⟩,(R u109 (R u107 Z2141 107) 109),(R Z3100 u128 128),Z5006⟩,⟨⟨(R (R Z1301 u81 81) u91 91),(R Z7388 u16 16),(R (R Z1301 u81 81) u91 91),(R (R Z1301 u81 81) u91 91)⟩,(R u109 Z2326 109),Z3465,Z5408⟩⟩,⟨⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),Z6456,(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨(R (R Z1566 u78 78) u86 86),(R (R Z7765 u64 64) u128 128),(R (R Z1566 u78 78) u86 86),(R (R Z1566 u78 78) u86 86)⟩,Z2677,Z3882⟩,⟨⟨(R u109 Z664 109),(R (R (R Z6991 u6 6) u64 64) u128 128),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1880,Z2959,(R (R Z4870 u8 8) u72 72)⟩,⟨⟨Z1025,(R (R Z7298 u16 16) u30 30),Z1025,Z1025⟩,(R u43 Z2222 43),Z3158,Z5052⟩,⟨⟨(R Z1333 u30 30),Z7429,(R Z1333 u30 30),(R Z1333 u30 30)⟩,(R (R Z2456 u46 46) u64 64),Z3617,(R (R Z5656 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5696 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1413,(R (R Z7511 u64 64) u128 128),Z1413,Z1413⟩,(R u49 Z2527 49),Z3710⟩,⟨⟨Z488,(R (R (R Z6778 u16 16) u64 64) u128 128),Z488,Z488⟩,Z1625,(R u38 (R u22 Z2754 22) 38),(R (R Z4780 u8 8) u72 72)⟩,⟨⟨Z813,(R Z7058 u16 16),Z813,Z813⟩,Z2041,Z2990,Z4926⟩,⟨⟨(R u22 Z1108 22),(R Z7330 u16 16),(R u22 Z1108 22),(R u22 Z1108 22)⟩,(R u43 Z2248 43),(R Z3258 u128 128),Z5259⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5738,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1455,Z7640,Z1455,Z1455⟩,(R u113 Z2603 113),Z3793⟩,⟨⟨(R u107 Z547 107),(R (R Z6919 u6 6) u16 16),(R u107 Z547 107),(R u107 Z547 107)⟩,(R Z1676 u128 128),(R u87 Z2823 87),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R (R Z960 u17 17) u27 27),Z7200,(R (R Z960 u17 17) u27 27),(R (R Z960 u17 17) u27 27)⟩,Z2066,(R Z3047 u91 91),Z4989⟩,⟨⟨(R u22 Z1214 22),(R (R Z7353 u16 16) u30 30),(R u22 Z1214 22),(R u22 Z1214 22)⟩,(R u45 Z2310 45),Z3434,Z5308⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5845,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1498,Z7724,Z1498,Z1498⟩,Z2663,Z3863⟩,⟨⟨Z614,(R (R (R Z6958 u6 6) u64 64) u128 128),Z614,Z614⟩,Z1837,Z2882,(R (R Z4855 u8 8) u72 72)⟩,⟨⟨Z1002,(R Z7263 u30 30),Z1002,Z1002⟩,(R Z2177 u46 46),(R Z3104 u128 128),Z5010⟩,⟨⟨(R (R Z1306 u81 81) u91 91),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z1306 u81 81) u91 91),(R (R Z1306 u81 81) u91 91)⟩,(R u109 Z2358 109),Z3553,(R (R Z5587 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u87 Z343 87),(R (R Z6532 u64 64) u128 128),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1571 u78 78) u86 86),(R (R (R Z7790 u30 30) u64 64) u128 128),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,(R u49 Z2688 49),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R (R (R (R u14 (R Z695 u6 6) 14) u16 16) u30 30) u46 46),(R (R Z7005 u6 6) u30 30),(R (R (R (R u14 (R Z695 u6 6) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u6 6) 14) u16 16) u30 30) u46 46)⟩,Z1888,Z2970,(R (R Z4875 u8 8) u72 72)⟩,⟨⟨Z1029,(R Z7304 u16 16),Z1029,Z1029⟩,(R u107 Z2227 107),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z5235 u27 27) u91 91)⟩,⟨⟨Z1338,(R Z7435 u30 30),Z1338,Z1338⟩,Z2479,Z3632,(R (R Z5660 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5667 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1343,Z7448,Z1343,Z1343⟩,(R u49 Z2490 49),Z3653⟩,⟨⟨(R u65 Z437 65),(R (R (R Z6730 u6 6) u64 64) u128 128),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1588,(R (R Z7817 u64 64) u128 128),Z1588,Z1588⟩,(R u113 Z2714 113),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z7021 u6 6) u64 64) u128 128),(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R Z1939 u97 97) u102 102),Z2976,(R (R Z4892 u8 8) u72 72)⟩,⟨⟨Z1037,(R Z7309 u16 16),Z1037,Z1037⟩,(R u107 Z2234 107),Z3204,Z5245⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5704 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1429,Z7568,Z1429,Z1429⟩,(R u113 Z2551 113),Z3739⟩,⟨⟨Z501,(R (R Z6847 u64 64) u128 128),Z501,Z501⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z2784 u86 86) u102 102),(R (R (R (R Z4787 u8 8) u27 27) u72 72) u91 91)⟩,⟨⟨(R Z828 u72 72),(R Z7176 u16 16),(R Z828 u72 72),(R Z828 u72 72)⟩,Z2048,Z2996,Z4933⟩,⟨⟨(R u87 Z1181 87),(R Z7336 u16 16),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u107 Z2269 107),Z3317,Z5266⟩⟩,⟨⟨⟨Z176,Z5745,Z176,Z176⟩,⟨(R Z1460 u91 91),(R (R Z7651 u64 64) u128 128),(R Z1460 u91 91),(R Z1460 u91 91)⟩,Z2628,Z3829⟩,⟨⟨Z579,(R (R Z6925 u6 6) u16 16),Z579,Z579⟩,Z1771,Z2840,(R (R (R (R Z4842 u8 8) u27 27) u72 72) u91 91)⟩,⟨⟨Z989,Z7233,Z989,Z989⟩,(R (R Z2097 u72 72) u102 102),(R Z3075 u64 64),(R (R Z4995 u27 27) u91 91)⟩,⟨⟨(R u87 Z1236 87),(R (R Z7363 u16 16) u30 30),(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u109 Z2316 109),Z3452,(R (R Z5357 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z6098 u6 6) u64 64) u128 128),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1516,(R Z7739 u30 30),Z1516,Z1516⟩,Z2669,Z3875⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z6967 u6 6),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z1863,(R u49 Z2902 49),(R (R Z4861 u8 8) u72 72)⟩,⟨⟨Z1008,Z7287,Z1008,Z1008⟩,Z2204,(R u109 Z3134 109),Z5042⟩,⟨⟨Z1315,Z7401,Z1315,Z1315⟩,(R u45 (R u43 Z2394 43) 45),Z3589,(R (R Z5595 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5675 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1350,(R (R (R Z7460 u30 30) u64 64) u128 128),Z1350,Z1350⟩,(R u113 Z2507 113),Z3672⟩,⟨⟨Z459,(R Z6764 u16 16),Z459,Z459⟩,(R u87 Z1607 87),(R u113 Z2725 113),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨Z772,(R (R (R Z7033 u6 6) u64 64) u128 128),Z772,Z772⟩,(R (R u38 (R Z1968 u6 6) 38) u46 46),Z2983,(R (R Z4900 u8 8) u72 72)⟩,⟨⟨Z1042,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1042,Z1042⟩,(R u107 Z2240 107),(R Z3208 u128 128),(R (R Z5249 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5718,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1433,(R (R Z7596 u64 64) u128 128),Z1433,Z1433⟩,(R u113 Z2555 113),Z3760⟩,⟨⟨(R Z510 u78 78),(R Z6902 u6 6),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1657,Z2795,(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z923,(R Z7184 u16 16),Z923,Z923⟩,(R u38 Z2052 38),(R u43 Z3005 43),(R (R Z4940 u27 27) u91 91)⟩,⟨⟨(R u87 Z1187 87),(R Z7341 u16 16),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u107 Z2273 107),Z3339,Z5295⟩⟩,⟨⟨⟨Z187,Z5755,Z187,Z187⟩,⟨Z1477,(R Z7688 u30 30),Z1477,Z1477⟩,Z2649,Z3843⟩,⟨⟨(R Z590 u16 16),(R (R (R (R Z6931 u6 6) u16 16) u64 64) u128 128),(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R Z1780 u97 97) u102 102),Z2847,(R (R (R (R Z4846 u8 8) u27 27) u72 72) u91 91)⟩,⟨⟨Z993,Z7238,Z993,Z993⟩,(R u45 (R u43 Z2103 43) 45),Z3093,(R (R Z5000 u27 27) u91 91)⟩,⟨⟨(R (R Z1278 u17 17) u27 27),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R Z1278 u17 17) u27 27),(R (R Z1278 u17 17) u27 27)⟩,(R u109 Z2323 109),Z3458,(R (R Z5362 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z6346 u64 64) u128 128),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1549,Z7759,Z1549,Z1549⟩,Z2674,Z3879⟩,⟨⟨(R u109 Z659 109),(R Z6978 u6 6),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1876,Z2942,(R (R Z4866 u8 8) u72 72)⟩,⟨⟨Z1018,(R Z7293 u16 16),Z1018,Z1018⟩,(R u43 Z2214 43),(R u109 Z3143 109),Z5049⟩,⟨⟨Z1322,(R (R Z7422 u64 64) u128 128),Z1322,Z1322⟩,(R u109 (R u107 Z2420 107) 109),Z3614,Z5607⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5692 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1354,(R (R Z7488 u64 64) u128 128),Z1354,Z1354⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3682⟩,⟨⟨Z475,(R Z6769 u16 16),Z475,Z475⟩,Z1614,(R u38 Z2748 38),(R (R Z4774 u8 8) u72 72)⟩,⟨⟨Z776,(R Z7054 u16 16),Z776,Z776⟩,Z2020,Z2987,Z4921⟩,⟨⟨(R u22 Z1096 22),(R (R Z7323 u16 16) u30 30),(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u43 Z2245 43),(R Z3232 u64 64),(R (R Z5256 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5722,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1452,(R (R Z7632 u64 64) u128 128),Z1452,Z1452⟩,(R u49 Z2576 49),Z3764⟩,⟨⟨(R u43 Z525 43),(R (R (R Z6916 u6 6) u64 64) u128 128),(R u43 Z525 43),(R u43 Z525 43)⟩,Z1668,(R u87 Z2820 87),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R Z933 u81 81),Z7191,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u38 Z2060 38),(R u107 Z3033 107),Z4984⟩,⟨⟨(R u87 Z1199 87),(R Z7345 u16 16),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u107 Z2277 107),Z3418,Z5305⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5784,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1491 u30 30),(R Z7703 u30 30),(R Z1491 u30 30),(R Z1491 u30 30)⟩,Z2654,Z3860⟩,⟨⟨Z603,(R (R Z6937 u6 6) u30 30),Z603,Z603⟩,(R u107 Z1815 107),(R Z2865 u64 64),(R (R Z4850 u8 8) u72 72)⟩,⟨⟨Z999,Z7255,Z999,Z999⟩,Z2155,(R Z3101 u128 128),Z5007⟩,⟨⟨(R (R Z1302 u81 81) u91 91),(R Z7389 u16 16),(R (R Z1302 u81 81) u91 91),(R (R Z1302 u81 81) u91 91)⟩,(R u109 Z2327 109),Z3467,Z5410⟩⟩,⟨⟨⟨Z300,Z6518,Z300,Z300⟩,⟨(R Z1568 u78 78),(R (R Z7768 u64 64) u128 128),(R Z1568 u78 78),(R Z1568 u78 78)⟩,Z2678,Z3884⟩,⟨⟨(R Z665 u78 78),(R (R Z6992 u6 6) u30 30),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1882,Z2962,(R (R Z4872 u8 8) u72 72)⟩,⟨⟨Z1026,(R Z7299 u16 16),Z1026,Z1026⟩,(R u43 Z2223 43),(R (R Z3179 u46 46) u64 64),Z5054⟩,⟨⟨Z1334,Z7430,Z1334,Z1334⟩,(R (R Z2457 u16 16) u46 46),Z3618,(R (R Z5657 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z5697 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1424,Z7526,Z1424,Z1424⟩,(R u49 Z2528 49),Z3712⟩,⟨⟨Z489,(R (R Z6792 u64 64) u128 128),Z489,Z489⟩,Z1630,Z2762,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z822,(R Z7066 u16 16),Z822,Z822⟩,Z2043,Z2991,Z4927⟩,⟨⟨(R u87 Z1177 87),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u43 Z2249 43),(R Z3260 u128 128),Z5262⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5739,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1456,(R (R Z7642 u64 64) u128 128),Z1456,Z1456⟩,(R u113 Z2604 113),Z3794⟩,⟨⟨(R u107 Z551 107),(R (R Z6920 u6 6) u16 16),(R u107 Z551 107),(R u107 Z551 107)⟩,(R Z1677 u128 128),(R u87 Z2828 87),(R (R Z4837 u8 8) u72 72)⟩,⟨⟨(R (R (R Z962 u17 17) u23 23) u27 27),(R (R Z7201 u64 64) u128 128),(R (R (R Z962 u17 17) u23 23) u27 27),(R (R (R Z962 u17 17) u23 23) u27 27)⟩,Z2080,Z3052,Z4990⟩,⟨⟨(R u22 Z1216 22),(R Z7354 u16 16),(R u22 Z1216 22),(R u22 Z1216 22)⟩,(R u45 Z2311 45),Z3436,Z5310⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5853,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1500,Z7727,Z1500,Z1500⟩,Z2664,Z3866⟩,⟨⟨Z615,(R Z6959 u6 6),Z615,Z615⟩,Z1853,(R Z2888 u128 128),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z1003,(R (R (R Z7264 u30 30) u64 64) u128 128),Z1003,Z1003⟩,(R Z2178 u46 46),Z3105,Z5015⟩,⟨⟨Z1307,(R Z7395 u16 16),Z1307,Z1307⟩,(R u109 Z2361 109),Z3560,(R (R Z5591 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u87 Z345 87),Z6556,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1572,(R Z7792 u30 30),Z1572,Z1572⟩,(R u49 Z2700 49),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R (R (R u14 (R Z696 u6 6) 14) u30 30) u46 46),(R (R (R (R Z7008 u6 6) u30 30) u64 64) u128 128),(R (R (R u14 (R Z696 u6 6) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u6 6) 14) u30 30) u46 46)⟩,Z1890,Z2971,(R (R Z4885 u8 8) u72 72)⟩,⟨⟨Z1030,(R Z7305 u16 16),Z1030,Z1030⟩,(R u107 Z2228 107),Z3191,Z5238⟩,⟨⟨Z1339,Z7440,Z1339,Z1339⟩,(R Z2482 u128 128),Z3633,(R (R Z5661 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19482 ok19482)
